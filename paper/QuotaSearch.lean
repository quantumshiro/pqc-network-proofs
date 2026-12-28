import Prefixes
import Scale

/-!
# Binary search for a rollout quota

A plan splits m draws between two groups, which may have different
sizes. A common pair of independent uniform permutations witnesses
monotonicity across every prefix. The executable search only invokes
a supplied exact evaluator on feasible quota pairs.
-/

namespace Paper.QuotaSearch

open Paper.Scale (Plan)
open Paper.Strata (pair)
open Paper.Prefixes (orderLaw stage stage_prob stage_step)
open Paper.Comparisons (works)

set_option autoImplicit false

/-- Clamp the alternating allocation to the feasible interval
[max(0,m-h), min(m,n)]. The first group gets the odd draw. -/
def quotas (p : Plan) (n h m : ℕ) : ℕ × ℕ :=
  let d := min m (n+h)
  let k := match p with
    | .lead => min d n
    | .alternate => min n (max ((d+1)/2) (d-h))
    | .trail => d-h
  (k,d-k)

theorem quotas_spec (p : Plan) (n h m : ℕ) :
    (quotas p n h m).1 ≤ n ∧ (quotas p n h m).2 ≤ h ∧
      (quotas p n h m).1 + (quotas p n h m).2 = min m (n+h) := by
  cases p <;> simp only [quotas] <;> omega

theorem exhausted (p : Plan) (n h : ℕ) : quotas p n h (n+h) = (n,h) := by
  obtain ⟨left,right,add⟩ := quotas_spec p n h (n+h)
  rw [min_self] at add
  exact Prod.ext (by simp only; omega) (by simp only; omega)

theorem quotas_mono (p : Plan) (n h : ℕ) : Monotone (quotas p n h) := by
  intro i j step
  rw [Prod.le_def]
  cases p <;> simp only [quotas] <;> omega

/-- With both groups available, alternate beginning with G. Once one
group is exhausted every remaining draw comes from the other. -/
theorem alternate_next {n h m : ℕ} (room : m < n+h) :
    let q := quotas .alternate n h m
    quotas .alternate n h (m+1) =
      if q.1 < n ∧ (q.2 = h ∨ q.1 ≤ q.2) then (q.1+1,q.2) else (q.1,q.2+1) := by
  intro q
  split_ifs <;> apply Prod.ext <;> simp only [q,quotas] at * <;> omega

theorem equal_sizes (p : Plan) {n m : ℕ} (cap : m ≤ 2*n) :
    quotas p n n m = (p.k n m, p.l n m) := by
  cases p <;> apply Prod.ext <;> simp only [quotas,Plan.l,Plan.k] <;> omega

section Binary

/-- Lower bound search on [lo,hi). Returning hi means no position in
the interval succeeded. Each recursive step evaluates test once. -/
private def bisect (test : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel+1, lo, hi =>
    if lo < hi then
      let mid := (lo+hi)/2
      if test mid then bisect test fuel lo mid else bisect test fuel (mid+1) hi
    else lo

variable {test : ℕ → Bool}

/-- An interval of size strictly below 2^fuel needs at most fuel tests.
The output partitions all positions into a false prefix and a true suffix. -/
private theorem bisect_spec (step : Monotone test) (fuel lo hi : ℕ)
    (ordered : lo ≤ hi) (small : hi-lo < 2^fuel) :
    let k := bisect test fuel lo hi
    lo ≤ k ∧ k ≤ hi ∧ ∀ i, lo ≤ i → i < hi → (test i = true ↔ k ≤ i) := by
  induction fuel generalizing lo hi with
  | zero =>
    simp only [pow_zero] at small
    simp only [bisect]
    exact ⟨le_rfl,ordered,fun i _ _ => by omega⟩
  | succ fuel ih =>
    rw [Nat.pow_succ] at small
    simp only [bisect]
    split
    · let mid := (lo+hi)/2
      have left : lo ≤ mid := by unfold mid; omega
      have right : mid < hi := by unfold mid; omega
      have widths : mid-lo < 2^fuel ∧ hi-(mid+1) < 2^fuel := by
        unfold mid
        omega
      split
      · rename_i yes
        obtain ⟨low,high,cut⟩ := ih lo mid left widths.1
        refine ⟨low, high.trans right.le, ?_⟩
        intro i a b
        rcases lt_or_ge i mid with early | late
        · exact cut i a early
        · exact iff_of_true (Bool.le_iff_imp.mp (step late) yes) (high.trans late)
      · rename_i no
        obtain ⟨low,high,cut⟩ := ih (mid+1) hi right widths.2
        refine ⟨left.trans ((Nat.le_succ _).trans low),high,?_⟩
        intro i a b
        rcases le_or_gt i mid with early | late
        · exact iff_of_false (fun h => no (Bool.le_iff_imp.mp (step early) h))
            ((Nat.lt_succ_of_le early).trans_le low).not_ge
        · exact cut i late b
    · exact ⟨le_rfl,ordered,fun i _ _ => by omega⟩

private def boundary (test : ℕ → Bool) (limit : ℕ) :=
  bisect test ((limit+1).log2+1) 0 (limit+1)

private theorem boundary_iff (step : Monotone test) (limit : ℕ) {i : ℕ} (hi : i ≤ limit) :
    test i = true ↔ boundary test limit ≤ i :=
  (bisect_spec step ((limit+1).log2+1) 0 (limit+1) (Nat.zero_le _)
    (by rw [Nat.sub_zero]; exact Nat.lt_log2_self)).2.2 i (Nat.zero_le _) (by omega)

/-- Check the inclusive domain 0 through limit. The extra endpoint
serves as a sentinel and is never evaluated. -/
def firstTrue (test : ℕ → Bool) (limit : ℕ) : Option ℕ :=
  let k := boundary test limit
  if k ≤ limit then some k else none

theorem firstTrue_some_iff (step : Monotone test) {limit k : ℕ} :
    firstTrue test limit = some k ↔
      k ≤ limit ∧ test k = true ∧ ∀ i < k, test i = false := by
  constructor
  · intro result
    simp only [firstTrue] at result
    split at result
    · rename_i cap
      obtain rfl := Option.some.inj result
      refine ⟨cap, (boundary_iff step limit cap).mpr le_rfl, ?_⟩
      intro i early
      exact Bool.eq_false_iff.mpr fun yes =>
        early.not_ge ((boundary_iff step limit (by omega)).mp yes)
    · contradiction
  · rintro ⟨cap,ok,earlier⟩
    have left := (boundary_iff step limit cap).mp ok
    have eq : boundary test limit = k := by
      by_contra ne
      have miss := earlier _ (lt_of_le_of_ne left ne)
      have hit := (boundary_iff step limit (left.trans cap)).mpr le_rfl
      rw [hit] at miss
      contradiction
    simp [firstTrue,eq,cap]

theorem firstTrue_none_iff (step : Monotone test) {limit : ℕ} :
    firstTrue test limit = none ↔ ∀ i ≤ limit, test i = false := by
  constructor
  · intro result i cap
    apply Bool.eq_false_iff.mpr
    intro yes
    have inside := ((boundary_iff step limit cap).mp yes).trans cap
    simp [firstTrue,inside] at result
  · intro all
    have outside : ¬boundary test limit ≤ limit := by
      intro cap
      have miss := all _ cap
      rw [(boundary_iff step limit cap).mpr le_rfl] at miss
      contradiction
    simp [firstTrue,outside]

end Binary

/-- Evaluate only the pair requested by this plan. -/
def value (p : Plan) (n h : ℕ) (f : ℕ → ℕ → ℚ) (m : ℕ) : ℚ :=
  let q := quotas p n h m
  f q.1 q.2

/-- The least total quota meeting the target, or none if the two
exhausted groups still fall short. Rates are compared exactly. -/
def minimum (p : Plan) (n h : ℕ) (f : ℕ → ℕ → ℚ) (rate : ℚ) : Option ℕ :=
  firstTrue (fun m => decide (rate ≤ value p n h f m)) (n+h)

section Rates

variable {p : Plan} {n h : ℕ} {f : ℕ → ℕ → ℚ}

private theorem threshold_mono (mono : Monotone (value p n h f)) (rate : ℚ) :
    Monotone (fun m => decide (rate ≤ value p n h f m)) := by
  intro i j ij
  exact Bool.le_iff_imp.mpr fun h => decide_eq_true ((of_decide_eq_true h).trans (mono ij))

/-- Any evaluator monotone along the chosen plan can use the search.
For independent placements this condition follows from Exact below. -/
theorem minimum_some_of_mono (mono : Monotone (value p n h f)) {rate : ℚ} {m : ℕ} :
    minimum p n h f rate = some m ↔
      m ≤ n+h ∧ rate ≤ value p n h f m ∧ ∀ i < m, value p n h f i < rate := by
  rw [minimum, firstTrue_some_iff (threshold_mono mono rate)]
  simp

theorem minimum_none_of_mono (mono : Monotone (value p n h f)) {rate : ℚ} :
    minimum p n h f rate = none ↔ ∀ i ≤ n+h, value p n h f i < rate := by
  rw [minimum, firstTrue_none_iff (threshold_mono mono rate)]
  simp

end Rates

section Placements

variable {V : Type} [LinearOrder V] (G H S : Finset V) (t : ℕ) (ds : List (List (List V)))

/-- Reference probability on two complete, independently sampled uniform
permutations. This specification is never enumerated by minimum. -/
def average (k l : ℕ) : ℚ :=
  ((orderLaw G).product (orderLaw H)).prob (stage S t ds k l)

theorem average_mono {i j k l : ℕ} (ik : i ≤ k) (jl : j ≤ l) :
    average G H S t ds i j ≤ average G H S t ds k l :=
  (stage_step ((orderLaw G).product (orderLaw H)) S t ds ik jl).1

/-- Only values on the feasible rectangle are required. The groups may
be empty. If they overlap, m counts draws across the two groups and a
duplicate identity contributes only once to the signer union. -/
def Exact (f : ℕ → ℕ → ℚ) : Prop :=
  ∀ k l (hk : k ≤ G.card) (hl : l ≤ H.card),
    f k l = (pair G H k l hk hl).prob (fun z => works S t ds (z.1 ∪ z.2))

variable {G H S t ds} {f : ℕ → ℕ → ℚ}

theorem Exact.average_eq (ok : Exact G H S t ds f) {k l : ℕ}
    (hk : k ≤ G.card) (hl : l ≤ H.card) :
    f k l = average G H S t ds k l :=
  (ok k l hk hl).trans (stage_prob S t ds hk hl).symm

theorem Exact.mono (ok : Exact G H S t ds f) {i j k l : ℕ}
    (ik : i ≤ k) (jl : j ≤ l) (hk : k ≤ G.card) (hl : l ≤ H.card) :
    f i j ≤ f k l := by
  rw [ok.average_eq (ik.trans hk) (jl.trans hl), ok.average_eq hk hl]
  exact average_mono G H S t ds ik jl

theorem value_mono (p : Plan) (ok : Exact G H S t ds f) :
    Monotone (value p G.card H.card f) := by
  intro i j step
  have order := quotas_mono p G.card H.card step
  have cap := quotas_spec p G.card H.card j
  exact ok.mono order.1 order.2 cap.1 cap.2.1

/-- At a given stage the evaluator also computes the probability of
having succeeded at least once by then on the same two sampled orders. -/
theorem value_by (p : Plan) (ok : Exact G H S t ds f) (m : ℕ) :
    value p G.card H.card f m =
      ((orderLaw G).product (orderLaw H)).prob (fun z =>
        (List.range (m+1)).any fun i =>
          let q := quotas p G.card H.card i
          stage S t ds q.1 q.2 z) := by
  have cap := quotas_spec p G.card H.card m
  have k : Monotone fun i => (quotas p G.card H.card i).1 :=
    fun _ _ step => (quotas_mono p G.card H.card step).1
  have l : Monotone fun i => (quotas p G.card H.card i).2 :=
    fun _ _ step => (quotas_mono p G.card H.card step).2
  exact (ok _ _ cap.1 cap.2.1).trans
    (Paper.Prefixes.reached_by S t ds k l m cap.1 cap.2.1).symm

theorem minimum_some_iff (p : Plan) (ok : Exact G H S t ds f) {rate : ℚ} {m : ℕ} :
    minimum p G.card H.card f rate = some m ↔
      m ≤ G.card + H.card ∧ rate ≤ value p G.card H.card f m ∧
        ∀ i < m, value p G.card H.card f i < rate :=
  minimum_some_of_mono (value_mono p ok)

theorem minimum_none_iff (p : Plan) (ok : Exact G H S t ds f) {rate : ℚ} :
    minimum p G.card H.card f rate = none ↔
      ∀ i ≤ G.card + H.card, value p G.card H.card f i < rate :=
  minimum_none_of_mono (value_mono p ok)

/-- A population may already meet the target before the first draw,
including when both groups are empty. -/
theorem minimum_zero_iff (p : Plan) (ok : Exact G H S t ds f) {rate : ℚ} :
    minimum p G.card H.card f rate = some 0 ↔ rate ≤ f 0 0 := by
  rw [minimum_some_iff p ok]
  cases p <;> simp [value,quotas]

/-- A separate certificate for the returned quota only needs values
at the candidate and, if it exists, the immediately preceding stage. -/
theorem minimum_adjacent_iff (p : Plan) (ok : Exact G H S t ds f) {rate : ℚ} {m : ℕ} :
    minimum p G.card H.card f rate = some m ↔
      m ≤ G.card + H.card ∧ rate ≤ value p G.card H.card f m ∧
        (m = 0 ∨ value p G.card H.card f (m-1) < rate) := by
  rw [minimum_some_iff p ok]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  constructor
  · intro all
    rcases Nat.eq_zero_or_pos m with zero | pos
    · exact .inl zero
    · exact .inr (all (m-1) (by omega))
  · rintro (zero | earlier) i hi
    · omega
    · exact lt_of_le_of_lt (value_mono p ok (show i ≤ m-1 by omega)) earlier

/-- Unreachability can be checked once at the endpoint. Every plan
has the same endpoint, even when the two group sizes differ. -/
theorem minimum_exhausted_iff (p : Plan) (ok : Exact G H S t ds f) {rate : ℚ} :
    minimum p G.card H.card f rate = none ↔ f G.card H.card < rate := by
  rw [minimum_none_iff p ok]
  have last : value p G.card H.card f (G.card + H.card) = f G.card H.card := by
    simp only [value, exhausted]
  rw [← last]
  exact ⟨fun all => all _ le_rfl,
    fun miss _ cap => lt_of_le_of_lt (value_mono p ok cap) miss⟩

end Placements

end Paper.QuotaSearch
