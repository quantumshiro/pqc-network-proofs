import Strata

/-!
# Exact two-group sampling with only the on-path identities

The inputs include the two population sizes and quotas but omit all
off-path IDs. The evaluator uses falling factorials of order at most the
number of relevant IDs, never a factorial of the full quota. It visits
only feasible cardinalities and performs one rational division at the end.
-/

namespace Paper.CompactSampling

open Finset Paper.Strata Paper.Comparisons
open NetworkPQC.Adoption NetworkPQC.Adoption.KnownSigners
set_option autoImplicit false

variable {n n' k k' a i : ℕ}

/-- Integer weight of one specified pattern among a relevant IDs.
All patterns in this group have common denominator n descending a. -/
def weight (n k a i : ℕ) : ℕ :=
  k.descFactorial i * (n-k).descFactorial (a-i)

/-- Probability that exactly the specified i IDs of the a appear.
There is no factor choose(a,i) because their identities are prescribed. -/
def pattern (n k a i : ℕ) : ℚ :=
  if k ≤ n ∧ a ≤ n ∧ i ≤ a then (weight n k a i : ℚ) / n.descFactorial a else 0

section Evaluator

variable {V : Type} [LinearOrder V]

/-- When most IDs are selected, enumerate the absences instead.
This avoids exploring the large intermediate layers that generation
of a nearly full subset by repeated inclusion or exclusion can visit. -/
def layerSum (P : Finset V) (i : ℕ) (f : Finset V → ℕ) : ℕ :=
  if P.card < i then 0
  else if i ≤ P.card - i then ∑ X ∈ P.powersetCard i, f X
  else ∑ Y ∈ P.powersetCard (P.card - i), f (P \ Y)

/-- At most k can be present, and at most n-k can be absent. Grouping
by cardinality allows a single multiplication for an entire layer. -/
def weightedSum (n k : ℕ) (P : Finset V) (f : Finset V → ℕ) : ℕ :=
  ∑ i ∈ Icc (P.card - (n-k)) (min P.card k),
    weight n k P.card i * layerSum P i f

def passingWeight (n n' k k' : ℕ) (P Q : Finset V) (E : Finset V × Finset V → Bool) : ℕ :=
  weightedSum n k P fun X => weightedSum n' k' Q fun Y => if E (X,Y) then 1 else 0

/-- Invalid sizes have no sampling interpretation. The external caller
validates the sizes before using the numerical result. -/
def evaluateEvent (n n' k k' : ℕ) (P Q : Finset V) (E : Finset V × Finset V → Bool) : ℚ :=
  if k ≤ n ∧ k' ≤ n' ∧ P.card ≤ n ∧ Q.card ≤ n' then
    (passingWeight n n' k k' P Q E : ℚ) / (n.descFactorial P.card * n'.descFactorial Q.card : ℕ)
  else 0

/-- P and Q contain the additional signers used in candidate paths.
S need contain only the confirmed signers on those paths. -/
def evaluate (n n' k k' : ℕ) (P Q S : Finset V) (t : ℕ) (ds : List (List (List V))) : ℚ :=
  evaluateEvent n n' k k' P Q (fun z => works S t ds (z.1 ∪ z.2))

end Evaluator

section Patterns

private theorem include_count (n : ℕ) (hi : i ≤ k) :
    n.choose k * k.descFactorial i = n.descFactorial i * (n-i).choose (k-i) := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.mul_left_comm, Nat.choose_mul hi, Nat.mul_assoc]

private theorem exclude_count (hk : k ≤ n) (ha : a ≤ n) :
    n.choose k * (n-k).descFactorial a = n.descFactorial a * (n-a).choose k := by
  by_cases room : a ≤ n-k
  · have eq := include_count n room
    rw [Nat.choose_symm hk, show n-k-a = (n-a)-k by omega,
      Nat.choose_symm (show k ≤ n-a by omega)] at eq
    exact eq
  · rw [Nat.descFactorial_of_lt (show n-k < a by omega),
      Nat.choose_eq_zero_of_lt (show n-a < k by omega), Nat.mul_zero, Nat.mul_zero]

/-- Counting the required inclusions and then exclusions avoids any
division in the proof, even when the pattern cannot occur. -/
theorem weight_identity (hk : k ≤ n) (ha : a ≤ n) (hi : i ≤ a) :
    n.choose k * weight n k a i = n.descFactorial a * extensions (n-a) k i := by
  unfold weight extensions
  split
  · next fit =>
    have avoid := exclude_count (show k-i ≤ n-i by omega) (show a-i ≤ n-i by omega)
    rw [show n-i-(k-i) = n-k by omega, show n-i-(a-i) = n-a by omega] at avoid
    rw [← Nat.mul_assoc, include_count n fit, Nat.mul_assoc, avoid, ← Nat.mul_assoc,
      Nat.mul_comm (n.descFactorial i), Nat.descFactorial_mul_descFactorial hi]
  · next large =>
    rw [Nat.descFactorial_of_lt (show k < i by omega), Nat.zero_mul, Nat.mul_zero, Nat.mul_zero]

theorem pattern_eq (hk : k ≤ n) (ha : a ≤ n) (hi : i ≤ a) :
    pattern n k a i = (extensions (n-a) k i : ℚ) / n.choose k := by
  rw [pattern, ite_eq_left ⟨hk,ha,hi⟩,
    div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr ha).ne')
      (Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'),
    ← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_inj, Nat.mul_comm, weight_identity hk ha hi,
    Nat.mul_comm]

theorem pattern_zero_iff :
    pattern n k a i = 0 ↔ n < k ∨ n < a ∨ a < i ∨ k < i ∨ n-k < a-i := by
  unfold pattern
  split
  · simp only [div_eq_zero_iff, Nat.cast_eq_zero, weight, Nat.mul_eq_zero,
      Nat.descFactorial_eq_zero_iff_lt]
    omega
  · exact ⟨fun _ => by omega, fun _ => rfl⟩

/-- Exact probability of observing one specified intersection in a
uniform sample without replacement, including the zero-size sample. -/
theorem pattern_prob {V : Type} [LinearOrder V] {G P X : Finset V} (pg : P ⊆ G) (xp : X ⊆ P)
    (hk : k ≤ G.card) :
    (draw G k hk).prob (fun D => decide (D ∩ P = X)) =
      pattern G.card k P.card X.card := by
  rw [draw, Paper.Probability.Law.uniform_prob,
    pattern_eq hk (card_le_card pg) (card_le_card xp)]
  simp only [decide_eq_true_eq, fiber pg xp, card_sdiff_of_subset pg, card_powersetCard]

end Patterns

section Counts

variable {V : Type} [LinearOrder V] {G H P Q : Finset V}

theorem layerSum_eq (P : Finset V) (i : ℕ) (f : Finset V → ℕ) :
    layerSum P i f = ∑ X ∈ P.powersetCard i, f X := by
  unfold layerSum
  split
  · next large => rw [powersetCard_eq_empty.mpr large, sum_empty]
  · next fit =>
    split
    · rfl
    refine sum_bij' (fun X _ => P \ X) (fun Y _ => P \ Y) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro X hx
      obtain ⟨sub, size⟩ := mem_powersetCard.mp hx
      exact mem_powersetCard.mpr ⟨sdiff_subset, by
        rw [card_sdiff_of_subset sub, size, Nat.sub_sub_self (le_of_not_gt fit)]⟩
    · intro Y hy
      obtain ⟨sub, size⟩ := mem_powersetCard.mp hy
      exact mem_powersetCard.mpr ⟨sdiff_subset, by rw [card_sdiff_of_subset sub, size]⟩
    · exact fun _ hx => Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp hx).1
    · exact fun _ hy => Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp hy).1

/-- The omitted layers have zero weight. Within each remaining layer,
every pattern has the same weight, regardless of the tested statistic. -/
theorem weightedSum_eq (n k : ℕ) (P : Finset V) (f : Finset V → ℕ) :
    weightedSum n k P f = ∑ X ∈ P.powerset, weight n k P.card X.card * f X := by
  have layer (i : ℕ) :
      ∑ X ∈ P.powersetCard i, weight n k P.card X.card * f X =
        weight n k P.card i * ∑ X ∈ P.powersetCard i, f X := by
    rw [mul_sum]
    exact sum_congr rfl fun _ h => by rw [(mem_powersetCard.mp h).2]
  rw [weightedSum, sum_powerset]
  simp only [layer, layerSum_eq]
  apply sum_subset
  · intro i hi
    rw [mem_range]
    rw [mem_Icc] at hi
    omega
  · intro i hi skip
    rw [mem_range] at hi
    rw [mem_Icc] at skip
    have zero : weight n k P.card i = 0 := by
      rw [weight, Nat.mul_eq_zero, Nat.descFactorial_eq_zero_iff_lt,
        Nat.descFactorial_eq_zero_iff_lt]
      omega
    rw [zero, Nat.zero_mul]

theorem passingWeight_eq (n n' k k' : ℕ) (P Q : Finset V) (E : Finset V × Finset V → Bool) :
    passingWeight n n' k k' P Q E =
      ∑ z ∈ P.powerset ×ˢ Q.powerset,
        if E z then weight n k P.card z.1.card * weight n' k' Q.card z.2.card else 0 := by
  simp only [passingWeight, weightedSum_eq, sum_product, mul_sum, mul_ite, mul_zero, mul_one]

theorem evaluateEvent_eq (hk : k ≤ n) (hl : k' ≤ n') (hp : P.card ≤ n) (hq : Q.card ≤ n')
    (E : Finset V × Finset V → Bool) :
    evaluateEvent n n' k k' P Q E =
      ∑ z ∈ P.powerset ×ˢ Q.powerset,
        if E z then pattern n k P.card z.1.card * pattern n' k' Q.card z.2.card else 0 := by
  rw [evaluateEvent, ite_eq_left ⟨hk,hl,hp,hq⟩, passingWeight_eq, Nat.cast_sum, sum_div]
  apply sum_congr rfl
  intro z hz
  obtain ⟨hx,hy⟩ := mem_product.mp hz
  have x := card_le_card (mem_powerset.mp hx)
  have y := card_le_card (mem_powerset.mp hy)
  by_cases ok : E z
  · simp only [ok, ite_true, pattern, hk, hp, x, hl, hq, y, and_self,
      div_mul_div_comm, Nat.cast_mul]
  · simp [ok]

/-- Equality to the two binomial extension counts of Strata. -/
theorem compact_eq_compressed (pg : P ⊆ G) (qh : Q ⊆ H)
    (hk : k ≤ G.card) (hl : k' ≤ H.card) (E : Finset V × Finset V → Bool) :
    evaluateEvent G.card H.card k k' P Q E = compressed G H P Q k k' E := by
  rw [evaluateEvent_eq hk hl (card_le_card pg) (card_le_card qh), compressed, sum_div]
  apply sum_congr rfl
  intro z hz
  obtain ⟨hx,hy⟩ := mem_product.mp hz
  by_cases ok : E z
  · rw [ite_eq_left ok, ite_eq_left ok,
      pattern_eq hk (card_le_card pg) (card_le_card (mem_powerset.mp hx)),
      pattern_eq hl (card_le_card qh) (card_le_card (mem_powerset.mp hy)),
      div_mul_div_comm, copies, card_sdiff_of_subset pg, card_sdiff_of_subset qh,
      Nat.cast_mul]
  · simp [ok]

theorem evaluateEvent_prob (pg : P ⊆ G) (qh : Q ⊆ H)
    (hk : k ≤ G.card) (hl : k' ≤ H.card) (E : Finset V × Finset V → Bool)
    (depends : ∀ z ∈ (pair G H k k' hk hl).states, E z = E (project P Q z)) :
    evaluateEvent G.card H.card k k' P Q E = (pair G H k k' hk hl).prob E :=
  (compact_eq_compressed pg qh hk hl E).trans (compressed_prob pg qh hk hl E depends).symm

end Counts

section Candidates

variable {V : Type} [LinearOrder V] {G H P Q S T : Finset V}
  {ds : List (List (List V))}

def onPaths (S : Finset V) (ds : List (List (List V))) :=
  S ∩ ds.flatten.flatten.toFinset

/-- Off-path confirmed signers can also be discarded. In the existing
projection theorem, fix X and treat S minus X as the variable set. -/
theorem fixed_projection (S X : Finset V) (t : ℕ) (ds : List (List (List V))) :
    works S t ds X = works (onPaths S ds) t ds X := by
  have proj := only_relevant (ds := ds) (t := t) (I := S) (S := X) (X := S \ X) Subset.rfl
  have full : X ∪ (S \ X) = S ∪ X := by
    ext v
    simp only [mem_union, mem_sdiff]
    tauto
  have reduced : X ∪ ((S \ X) ∩ relevant S X ds) = onPaths S ds ∪ X := by
    ext v
    simp only [onPaths, relevant, mem_union, mem_inter, mem_sdiff]
    tauto
  rw [full, reduced] at proj
  exact proj

/-- Complete equivalence with the original uniform draws. Only three
sets of path identities and the two group sizes occur on the left. -/
theorem evaluate_works (S : Finset V) (t : ℕ) (ds : List (List (List V)))
    (hk : k ≤ G.card) (hl : k' ≤ H.card) :
    evaluate G.card H.card k k' (relevant G S ds) (relevant H S ds) (onPaths S ds) t ds =
      (pair G H k k' hk hl).prob (fun z => works S t ds (z.1 ∪ z.2)) := by
  have sub (D : Finset V) : relevant D S ds ⊆ D :=
    Subset.trans relevant_subset sdiff_subset
  have same : (fun z : Finset V × Finset V => works (onPaths S ds) t ds (z.1 ∪ z.2)) =
      (fun z => works S t ds (z.1 ∪ z.2)) :=
    funext fun _ => (fixed_projection S _ t ds).symm
  rw [evaluate, same, compact_eq_compressed (sub G) (sub H) hk hl, compressed_works S t ds hk hl]

/-- A compact inventory may include extra IDs, for example when the
same inventory serves several demand lists. It must cover all path IDs
in their respective groups. The confirmed set is subject to the same rule. -/
theorem evaluate_cover (t : ℕ) (pg : P ⊆ G) (qh : Q ⊆ H) (ts : T ⊆ S)
    (left : relevant G S ds ⊆ P) (right : relevant H S ds ⊆ Q)
    (fixed : onPaths S ds ⊆ T) (hk : k ≤ G.card) (hl : k' ≤ H.card) :
    evaluate G.card H.card k k' P Q T t ds =
      (pair G H k k' hk hl).prob (fun z => works S t ds (z.1 ∪ z.2)) := by
  have equal : onPaths T ds = onPaths S ds :=
    Subset.antisymm (inter_subset_inter ts Subset.rfl) (subset_inter fixed inter_subset_right)
  have same : (fun z : Finset V × Finset V => works T t ds (z.1 ∪ z.2)) =
      (fun z => works S t ds (z.1 ∪ z.2)) := by
    funext z
    rw [fixed_projection T, fixed_projection S, equal]
  rw [evaluate, same]
  apply evaluateEvent_prob pg qh hk hl
  intro z hz
  rw [pair_states] at hz
  obtain ⟨hx,hy⟩ := mem_product.mp hz
  have x := (mem_powersetCard.mp hx).1
  have y := (mem_powersetCard.mp hy).1
  have xp : z.1 ∩ P ⊆ G := Subset.trans inter_subset_left x
  have yq : z.2 ∩ Q ⊆ H := Subset.trans inter_subset_left y
  change works S t ds (z.1 ∪ z.2) = works S t ds ((z.1 ∩ P) ∪ (z.2 ∩ Q))
  rw [project_works S t ds x y, project_works S t ds xp yq,
    inter_assoc, inter_eq_right.mpr left, inter_assoc, inter_eq_right.mpr right]

end Candidates

end Paper.CompactSampling
