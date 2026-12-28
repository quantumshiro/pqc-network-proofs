import Coupling

/-!
# Two strata of prospective signers

Sample without replacement within each group, independently across groups.
Exact quotas are fixed in advance. The groups may have different sizes.
The event tested on the union of the samples is the same one-loss test
used by the survey. A second result deals with realized outages instead.
-/

namespace Paper.Strata

open Finset Paper.Probability Paper.Comparisons
open NetworkPQC.Adoption NetworkPQC.Adoption.KnownSigners
open NetworkPQC.Threshold NetworkPQC.Threshold.Topology

set_option autoImplicit false

inductive Menu where
  | either | first | both
  deriving DecidableEq, Repr

def Menu.test : Menu → Bool → Bool → Bool
  | .either, a, b => a || b
  | .first, a, _ => a
  | .both, a, b => a && b

def Menu.prob : Menu → ℚ → ℚ → ℚ
  | .either, x, y => x + y - x*y
  | .first, x, _ => x
  | .both, x, y => x*y

section Sampling

variable {V : Type}

def draw (G : Finset V) (k : ℕ) (hk : k ≤ G.card) : Law (Finset V) :=
  Law.uniform (G.powersetCard k) (powersetCard_nonempty.mpr hk)

def pair (G H : Finset V) (k l : ℕ) (hk : k ≤ G.card) (hl : l ≤ H.card) :
    Law (Finset V × Finset V) :=
  (draw G k hk).product (draw H l hl)

variable {G H : Finset V} {k l : ℕ} {a b : V}

theorem pair_states (hk : k ≤ G.card) (hl : l ≤ H.card) :
    (pair G H k l hk hl).states = G.powersetCard k ×ˢ H.powersetCard l := rfl

theorem pair_mass (hk : k ≤ G.card) (hl : l ≤ H.card) (z : Finset V × Finset V) :
    (pair G H k l hk hl).mass z = 1 / ((G.card.choose k : ℚ) * H.card.choose l) := by
  simp only [pair, draw, Law.product, Law.uniform, Law.fromWeights, sum_const,
    card_powersetCard, nsmul_eq_mul, mul_one, one_div_mul_one_div]

variable [DecidableEq V]

/-- The singleton inclusion probability also covers an empty draw
from a nonempty group. Membership of a supplies strict positivity. -/
theorem draw_prob (ha : a ∈ G) (hk : k ≤ G.card) :
    (draw G k hk).prob (fun X => decide (a ∈ X)) = (k : ℚ) / G.card := by
  rw [draw, Law.uniform_prob]
  by_cases zero : k = 0
  · subst k
    simp
  have pos : 1 ≤ k := Nat.pos_of_ne_zero zero
  have count := card_filter_powersetCard_subset {a} G k
    (singleton_subset_iff.mpr ha) (by simpa using pos)
  simp only [singleton_subset_iff, card_singleton] at count
  have size : 0 < G.card := card_pos.mpr ⟨a,ha⟩
  simp only [decide_eq_true_eq, count, card_powersetCard]
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne')
    (Nat.cast_ne_zero.mpr size.ne'), ← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_inj]
  simpa only [Nat.choose_one_right, Nat.mul_comm] using (Nat.choose_mul (n := G.card) pos).symm

theorem marginals (ha : a ∈ G) (hb : b ∈ H) (hk : k ≤ G.card) (hl : l ≤ H.card) :
    (pair G H k l hk hl).prob (fun z => decide (a ∈ z.1)) = (k : ℚ) / G.card ∧
    (pair G H k l hk hl).prob (fun z => decide (b ∈ z.2)) = (l : ℚ) / H.card := by
  have c := Law.product_couples (draw G k hk) (draw H l hl)
  exact ⟨(c.left (fun X => decide (a ∈ X))).trans (draw_prob ha hk),
    (c.right (fun Y => decide (b ∈ Y))).trans (draw_prob hb hl)⟩

theorem menu_prob (m : Menu) (ha : a ∈ G) (hb : b ∈ H) (hk : k ≤ G.card) (hl : l ≤ H.card) :
    (pair G H k l hk hl).prob (fun z => m.test (decide (a ∈ z.1)) (decide (b ∈ z.2))) =
      m.prob ((k : ℚ) / G.card) ((l : ℚ) / H.card) := by
  obtain ⟨left, right⟩ := marginals ha hb hk hl
  have both := Law.product_prob (draw G k hk) (draw H l hl)
    (fun X => decide (a ∈ X)) (fun Y => decide (b ∈ Y))
  rw [draw_prob ha hk, draw_prob hb hl] at both
  cases m with
  | first => exact left
  | both => exact both
  | either =>
    have union := (pair G H k l hk hl).inclusion_exclusion
      (fun z => decide (a ∈ z.1)) (fun z => decide (b ∈ z.2))
    rw [left, right] at union
    exact eq_sub_iff_add_eq.mpr (by rw [← both]; exact union)

/-- Equal-size specialization. Both events refer to their own sample
coordinate. Quotas zero and n are included. -/
theorem equal_size {n : ℕ} (ha : a ∈ G) (hb : b ∈ H)
    (g : G.card = n) (h : H.card = n) (hk : k ≤ n) (hl : l ≤ n) :
    let μ := pair G H k l (hk.trans_eq g.symm) (hl.trans_eq h.symm)
    let x := (k : ℚ) / n
    let y := (l : ℚ) / n
    let E := fun z : Finset V × Finset V => decide (a ∈ z.1)
    let F := fun z : Finset V × Finset V => decide (b ∈ z.2)
    0 < n ∧ μ.prob E = x ∧ μ.prob F = y ∧
      μ.prob (fun z => E z && F z) = x*y ∧
      μ.prob (fun z => E z || F z) = x + y - x*y := by
  have left := hk.trans_eq g.symm
  have right := hl.trans_eq h.symm
  have x : (k : ℚ) / G.card = (k : ℚ) / n := by rw [g]
  have y : (l : ℚ) / H.card = (l : ℚ) / n := by rw [h]
  obtain ⟨aProb,bProb⟩ := marginals ha hb left right
  exact ⟨(card_pos.mpr ⟨a,ha⟩).trans_eq g, aProb.trans x, bProb.trans y,
    (menu_prob .both ha hb left right).trans (congrArg₂ Menu.both.prob x y),
    (menu_prob .either ha hb left right).trans (congrArg₂ Menu.either.prob x y)⟩

end Sampling

section Compression

variable {V : Type} [LinearOrder V] {G H P Q : Finset V} {k l : ℕ}

/-- Retain only the relevant part of each draw. The two coordinates
stay separate, even if the two sampling frames overlap. -/
def project (P Q : Finset V) (z : Finset V × Finset V) :=
  (z.1 ∩ P, z.2 ∩ Q)

/-- Each factor counts ways to fill the unused quota off the candidate
paths. The factor vanishes when the retained part exceeds its quota. -/
def copies (G H P Q : Finset V) (k l : ℕ) (w : Finset V × Finset V) : ℕ :=
  extensions (G \ P).card k w.1.card * extensions (H \ Q).card l w.2.card

theorem pair_fiber (pg : P ⊆ G) (qh : Q ⊆ H) (k l : ℕ)
    {w : Finset V × Finset V} (hw : w ∈ P.powerset ×ˢ Q.powerset) :
    ((G.powersetCard k ×ˢ H.powersetCard l).filter (fun z => project P Q z = w)).card =
      copies G H P Q k l w := by
  obtain ⟨X,Y⟩ := w
  obtain ⟨hx,hy⟩ := mem_product.mp hw
  have rect :
      (G.powersetCard k ×ˢ H.powersetCard l).filter (fun z => project P Q z = (X,Y)) =
        (G.powersetCard k).filter (fun D => D ∩ P = X) ×ˢ
        (H.powersetCard l).filter (fun D => D ∩ Q = Y) := by
    ext z
    simp only [mem_filter, mem_product, project, Prod.mk.injEq]
    tauto
  rw [rect, card_product, fiber pg (mem_powerset.mp hx), fiber qh (mem_powerset.mp hy)]
  rfl

/-- An arbitrary function of the two retained subsets can be summed
over their powersets instead of the full pair of sample spaces. -/
theorem compressed_sum {M : Type} [AddCommMonoid M] (pg : P ⊆ G) (qh : Q ⊆ H)
    (k l : ℕ) (f : Finset V × Finset V → M) :
    ∑ z ∈ G.powersetCard k ×ˢ H.powersetCard l, f (project P Q z) =
      ∑ w ∈ P.powerset ×ˢ Q.powerset, copies G H P Q k l w • f w := by
  have maps : ∀ z ∈ G.powersetCard k ×ˢ H.powersetCard l, project P Q z ∈ P.powerset ×ˢ Q.powerset :=
    fun _ _ => mem_product.mpr
      ⟨mem_powerset.mpr inter_subset_right,mem_powerset.mpr inter_subset_right⟩
  rw [← sum_fiberwise_of_maps_to (g := project P Q) maps]
  apply sum_congr rfl
  intro w hw
  rw [← pair_fiber pg qh k l hw, ← sum_const]
  exact sum_congr rfl fun _ hz => congrArg f (mem_filter.mp hz).2

theorem projected_expectation (pg : P ⊆ G) (qh : Q ⊆ H) (hk : k ≤ G.card) (hl : l ≤ H.card)
    (f : Finset V × Finset V → ℚ) :
    ∑ z ∈ (pair G H k l hk hl).states, (pair G H k l hk hl).mass z * f (project P Q z) =
      (∑ w ∈ P.powerset ×ˢ Q.powerset, (copies G H P Q k l w : ℚ) * f w) /
        ((G.card.choose k : ℚ) * H.card.choose l) := by
  simp only [pair_states, pair_mass, one_div_mul_eq_div, ← sum_div,
    compressed_sum pg qh k l f, nsmul_eq_mul]

/-- Exact probability using only the two retained sets and binomial
coefficients. The caller must justify that the projection preserves E. -/
def compressed (G H P Q : Finset V) (k l : ℕ) (E : Finset V × Finset V → Bool) : ℚ :=
  (∑ w ∈ P.powerset ×ˢ Q.powerset, if E w then (copies G H P Q k l w : ℚ) else 0) /
    ((G.card.choose k : ℚ) * H.card.choose l)

theorem compressed_prob (pg : P ⊆ G) (qh : Q ⊆ H) (hk : k ≤ G.card) (hl : l ≤ H.card)
    (E : Finset V × Finset V → Bool)
    (depends : ∀ z ∈ (pair G H k l hk hl).states, E z = E (project P Q z)) :
    (pair G H k l hk hl).prob E = compressed G H P Q k l E := by
  rw [Law.prob_congr _ depends]
  simpa only [Law.prob, compressed, mul_ite, mul_one, mul_zero] using
    projected_expectation pg qh hk hl (fun z => if E z then 1 else 0)

/-- Fixed signers may be discarded from the variable part. Every
remaining addition belongs to a group in which it can be relevant. -/
theorem project_works (S : Finset V) (t : ℕ) (ds : List (List (List V)))
    {X Y : Finset V} (xg : X ⊆ G) (yh : Y ⊆ H) :
    works S t ds (X ∪ Y) =
      works S t ds ((X ∩ relevant G S ds) ∪ (Y ∩ relevant H S ds)) := by
  have within : (X ∪ Y) \ S ⊆ (G ∪ H) \ S :=
    sdiff_subset_sdiff_left S (union_subset_union xg yh)
  have reduce := only_relevant (ds := ds) (t := t) within
  have full : S ∪ ((X ∪ Y) \ S) = S ∪ (X ∪ Y) := by
    ext v
    simp only [mem_union, mem_sdiff]
    tauto
  have proj : ((X ∪ Y) \ S) ∩ relevant (G ∪ H) S ds =
      (X ∩ relevant G S ds) ∪ (Y ∩ relevant H S ds) := by
    ext v
    have x : v ∈ X → v ∈ G := fun h => xg h
    have y : v ∈ Y → v ∈ H := fun h => yh h
    simp only [relevant, mem_union, mem_inter, mem_sdiff]
    tauto
  rw [full, proj] at reduce
  exact reduce

theorem compressed_works (S : Finset V) (t : ℕ) (ds : List (List (List V)))
    (hk : k ≤ G.card) (hl : l ≤ H.card) :
    (pair G H k l hk hl).prob (fun z => works S t ds (z.1 ∪ z.2)) =
      compressed G H (relevant G S ds) (relevant H S ds) k l
        (fun z => works S t ds (z.1 ∪ z.2)) := by
  have sub (D : Finset V) : relevant D S ds ⊆ D :=
    Subset.trans relevant_subset sdiff_subset
  apply compressed_prob (sub G) (sub H) hk hl
  intro z hz
  rw [pair_states] at hz
  obtain ⟨hx,hy⟩ := mem_product.mp hz
  exact project_works S t ds (mem_powersetCard.mp hx).1 (mem_powersetCard.mp hy).1

end Compression

section Survey

/-- The two candidate families in share_study.py, for receivers 999
and 1000 in that order. The second receiver has two fixed alternatives. -/
def Menu.demands (m : Menu) : List (List (List ℕ)) :=
  let paths := match m with
    | .either => [[1,2],[600,2],[3,4]]
    | .first => [[1,2],[3,4]]
    | .both => [[1,600,2],[3,4]]
  [paths, [[5,6],[7,8]]]

/-- Only these facts about the initially active ASes are needed. -/
structure Fixed (S : Finset ℕ) : Prop where
  core : {2,3,4,5,6,7,8} ⊆ S
  one : 1 ∉ S
  six : 600 ∉ S

/-- The 598 confirmed signers in the 1,000-AS survey. -/
theorem survey_fixed : Fixed (Ico 2 600) := by
  constructor <;> simp [insert_subset_iff]

variable {S G H Z : Finset ℕ} {k l : ℕ}

private theorem options_iff (m : Menu) (D : Finset ℕ) :
    (∀ F ∈ m.demands.map family, Available F D) ↔
      ((3 ∈ D ∧ 4 ∈ D) ∨
        (2 ∈ D ∧ m.test (decide (1 ∈ D)) (decide (600 ∈ D)) = true)) ∧
      ((5 ∈ D ∧ 6 ∈ D) ∨ (7 ∈ D ∧ 8 ∈ D)) := by
  cases m <;> simp [Menu.demands, Menu.test, family, Available, insert_subset_iff] <;> tauto

private theorem live_iff (m : Menu) (f : Fixed S) (X : Finset ℕ) (hz : Z ⊆ {2,3}) :
    meetsAll ((S ∪ X) \ Z) 0 m.demands = true ↔
      3 ∉ Z ∨ (2 ∉ Z ∧ m.test (decide (1 ∈ X)) (decide (600 ∈ X)) = true) := by
  have keep (i : ℕ) (hi : i ∉ ({2,3} : Finset ℕ)) : i ∉ Z := fun h => hi (hz h)
  have active := f.core
  simp only [insert_subset_iff, singleton_subset_iff] at active
  obtain ⟨a,b,c,d,e,_⟩ := active
  rw [meetsAll_iff]
  simp only [Robust, options_iff]
  simp [a,b,c,d,e,f.one,f.six,keep 1 (by decide),keep 600 (by decide),
    keep 4 (by decide),keep 5 (by decide),keep 6 (by decide)]

/-- Check only the four possible projections onto the two unconfirmed
signers. Each positive projection suffices on the seven fixed ASes alone. -/
private theorem sufficient (m : Menu) :
    ∀ T ∈ ({1,600} : Finset ℕ).powerset,
      m.test (decide (1 ∈ T)) (decide (600 ∈ T)) = true →
      works {2,3,4,5,6,7,8} 1 m.demands T = true := by
  cases m <;> decide +kernel

/-- Necessity uses the loss of AS 3. Sufficiency includes any one loss
among the active signers, including the newly added ones. -/
theorem works_iff (m : Menu) (f : Fixed S) (X : Finset ℕ) :
    works S 1 m.demands X = true ↔
      m.test (decide (1 ∈ X)) (decide (600 ∈ X)) = true := by
  constructor
  · intro ok
    have small : ((S ∪ X) ∩ {3}).card ≤ 1 :=
      (card_le_card inter_subset_right).trans_eq (card_singleton _)
    have live := realized_of_robust ok small
    simpa using (live_iff m f X (Z := {3}) (by decide)).mp live
  · intro pass
    have ok := sufficient m (X ∩ {1,600}) (mem_powerset.mpr inter_subset_right)
      (by simpa using pass)
    exact meetsAll_mono (union_subset_union f.core inter_subset_left) ok

/-- Outages are restricted to ASes 2 and 3. With AS 3 still up, the
fixed path survives. Losing just AS 3 requires a working alternative. -/
theorem actual_iff (m : Menu) (f : Fixed S) (X : Finset ℕ) (hz : Z ⊆ {2,3}) :
    meetsAll ((S ∪ X) \ Z) 0 m.demands = true ↔
      3 ∉ Z ∨ (2 ∉ Z ∧ works S 1 m.demands X = true) := by
  rw [live_iff m f X hz, works_iff m f X]

/-- The disjoint version allows the two event masses to be added. -/
theorem actual_split (m : Menu) (f : Fixed S) (X : Finset ℕ) (hz : Z ⊆ {2,3}) :
    meetsAll ((S ∪ X) \ Z) 0 m.demands = true ↔
      3 ∉ Z ∨ (Z = {3} ∧ works S 1 m.demands X = true) := by
  rw [actual_iff m f X hz]
  by_cases lost : 3 ∈ Z
  · have single : 2 ∉ Z ↔ Z = {3} := by
      constructor
      · intro up
        exact Subset.antisymm (fun _ h => (mem_insert.mp (hz h)).resolve_left
          (fun e => up (e ▸ h))) (singleton_subset_iff.mpr lost)
      · rintro rfl
        decide
    rw [single]
  · simp [lost]

/-- Disjointness ensures the critical ASes cannot be sampled from the
opposite groups. The probability is for the original candidate test. -/
theorem works_prob (m : Menu) (f : Fixed S) (ha : 1 ∈ G) (hb : 600 ∈ H)
    (sep : Disjoint G H) (hk : k ≤ G.card) (hl : l ≤ H.card) :
    (pair G H k l hk hl).prob (fun z => works S 1 m.demands (z.1 ∪ z.2)) =
      m.prob ((k : ℚ) / G.card) ((l : ℚ) / H.card) := by
  rw [← menu_prob m ha hb hk hl]
  apply Law.prob_congr
  intro z hz
  rw [pair_states] at hz
  obtain ⟨left, right⟩ := mem_product.mp hz
  have one : 1 ∉ z.2 := fun h => disjoint_left.mp sep ha ((mem_powersetCard.mp right).1 h)
  have six : 600 ∉ z.1 := fun h => disjoint_right.mp sep hb ((mem_powersetCard.mp left).1 h)
  apply Bool.eq_iff_iff.mpr
  rw [works_iff m f]
  simp [one, six]

end Survey

section Realization

/-- A balanced split of the exact 302 unconfirmed IDs from the survey.
ASes 999 and 1000 are already verifiers and can still be drawn as signers. -/
theorem survey_groups :
    ∃ G H : Finset ℕ, G.card = 151 ∧ H.card = 151 ∧ 1 ∈ G ∧ 600 ∈ H ∧
      Disjoint G H ∧ Disjoint (Ico 2 600) G ∧ Disjoint (Ico 2 600) H ∧
      Ico 2 600 ∪ G ∪ H = Ico 1 899 ∪ {999,1000} := by
  refine ⟨insert 1 (Ico 601 751), insert 600 (insert 999 (insert 1000 (Ico 751 899))),
    ?_,?_,mem_insert_self ..,mem_insert_self ..,?_,?_,?_,?_⟩
  · rw [card_insert_of_notMem (by simp), Nat.card_Ico]
  · rw [card_insert_of_notMem (by simp), card_insert_of_notMem (by simp),
      card_insert_of_notMem (by simp), Nat.card_Ico]
  all_goals
    first | rw [disjoint_left] | ext v
    simp only [mem_union, mem_insert, mem_singleton, mem_Ico]
    omega

/-- Keep the original confirmed ASes up to AS 599. Extra confirmed
signers come after the original population and both sampling intervals. -/
def confirmed (n s : ℕ) : Finset ℕ :=
  let start := max 1001 (599 + 2*n)
  Ico 2 (min 600 (s+2)) ∪ Ico start (start + (s-598))

theorem confirmed_original (n : ℕ) {s : ℕ} (size : 598 ≤ s) :
    confirmed n s ∩ Ico 1 1001 = Ico 2 600 := by
  ext v
  simp only [confirmed, mem_inter, mem_union, mem_Ico]
  omega

/-- Nonvacuity for every pair of group sizes n,n and every feasible
number s of fixed signers. The critical ASes keep their original IDs. -/
theorem realize_confirmed {n s : ℕ} (pos : 0 < n) (size : 7 ≤ s) :
    ∃ G H : Finset ℕ, Fixed (confirmed n s) ∧ (confirmed n s).card = s ∧
      G.card = n ∧ H.card = n ∧ 1 ∈ G ∧ 600 ∈ H ∧ Disjoint G H ∧
      Disjoint (confirmed n s) G ∧ Disjoint (confirmed n s) H := by
  have separate : Disjoint (Ico 2 (min 600 (s+2)))
      (Ico (max 1001 (599+2*n)) (max 1001 (599+2*n) + (s-598))) := by
    rw [disjoint_left]
    simp only [mem_Ico]
    omega
  refine ⟨insert 1 (Ico 601 (600+n)), insert 600 (Ico (600+n) (599+2*n)),
    ⟨?_,?_,?_⟩,?_,?_,?_,mem_insert_self ..,mem_insert_self ..,?_,?_,?_⟩
  · intro v hv
    simp only [mem_insert, mem_singleton] at hv
    simp only [confirmed, mem_union, mem_Ico]
    omega
  · simp only [confirmed, mem_union, mem_Ico]; omega
  · simp only [confirmed, mem_union, mem_Ico]; omega
  · rw [confirmed, card_union_of_disjoint separate, Nat.card_Ico, Nat.card_Ico]
    omega
  · rw [card_insert_of_notMem (by simp), Nat.card_Ico]
    omega
  · rw [card_insert_of_notMem (by rw [mem_Ico]; omega), Nat.card_Ico]
    omega
  all_goals
    rw [disjoint_left]
    simp only [confirmed, mem_union, mem_insert, mem_Ico]
    omega

theorem realize {n s : ℕ} (pos : 0 < n) (size : 7 ≤ s) :
    ∃ S G H : Finset ℕ, Fixed S ∧ S.card = s ∧ G.card = n ∧ H.card = n ∧
      1 ∈ G ∧ 600 ∈ H ∧ Disjoint G H ∧ Disjoint S G ∧ Disjoint S H :=
  ⟨confirmed n s,realize_confirmed pos size⟩

end Realization

end Paper.Strata
