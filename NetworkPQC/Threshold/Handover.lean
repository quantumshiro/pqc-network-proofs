module

public import NetworkPQC.Threshold.Quorum

@[expose] public section

/-!
# Safe overlap during a change of enforcement

The two verifiers count the same electorate U and consider conflicting
values for one decision. They may use different thresholds and require
PQ evidence from different subsets. Common correct signers retain their
non-equivocation state across the change. Without this persistence the
identity intersection alone cannot imply cross-policy consistency.
-/

namespace NetworkPQC.Threshold

open Finset

variable {V : Type*} [DecidableEq V] {U A B : Finset V} {q r f k m n : ℕ}

def Joint (U A B : Finset V) (q r : ℕ) : Prop :=
  ∀ first second : V → Bool → Prop,
    (∀ v ∈ A ∩ B, first v true → ¬ second v false) →
    Certificate U A q first true → ¬ Certificate U B r second false

theorem joint_iff : Joint U A B q r ↔ Intersects U (A ∩ B) q r := by
  constructor
  · intro safe X hx x Y hy y
    by_contra! disjoint
    exact safe (fun v _ => v ∈ X) (fun v _ => v ∈ Y)
      (fun v good x' y' => disjoint v x' y' good)
      ⟨X, hx, x, fun _ h _ => h⟩ ⟨Y, hy, y, fun _ h _ => h⟩
  · rintro overlap first second lock ⟨X, hx, x, approved⟩ ⟨Y, hy, y, other⟩
    obtain ⟨v, vx, vy, good⟩ := overlap X hx x Y hy y
    obtain ⟨a, b⟩ := mem_inter.mp good
    exact lock v good (approved v vx a) (other v vy b)

/-- One fault set over the entire interval. A mobile adversary whose
cumulative faults exceed f is outside this definition. -/
def Handover (U A B : Finset V) (q r f : ℕ) : Prop :=
  ∀ bad ⊆ U, bad.card ≤ f → Joint U (A \ bad) (B \ bad) q r

theorem handover_iff (ha : A ⊆ U) (hq : q ≤ U.card) (hr : r ≤ U.card) :
    Handover U A B q r f ↔ 2 * U.card - (q + r) + f + 1 ≤ (A ∩ B).card := by
  have sub : A ∩ B ⊆ U := Subset.trans inter_subset_left ha
  rw [← robust_exclusive_iff sub hq hr]
  constructor
  · intro safe bad hs size
    have ok := joint_iff.mp (safe bad (Subset.trans hs sub) size)
    have eq : (A \ bad) ∩ (B \ bad) = (A ∩ B) \ bad := by
      ext v
      simp only [mem_sdiff, mem_inter]
      tauto
    rw [eq] at ok
    exact exclusive_iff.mpr ok
  · intro safe bad _ size
    have bs : (A ∩ B) ∩ bad ⊆ A ∩ B := inter_subset_left
    have ok := exclusive_iff.mp
      (safe _ bs ((card_le_card inter_subset_right).trans size))
    have eq : (A ∩ B) \ (A ∩ B ∩ bad) = (A \ bad) ∩ (B \ bad) := by
      ext v
      simp only [mem_sdiff, mem_inter]
      tauto
    rw [eq] at ok
    exact joint_iff.mpr ok

/-- Sharp worst-case common membership of two independently placed sets. -/
theorem common_iff (hm : m ≤ U.card) (hn : n ≤ U.card) (pos : 0 < k) :
    (∀ A ⊆ U, m ≤ A.card → ∀ B ⊆ U, n ≤ B.card → k ≤ (A ∩ B).card) ↔
      U.card + k ≤ m + n := by
  constructor
  · intro all
    obtain ⟨A, ha, size⟩ := exists_subset_card_eq hm
    have sz := card_sdiff_of_subset ha
    obtain ⟨T, ht, count⟩ := exists_subset_card_eq
      (show n - (U \ A).card ≤ A.card by omega)
    have disj : Disjoint (U \ A) T :=
      disjoint_left.mpr fun _ hv hv' => (mem_sdiff.mp hv).2 (ht hv')
    have tot := card_union_of_disjoint disj
    have ok := all A ha size.symm.le ((U \ A) ∪ T)
      (union_subset sdiff_subset (Subset.trans ht ha)) (by omega)
    have sub : A ∩ ((U \ A) ∪ T) ⊆ T := by
      intro v hv
      obtain ⟨ina, h⟩ := mem_inter.mp hv
      exact (mem_union.mp h).resolve_left (fun h' => (mem_sdiff.mp h').2 ina)
    have := card_le_card sub
    omega
  · intro le A ha a B hb b
    have := card_le_card (union_subset ha hb)
    have := card_union_add_card_inter A B
    omega

/-- A count-only certificate for two policies, without a placement plan. -/
theorem arbitrary_handover_iff (hm : m ≤ U.card) (hn : n ≤ U.card)
    (hq : q ≤ U.card) (hr : r ≤ U.card) :
    (∀ A ⊆ U, m ≤ A.card → ∀ B ⊆ U, n ≤ B.card → Handover U A B q r f) ↔
      3 * U.card + f < q + r + m + n := by
  let k := 2 * U.card - (q + r) + f + 1
  have eq := common_iff hm hn (show 0 < k by omega)
  have test : (∀ A ⊆ U, m ≤ A.card → ∀ B ⊆ U, n ≤ B.card → Handover U A B q r f) ↔
      U.card + k ≤ m + n := by
    rw [← eq]
    exact ⟨fun h a ha sa b hb sb => (handover_iff ha hq hr).mp (h a ha sa b hb sb),
      fun h a ha sa b hb sb => (handover_iff ha hq hr).mpr (h a ha sa b hb sb)⟩
  rw [test]
  unfold k
  omega

/-- A monotone rollout with a fixed threshold preserves exclusion. -/
theorem growing_safe (ha : A ⊆ U) (ab : A ⊆ B) (hq : q ≤ U.card)
    (old : Robust A f (fun G => Exclusive U G q q)) :
    Handover U A B q q f := by
  rw [handover_iff ha hq hq, inter_eq_left.mpr ab]
  exact (robust_exclusive_iff ha hq hq).mp old

end NetworkPQC.Threshold
