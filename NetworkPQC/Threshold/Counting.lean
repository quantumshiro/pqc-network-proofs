module

public import NetworkPQC.Threshold.Topology

@[expose] public section

/-!
# Counts for uniformly sampled deployments, without replacement

The denominator for exactly m out of U is U.card.choose m. This is a
separate question from a worst-case guarantee about arbitrary placement.
-/

namespace NetworkPQC.Threshold.Topology

open Finset

variable {V : Type*} [DecidableEq V] {U P : Finset V}

/-- The number of size-m deployments containing *all* h required signers. -/
def coveringCount (n h m : ℕ) : ℕ := if h ≤ m then (n - h).choose (m - h) else 0

theorem count_containing (sub : P ⊆ U) (m : ℕ) :
    ((U.powersetCard m).filter (P ⊆ ·)).card = coveringCount U.card P.card m := by
  unfold coveringCount
  split
  next h =>
    rw [← card_sdiff_of_subset sub, ← card_powersetCard]
    refine card_bij' (fun d _ => d \ P) (fun t _ => t ∪ P) ?_ ?_ ?_ ?_
    · intro d hd
      obtain ⟨hm, hp⟩ := mem_filter.mp hd
      obtain ⟨hu, size⟩ := mem_powersetCard.mp hm
      exact mem_powersetCard.mpr
        ⟨sdiff_subset_sdiff hu Subset.rfl, by rw [card_sdiff_of_subset hp, size]⟩
    · intro t ht
      obtain ⟨hu, size⟩ := mem_powersetCard.mp ht
      have disj : Disjoint t P := disjoint_left.mpr fun _ hv => (mem_sdiff.mp (hu hv)).2
      refine mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨union_subset (Subset.trans hu sdiff_subset) sub, ?_⟩, subset_union_right⟩
      rw [card_union_of_disjoint disj, size, Nat.sub_add_cancel h]
    · intro d hd
      exact Finset.sdiff_union_of_subset (mem_filter.mp hd).2
    · intro t ht
      have hu := (mem_powersetCard.mp ht).1
      ext v
      constructor
      · intro hv
        obtain ⟨a, b⟩ := mem_sdiff.mp hv
        exact (mem_union.mp a).resolve_right b
      · intro hv
        exact mem_sdiff.mpr ⟨mem_union_left _ hv, (mem_sdiff.mp (hu hv)).2⟩
  next h =>
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro d hd
    obtain ⟨hm, hp⟩ := mem_filter.mp hd
    exact h ((card_le_card hp).trans_eq (mem_powersetCard.mp hm).2)

/-- The small-parameter form of the coverage probability. This is a
cross-product identity so no rounding, division by zero or independence
assumption is hidden. For h ≤ n, m ≤ n divide by C(n,h) C(n,m). -/
theorem coverage_ratio (n h m : ℕ) :
    coveringCount n h m * n.choose h = n.choose m * m.choose h := by
  by_cases le : h ≤ m
  · rw [coveringCount, ite_eq_left le, Nat.choose_mul le, Nat.mul_comm]
  · rw [coveringCount, ite_eq_right le, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge le)]
    simp

/-- Two alternate paths are not independent. Inclusion-exclusion counts
the overlapping successful deployments only once. -/
theorem count_alternatives {Q : Finset V} (p : P ⊆ U) (q : Q ⊆ U) (m : ℕ) :
    ((U.powersetCard m).filter (fun d => P ⊆ d ∨ Q ⊆ d)).card +
      coveringCount U.card (P ∪ Q).card m =
    coveringCount U.card P.card m + coveringCount U.card Q.card m := by
  rw [← count_containing (union_subset p q), ← count_containing p, ← count_containing q]
  let s := U.powersetCard m
  have both : s.filter (P ∪ Q ⊆ ·) = s.filter (P ⊆ ·) ∩ s.filter (Q ⊆ ·) := by
    ext d
    simp only [mem_filter, mem_inter, union_subset_iff]
    tauto
  have either : s.filter (fun d => P ⊆ d ∨ Q ⊆ d) = s.filter (P ⊆ ·) ∪ s.filter (Q ⊆ ·) := by
    ext d
    simp only [mem_filter, mem_union]
    tauto
  rw [either, both, card_union_add_card_inter]

end NetworkPQC.Threshold.Topology
