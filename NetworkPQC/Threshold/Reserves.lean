module

public import NetworkPQC.Threshold.Demands
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# Planned rollout with a simultaneous outage requirement

For disjoint alternatives the cheapest deployment covering t+1 paths
is both sufficient and necessary. The uniform-cost specialization gives
closed-form counts without listing the individual identities.
-/

namespace NetworkPQC.Threshold.Topology

open Finset

variable {V : Type*} [DecidableEq V] {F G : Family V} {U D : Finset V} {t m h : ℕ}

def Separate (F : Family V) : Prop :=
  ∀ p ∈ F, ∀ q ∈ F, p ≠ q → Disjoint p q

theorem one_per_path (sub : ∀ p ∈ F, p ⊆ D) (possible : ∀ p ∈ F, p.Nonempty) :
    ∃ H ⊆ D, Cuts F H ∧ H.card ≤ F.card := by
  induction F using Finset.induction_on with
  | empty => exact ⟨∅, empty_subset _, by simp [Cuts]⟩
  | @insert p F fresh ih =>
    obtain ⟨H, hs, hit, size⟩ :=
      ih (fun q hq => sub q (mem_insert_of_mem hq))
        (fun q hq => possible q (mem_insert_of_mem hq))
    obtain ⟨v, hv⟩ := possible p (mem_insert_self ..)
    refine ⟨insert v H, insert_subset (sub p (mem_insert_self ..) hv) hs, ?_, ?_⟩
    · intro q hq
      rcases mem_insert.mp hq with rfl | h
      · exact ⟨v, hv, mem_insert_self ..⟩
      obtain ⟨x, hx, hm⟩ := hit q h
      exact ⟨x, hx, mem_insert_of_mem hm⟩
    · rw [card_insert_of_notMem fresh]
      exact (card_insert_le ..).trans (Nat.succ_le_succ size)

/-- Only fully covered paths are counted, since partial ones cannot
survive even a zero-size outage. -/
theorem reserves_iff (sep : Separate F) (possible : ∀ p ∈ F, p.Nonempty) :
    Robust D t (Available F) ↔ t + 1 ≤ (F.filter (· ⊆ D)).card := by
  let live := F.filter (· ⊆ D)
  have sub : live ⊆ F := filter_subset ..
  constructor
  · intro survive
    obtain ⟨H, hs, cut, size⟩ := one_per_path
      (F := live) (D := D) (fun _ hp => (mem_filter.mp hp).2) (fun p hp => possible p (sub hp))
    by_contra! bad
    obtain ⟨p, hp, cover⟩ := survive H hs (size.trans (Nat.le_of_lt_succ bad))
    obtain ⟨v, hv, missing⟩ := cut p (mem_filter.mpr ⟨hp, Subset.trans cover sdiff_subset⟩)
    exact (mem_sdiff.mp (cover hv)).2 missing
  · intro large H _ size
    by_contra lost
    have hit : Cuts live H := by
      apply (missing_iff (U := D) (fun _ hp => (mem_filter.mp hp).2)).mp
      rintro ⟨p, hp, cover⟩
      exact lost ⟨p, sub hp, cover⟩
    have lower : live.card ≤ H.card :=
      packing_bound Subset.rfl (fun p hp q hq => sep p (sub hp) q (sub hq)) hit
    exact (Nat.not_lt_of_ge (lower.trans size)) large

theorem separate_cost (sep : Separate F) (sub : G ⊆ F) :
    (G.biUnion id).card = ∑ p ∈ G, p.card := by
  exact card_biUnion (fun _ hp _ hq => sep _ (sub hp) _ (sub hq))

/-- Variable costs. One may choose the t+1 cheapest disjoint paths. -/
theorem reserve_plan_iff (sub : ∀ p ∈ F, p ⊆ U)
    (sep : Separate F) (possible : ∀ p ∈ F, p.Nonempty) :
    (∃ D ⊆ U, D.card ≤ m ∧ Robust D t (Available F)) ↔
      ∃ G ⊆ F, G.card = t + 1 ∧ (∑ p ∈ G, p.card) ≤ m := by
  constructor
  · rintro ⟨D, _, cost, survive⟩
    obtain ⟨G, hg, size⟩ := exists_subset_card_eq ((reserves_iff sep possible).mp survive)
    have group : G ⊆ F := Subset.trans hg (filter_subset ..)
    have cover : G.biUnion id ⊆ D := all_iff.mp (fun _ hp => (mem_filter.mp (hg hp)).2)
    exact ⟨G, group, size, (separate_cost sep group).symm.trans_le
      ((card_le_card cover).trans cost)⟩
  · rintro ⟨G, hg, size, cost⟩
    have cover : G.biUnion id ⊆ U := all_iff.mp (fun p hp => sub p (hg hp))
    refine ⟨G.biUnion id, cover, (separate_cost sep hg).trans_le cost,
      (reserves_iff sep possible).mpr (size.symm.trans_le (card_le_card ?_))⟩
    intro p hp
    exact mem_filter.mpr ⟨hg hp, (all_iff.mpr Subset.rfl) p hp⟩

/-- When every alternative requires h distinct variable identities,
t+1 complete paths are necessary and sufficient. This remains true if
many other identities in U occur on none of the paths. -/
theorem uniform_reserve_iff (sub : ∀ p ∈ F, p ⊆ U) (sep : Separate F)
    (positive : 0 < h) (width : ∀ p ∈ F, p.card = h) :
    (∃ D ⊆ U, D.card ≤ m ∧ Robust D t (Available F)) ↔
      t + 1 ≤ F.card ∧ (t + 1) * h ≤ m := by
  have possible : ∀ p ∈ F, p.Nonempty :=
    fun p hp => card_pos.mp (positive.trans_eq (width p hp).symm)
  have cost (G : Family V) (hg : G ⊆ F) (size : G.card = t + 1) :
      (∑ p ∈ G, p.card) = (t + 1) * h := by
    rw [sum_congr (s₂ := G) rfl (fun p hp => width p (hg hp)), sum_const, size, Nat.nsmul_eq_mul]
  rw [reserve_plan_iff sub sep possible]
  constructor
  · rintro ⟨G, hg, size, maxCost⟩
    exact ⟨size.symm.trans_le (card_le_card hg), (cost G hg size).symm.trans_le maxCost⟩
  · rintro ⟨enough, maxCost⟩
    obtain ⟨G, hg, size⟩ := exists_subset_card_eq enough
    exact ⟨G, hg, size, (cost G hg size).trans_le maxCost⟩

/-- Preselect any m or more identities and allow t subsequent losses.
The possible remaining sets are precisely those of cardinality ≥ m-t. -/
theorem after_loss_iff {P : Finset V → Prop} (hm : m ≤ U.card) :
    (∀ D ⊆ U, m ≤ D.card → Robust D t P) ↔
      (∀ E ⊆ U, m - t ≤ E.card → P E) := by
  constructor
  · intro all E sub size
    by_cases more : m ≤ E.card
    · simpa using all E sub more ∅ (empty_subset _) (by simp)
    obtain ⟨D, hd, hu, he⟩ := exists_subsuperset_card_eq sub (Nat.le_of_not_ge more) hm
    have h := all D hu he.symm.le (D \ E) sdiff_subset
      (by rw [card_sdiff_of_subset hd]; omega)
    rwa [Finset.sdiff_sdiff_eq_self hd] at h
  · intro all D sub size B hb count
    apply all (D \ B) (Subset.trans sdiff_subset sub)
    rw [card_sdiff_of_subset hb]
    omega

theorem worst_reserve_iff (sub : ∀ p ∈ F, p ⊆ U) (hm : m ≤ U.card) :
    (∀ D ⊆ U, m ≤ D.card → Robust D t (Available F)) ↔
      U.card - (m - t) < cutNumber U F := by
  rw [after_loss_iff hm]
  exact placement_iff sub ((Nat.sub_le ..).trans hm)

theorem separate_worst_iff (sub : ∀ p ∈ F, p ⊆ U) (hm : m ≤ U.card)
    (sep : Separate F) (possible : ∀ p ∈ F, p.Nonempty) :
    (∀ D ⊆ U, m ≤ D.card → Robust D t (Available F)) ↔
      U.card + 1 - F.card + t ≤ m := by
  have hit : Cuts F U := by
    intro p hp
    obtain ⟨v, hv⟩ := possible p hp
    exact ⟨v, hv, sub p hp hv⟩
  have bound := packing_bound Subset.rfl sep hit
  have all : F.filter (· ⊆ U) = F := filter_true_of_mem sub
  rw [worst_reserve_iff sub hm, ← loss_iff sub (Nat.sub_le ..), reserves_iff sep possible, all]
  omega

end NetworkPQC.Threshold.Topology
