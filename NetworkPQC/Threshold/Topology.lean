module

public import NetworkPQC.Threshold.Quorum
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Union

@[expose] public section

/-!
# Placement and simultaneous losses for a family of routes

F is the finite family of possible signer sets for one destination.
U counts the identities still subject to placement decisions. Permanently
available signers may be subtracted from each route beforehand.
-/

namespace NetworkPQC.Threshold.Topology

open Finset

variable {V : Type*} [DecidableEq V] {U D H : Finset V} {F : Finset (Finset V)}
  {m t : ℕ}

abbrev Available (F : Finset (Finset V)) (D : Finset V) : Prop :=
  ∃ p ∈ F, p ⊆ D

abbrev Cuts (F : Finset (Finset V)) (H : Finset V) : Prop :=
  ∀ p ∈ F, ∃ v ∈ p, v ∈ H

omit [DecidableEq V] in
theorem available_mono {D' : Finset V} (sub : D ⊆ D') (h : Available F D) :
    Available F D' := by
  obtain ⟨p, hp, hs⟩ := h
  exact ⟨p, hp, Subset.trans hs sub⟩

theorem all_iff : (∀ p ∈ F, p ⊆ D) ↔ F.biUnion id ⊆ D := by
  constructor
  · intro h v hv
    obtain ⟨p, hp, hm⟩ := mem_biUnion.mp hv
    exact h p hp hm
  · intro h p hp v hv
    exact h (mem_biUnion.mpr ⟨p, hp, hv⟩)

omit [DecidableEq V] in
/-- If the operator can choose the identities, the shortest feasible
signer set determines the minimum deployment cost. -/
theorem planned_iff (sub : ∀ p ∈ F, p ⊆ U) :
    (∃ D ⊆ U, D.card ≤ m ∧ Available F D) ↔ ∃ p ∈ F, p.card ≤ m := by
  constructor
  · rintro ⟨_, -, size, p, hp, cover⟩
    exact ⟨p, hp, (card_le_card cover).trans size⟩
  · rintro ⟨p, hp, size⟩
    exact ⟨p, sub p hp, size, p, hp, Subset.rfl⟩

/-- This exhaustive definition is for small examples. The threshold proofs
do not require enumerating subsets. The sentinel |U|+1 represents no cut. -/
def cutSizes (U : Finset V) (F : Finset (Finset V)) : Finset ℕ :=
  insert (U.card + 1) ((U.powerset.filter (Cuts F)).image Finset.card)

def cutNumber (U : Finset V) (F : Finset (Finset V)) : ℕ :=
  (cutSizes U F).min' ⟨U.card + 1, mem_insert_self ..⟩

theorem below_cut_iff (ht : t ≤ U.card) :
    t < cutNumber U F ↔ ∀ H ⊆ U, Cuts F H → t < H.card := by
  refine (lt_min'_iff (cutSizes U F) ⟨U.card + 1, mem_insert_self ..⟩).trans ?_
  constructor
  · intro all H sub cut
    exact all _ (mem_insert_of_mem (mem_image.mpr
      ⟨H, mem_filter.mpr ⟨mem_powerset.mpr sub, cut⟩, rfl⟩))
  · intro all k hk
    rcases mem_insert.mp hk with he | hm
    · omega
    obtain ⟨H, hs, rfl⟩ := mem_image.mp hm
    obtain ⟨sub, cut⟩ := mem_filter.mp hs
    exact all H (mem_powerset.mp sub) cut

theorem missing_iff (sub : ∀ p ∈ F, p ⊆ U) :
    ¬Available F (U \ H) ↔ Cuts F H := by
  constructor
  · intro lost p hp
    by_contra! clear
    exact lost ⟨p, hp, fun v hv => mem_sdiff.mpr ⟨sub p hp hv, clear v hv⟩⟩
  · rintro cut ⟨p, hp, cover⟩
    obtain ⟨v, hv, bad⟩ := cut p hp
    exact (mem_sdiff.mp (cover hv)).2 bad

/-- Up to t simultaneous omissions at arbitrary locations. -/
theorem loss_iff (sub : ∀ p ∈ F, p ⊆ U) (ht : t ≤ U.card) :
    Robust U t (Available F) ↔ t < cutNumber U F := by
  rw [below_cut_iff ht]
  constructor
  · intro survive H hs cut
    by_contra! small
    exact (missing_iff sub).mpr cut (survive H hs small)
  · intro large H hs small
    by_contra lost
    exact (large H hs ((missing_iff sub).mp lost)).not_ge small

/-- Sharp threshold for arbitrary placement of at least m PQ signers. -/
theorem placement_iff (sub : ∀ p ∈ F, p ⊆ U) (hm : m ≤ U.card) :
    (∀ D ⊆ U, m ≤ D.card → Available F D) ↔ U.card - m < cutNumber U F := by
  rw [← loss_iff sub (Nat.sub_le _ _)]
  constructor
  · intro all H hs size
    apply all _ sdiff_subset
    rw [card_sdiff_of_subset hs]
    omega
  · intro h D hd size
    have ha := h (U \ D) sdiff_subset (by rw [card_sdiff_of_subset hd]; omega)
    rwa [Finset.sdiff_sdiff_eq_self hd] at ha

/-- For a partially updated system, only paths covered *already* can
survive further simultaneous losses. -/
theorem maintenance_iff (ht : t ≤ D.card) :
    Robust D t (Available F) ↔ t < cutNumber D (F.filter (· ⊆ D)) := by
  rw [← loss_iff (fun _ h => (mem_filter.mp h).2) ht]
  constructor
  · intro survive H hs size
    obtain ⟨p, hp, cover⟩ := survive H hs size
    exact ⟨p, mem_filter.mpr ⟨hp, Subset.trans cover sdiff_subset⟩, cover⟩
  · intro survive H hs size
    obtain ⟨p, hp, cover⟩ := survive H hs size
    exact ⟨p, (mem_filter.mp hp).1, cover⟩

/-- A certificate of resilience without exponential search. One member
of a cut must be spent on each disjoint candidate. The argument does
not assume that a maximum packing always equals the minimum cut. -/
theorem packing_bound {paths : Finset (Finset V)}
    (subset : paths ⊆ F)
    (disj : ∀ p ∈ paths, ∀ q ∈ paths, p ≠ q → Disjoint p q)
    (cut : Cuts F H) : paths.card ≤ H.card := by
  choose pick hpick using
    (show ∀ p ∈ paths, ∃ v, v ∈ p ∧ v ∈ H from fun p hp => cut p (subset hp))
  refine card_le_card_of_injective
    (f := fun x : ↥paths => (⟨pick x.val x.property, (hpick _ x.property).2⟩ : ↥H)) ?_
  intro x y he
  apply Subtype.ext
  by_contra ne
  have eq : pick x.val x.property = pick y.val y.property := congrArg Subtype.val he
  have hx := (hpick _ x.property).1
  have hy := (hpick _ y.property).1
  exact disjoint_left.mp (disj _ x.property _ y.property ne) hx (eq.symm ▸ hy)

/-- A matching pair of a disjoint packing and a cut certifies the exact
threshold for this instance, even when U is large. -/
theorem certified_iff {paths : Finset (Finset V)}
    (sub : ∀ p ∈ F, p ⊆ U) (ht : t ≤ U.card)
    (subset : paths ⊆ F)
    (disj : ∀ p ∈ paths, ∀ q ∈ paths, p ≠ q → Disjoint p q)
    (hs : H ⊆ U) (cut : Cuts F H) (equal : paths.card = H.card) :
    Robust U t (Available F) ↔ t < paths.card := by
  rw [loss_iff sub ht, below_cut_iff ht]
  exact ⟨fun h => equal.symm ▸ h H hs cut,
    fun h _ _ hc => lt_of_lt_of_le h (packing_bound subset disj hc)⟩

end NetworkPQC.Threshold.Topology
