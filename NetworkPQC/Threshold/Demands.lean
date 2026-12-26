module

public import NetworkPQC.Threshold.Search

@[expose] public section

/-!
# One deployment for a list of routing demands

Within a demand the candidates are alternatives. Between demands all
services must hold at once, on the same population and under the same loss.
A plan is the union of one candidate from each demand.
-/

namespace NetworkPQC.Threshold.Topology

open Finset

abbrev Family (V : Type*) := Finset (Finset V)

variable {V : Type*} [DecidableEq V] {U D : Finset V} {F : Family V}
  {fs : List (Family V)} {m t n : ℕ}

/-- Enumerating plans can require a product of the numbers of choices.
Use 'minimumCut' for count-only guarantees without a Cartesian product. -/
def plans : List (Family V) → Family V
  | [] => {∅}
  | G :: rest => G.biUnion fun p => (plans rest).image (p ∪ ·)

theorem plans_iff : Available (plans fs) D ↔ ∀ G ∈ fs, Available G D := by
  induction fs with
  | nil => simp [Available, plans]
  | cons G rest ih =>
    rw [List.forall_mem_cons, ← ih]
    constructor
    · rintro ⟨p, hp, cover⟩
      rw [plans, mem_biUnion] at hp
      obtain ⟨a, ha, hm⟩ := hp
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hm
      exact ⟨⟨a, ha, Subset.trans subset_union_left cover⟩,
        b, hb, Subset.trans subset_union_right cover⟩
    · rintro ⟨⟨a, ha, ca⟩, b, hb, cb⟩
      exact ⟨a ∪ b, mem_biUnion.mpr ⟨a, ha, mem_image.mpr ⟨b, hb, rfl⟩⟩, union_subset ca cb⟩

theorem plans_subset (sub : ∀ G ∈ fs, ∀ p ∈ G, p ⊆ U) : ∀ p ∈ plans fs, p ⊆ U := by
  induction fs with
  | nil => simp [plans]
  | cons G rest ih =>
    intro p hp
    obtain ⟨head, tail⟩ := List.forall_mem_cons.mp sub
    obtain ⟨a, ha, hm⟩ := mem_biUnion.mp hp
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hm
    exact union_subset (head a ha) (ih tail b hb)

/-- The sentinel n+1 denotes an impossible joint deployment. -/
def least (n : ℕ) (F : Family V) : ℕ :=
  (insert (n+1) (F.image Finset.card)).min' ⟨n+1, mem_insert_self ..⟩

omit [DecidableEq V] in
theorem least_iff (hm : m ≤ n) : least n F ≤ m ↔ ∃ p ∈ F, p.card ≤ m := by
  constructor
  · intro small
    have mem : least n F ∈ insert (n+1) (F.image Finset.card) := min'_mem _ _
    rcases mem_insert.mp mem with he | hs
    · omega
    obtain ⟨p, hp, size⟩ := mem_image.mp hs
    exact ⟨p, hp, size.trans_le small⟩
  · rintro ⟨p, hp, size⟩
    exact le_trans (min'_le _ p.card (mem_insert_of_mem (mem_image.mpr ⟨p, hp, rfl⟩))) size

theorem planned_all_iff (sub : ∀ G ∈ fs, ∀ p ∈ G, p ⊆ U) (hm : m ≤ U.card) :
    (∃ D ⊆ U, D.card ≤ m ∧ ∀ G ∈ fs, Available G D) ↔
      least U.card (plans fs) ≤ m := by
  rw [least_iff hm, ← planned_iff (plans_subset sub)]
  simp only [plans_iff]

/-- The weakest demand determines worst-case simultaneous loss tolerance.
This is a universal guarantee, so a shared failure event causes no independence issue. -/
def minimumCut (U : Finset V) : List (Family V) → ℕ
  | [] => U.card + 1
  | G :: rest => min (cutNumber U G) (minimumCut U rest)

theorem below_minimum_iff (ht : t ≤ U.card) :
    t < minimumCut U fs ↔ ∀ G ∈ fs, t < cutNumber U G := by
  induction fs with
  | nil => simp [minimumCut]; omega
  | cons G rest ih => rw [minimumCut, lt_min_iff, ih, List.forall_mem_cons]

theorem all_robust_iff (sub : ∀ G ∈ fs, ∀ p ∈ G, p ⊆ U) (ht : t ≤ U.card) :
    Robust U t (fun D => ∀ G ∈ fs, Available G D) ↔ t < minimumCut U fs := by
  rw [below_minimum_iff ht]
  exact ⟨fun h G hg => (loss_iff (sub G hg) ht).mp (fun b hb small => h b hb small G hg),
    fun h b hb small G hg => (loss_iff (sub G hg) ht).mpr (h G hg) b hb small⟩

theorem all_placements_iff (sub : ∀ G ∈ fs, ∀ p ∈ G, p ⊆ U) (hm : m ≤ U.card) :
    (∀ D ⊆ U, m ≤ D.card → ∀ G ∈ fs, Available G D) ↔
      U.card - m < minimumCut U fs := by
  rw [below_minimum_iff (Nat.sub_le ..)]
  exact ⟨fun h G hg => (placement_iff (sub G hg) hm).mp (fun d hd size => h d hd size G hg),
    fun h d hd size G hg => (placement_iff (sub G hg) hm).mpr (h G hg) d hd size⟩

def fastMinimumCut (n : ℕ) : List (List (List V)) → ℕ
  | [] => n + 1
  | ps :: rest => min (fastSearch n ps) (fastMinimumCut n rest)

theorem fastMinimumCut_eq {demands : List (List (List V))}
    (sub : ∀ ps ∈ demands, ∀ p ∈ family ps, p ⊆ U) :
    fastMinimumCut U.card demands = minimumCut U (demands.map family) := by
  induction demands with
  | nil => rfl
  | cons ps rest ih =>
    obtain ⟨head, tail⟩ := List.forall_mem_cons.mp sub
    rw [fastMinimumCut, List.map_cons, minimumCut, fastSearch_eq head, ih tail]

end NetworkPQC.Threshold.Topology
