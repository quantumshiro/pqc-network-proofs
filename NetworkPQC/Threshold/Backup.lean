module

public import NetworkPQC.Threshold.Demands
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Lex

@[expose] public section

/-!
# Minimum deployments with reserves, including overlapping routes

The update set is chosen once, before any failure. Each destination may
use a different route after a failure. A reserve covers a first route P
and, for each v in P, a smaller reserve on routes avoiding v. Any
failure missing P leaves P intact. Otherwise one failed v in P suffices
to invoke the corresponding reserve. This recurrence does not require
independent outages or disjoint routes.
-/

namespace NetworkPQC.Threshold.Topology

open Finset

variable {V : Type*} [LinearOrder V] {D U : Finset V} {F : Family V} {m t : ℕ}

def avoiding (F : Family V) (v : V) : Family V := F.filter (v ∉ ·)

theorem robust_succ_iff :
    Robust D (t+1) (Available F) ↔
      ∃ p ∈ F, p ⊆ D ∧ ∀ v ∈ p, Robust D t (Available (avoiding F v)) := by
  constructor
  · intro h
    obtain ⟨p, hp, good⟩ := h ∅ (empty_subset _) (by simp)
    have sub : p ⊆ D := Subset.trans good sdiff_subset
    refine ⟨p, hp, sub, ?_⟩
    intro v hv B hb small
    obtain ⟨r, hr, ok⟩ := h (insert v B) (insert_subset (sub hv) hb)
      ((card_insert_le _ _).trans (Nat.succ_le_succ small))
    have avoid : v ∉ r := fun hv' => (mem_sdiff.mp (ok hv')).2 (mem_insert_self ..)
    refine ⟨r, mem_filter.mpr ⟨hr, avoid⟩, ?_⟩
    intro x hx
    obtain ⟨inD, notin⟩ := mem_sdiff.mp (ok hx)
    exact mem_sdiff.mpr ⟨inD, fun h' => notin (mem_insert_of_mem h')⟩
  · rintro ⟨p, hp, sub, backup⟩ B hb small
    by_cases loss : ∃ v ∈ p, v ∈ B
    · obtain ⟨v, hv, failed⟩ := loss
      obtain ⟨r, hr, ok⟩ := backup v hv (B.erase v) (Subset.trans (erase_subset ..) hb)
        (by rw [card_erase_of_mem failed]; omega)
      obtain ⟨member, skip⟩ := mem_filter.mp hr
      refine ⟨r, member, ?_⟩
      intro x hx
      obtain ⟨inD, notin⟩ := mem_sdiff.mp (ok hx)
      have diff : x ≠ v := fun eq => skip (eq ▸ hx)
      exact mem_sdiff.mpr ⟨inD, fun hx' => notin (mem_erase.mpr ⟨diff, hx'⟩)⟩
    · exact ⟨p, hp, fun v hv => mem_sdiff.mpr ⟨sub hv, fun hv' => loss ⟨v, hv, hv'⟩⟩⟩

/-- Keep only inclusion-minimal options when combining alternative plans. -/
def prune (F : Family V) : Family V := F.filter fun p => ∀ q ∈ F, q ⊆ p → p ⊆ q

theorem available_prune : Available (prune F) D ↔ Available F D := by
  constructor
  · rintro ⟨p, hp, sub⟩
    exact ⟨p, (mem_filter.mp hp).1, sub⟩
  · rintro ⟨p, hp, sub⟩
    let S := F.filter (· ⊆ D)
    obtain ⟨r, hr, small⟩ := S.exists_min_image Finset.card ⟨p, mem_filter.mpr ⟨hp, sub⟩⟩
    obtain ⟨mem, good⟩ := mem_filter.mp hr
    refine ⟨r, mem_filter.mpr ⟨mem, ?_⟩, good⟩
    intro q hq hsub
    have eq := eq_of_subset_of_card_le hsub
      (small q (mem_filter.mpr ⟨hq, Subset.trans hsub good⟩))
    exact eq.ge

def backup : ℕ → Family V → Family V
  | 0, F => prune F
  | t + 1, F => prune (F.biUnion fun p =>
    (plans ((p.sort (· ≤ ·)).map fun v => backup t (avoiding F v))).image (p ∪ ·))

theorem backup_iff : Available (backup t F) D ↔ Robust D t (Available F) := by
  induction t generalizing F with
  | zero =>
    rw [backup, available_prune]
    constructor
    · intro h B _ small
      have : B = ∅ := card_eq_zero.mp (by omega)
      simpa [this] using h
    · intro h
      simpa using h ∅ (empty_subset _) (by simp)
  | succ t ih =>
    rw [backup, available_prune, robust_succ_iff]
    constructor
    · rintro ⟨r, hr, sub⟩
      obtain ⟨p, hp, used⟩ := mem_biUnion.mp hr
      obtain ⟨q, hq, rfl⟩ := mem_image.mp used
      have haveAll := (plans_iff (D := D)).mp ⟨q, hq, Subset.trans subset_union_right sub⟩
      refine ⟨p, hp, Subset.trans subset_union_left sub, ?_⟩
      intro v hv
      exact ih.mp (haveAll _ (List.mem_map.mpr ⟨v, (mem_sort _).mpr hv, rfl⟩))
    · rintro ⟨p, hp, sub, rest⟩
      have haveAll : Available
          (plans ((p.sort (· ≤ ·)).map fun v => backup t (avoiding F v))) D := by
        rw [plans_iff, List.forall_mem_map]
        intro v hv
        exact ih.mpr (rest v ((mem_sort _).mp hv))
      obtain ⟨q, hq, hs⟩ := haveAll
      exact ⟨p ∪ q, mem_biUnion.mpr ⟨p, hp, mem_image.mpr ⟨q, hq, rfl⟩⟩,
        union_subset sub hs⟩

theorem backup_subset (sub : ∀ p ∈ F, p ⊆ U) : ∀ p ∈ backup t F, p ⊆ U := by
  induction t generalizing F with
  | zero =>
    intro p hp
    exact sub p (mem_filter.mp hp).1
  | succ t ih =>
    intro p hp
    rw [backup] at hp
    obtain ⟨q, hq, used⟩ := mem_biUnion.mp (mem_filter.mp hp).1
    obtain ⟨r, hr, rfl⟩ := mem_image.mp used
    apply union_subset (sub q hq)
    refine plans_subset ?_ r hr
    rw [List.forall_mem_map]
    intro v _
    exact ih (fun s hs => sub s (mem_filter.mp hs).1)

variable {fs : List (Family V)}

/-- All destinations share the same deployed set D and the same failures. -/
def joint (t : ℕ) (fs : List (Family V)) : Family V :=
  prune (plans (fs.map (backup t)))

theorem joint_iff : Available (joint t fs) D ↔
    Robust D t (fun live => ∀ G ∈ fs, Available G live) := by
  rw [joint, available_prune, plans_iff, List.forall_mem_map]
  simp only [backup_iff]
  exact ⟨fun h B hb size G hg => h G hg B hb size, fun h G hg B hb size => h B hb size G hg⟩

theorem joint_subset (sub : ∀ G ∈ fs, ∀ p ∈ G, p ⊆ U) : ∀ r ∈ joint t fs, r ⊆ U := by
  intro r hr
  refine plans_subset ?_ r (mem_filter.mp hr).1
  rw [List.forall_mem_map]
  exact fun G hg => backup_subset (sub G hg)

theorem optimal_iff (sub : ∀ G ∈ fs, ∀ p ∈ G, p ⊆ U) (hm : m ≤ U.card) :
    (∃ D ⊆ U, D.card ≤ m ∧ Robust D t (fun live => ∀ G ∈ fs, Available G live)) ↔
      least U.card (joint t fs) ≤ m := by
  rw [least_iff hm, ← planned_iff (joint_subset sub)]
  simp only [joint_iff]

/-- Sorting is only for deterministic tie breaking. -/
def shortest (F : Family V) : Finset (List V) :=
  (F.filter (fun p => ∀ q ∈ F, p.card ≤ q.card)).image (fun p => p.sort (· ≤ ·))

def recommend (F : Family V) : Option (Finset V) :=
  if h : (shortest F).Nonempty then some ((shortest F).min' h).toFinset else none

theorem recommend_none : recommend F = none ↔ ¬F.Nonempty := by
  have hs : (shortest F).Nonempty ↔ F.Nonempty := by
    constructor
    · rintro ⟨r, hr⟩
      obtain ⟨p, hp, _⟩ := mem_image.mp hr
      exact ⟨p, (mem_filter.mp hp).1⟩
    · intro h
      obtain ⟨p, hp, small⟩ := F.exists_min_image Finset.card h
      exact ⟨_, mem_image.mpr ⟨p, mem_filter.mpr ⟨hp, small⟩, rfl⟩⟩
  rw [← hs, recommend]
  split <;> simp_all

theorem recommend_spec (ok : recommend F = some D) :
    D ∈ F ∧ ∀ p ∈ F, D.card ≤ p.card := by
  rw [recommend] at ok
  split at ok
  · next h =>
    have mem := min'_mem (shortest F) h
    obtain ⟨p, hp, he⟩ := mem_image.mp mem
    rw [← he, sort_toFinset] at ok
    cases ok
    exact mem_filter.mp hp
  · contradiction

theorem joint_recommend (sub : ∀ G ∈ fs, ∀ p ∈ G, p ⊆ U)
    (ok : recommend (joint t fs) = some D) :
    D ⊆ U ∧ Robust D t (fun live => ∀ G ∈ fs, Available G live) ∧
      ∀ A, Robust A t (fun live => ∀ G ∈ fs, Available G live) → D.card ≤ A.card := by
  obtain ⟨mem, small⟩ := recommend_spec ok
  refine ⟨joint_subset sub _ mem, joint_iff.mp ⟨D, mem, Subset.rfl⟩, ?_⟩
  intro A ha
  obtain ⟨p, hp, enough⟩ := joint_iff.mpr ha
  exact (small p hp).trans (card_le_card enough)

theorem joint_impossible : recommend (joint t fs) = none ↔
    ¬∃ D, Robust D t (fun live => ∀ G ∈ fs, Available G live) := by
  rw [recommend_none]
  constructor
  · rintro no ⟨D, ok⟩
    obtain ⟨p, hp, _⟩ := joint_iff.mpr ok
    exact no ⟨p, hp⟩
  · rintro no ⟨p, hp⟩
    exact no ⟨p, joint_iff.mp ⟨p, hp, Subset.rfl⟩⟩

/-- Useful for checking concrete instances independently of the traversal
order or the implementation of the sorting routine. -/
theorem unique_recommend (sub : ∀ G ∈ fs, ∀ p ∈ G, p ⊆ U)
    (ok : Robust D t (fun live => ∀ G ∈ fs, Available G live))
    (forced : ∀ A ∈ U.powerset, A.card ≤ D.card →
      Robust A t (fun live => ∀ G ∈ fs, Available G live) → A = D) :
    recommend (joint t fs) = some D := by
  cases he : recommend (joint t fs) with
  | none => exact False.elim ((joint_impossible.mp he) ⟨D, ok⟩)
  | some A =>
    obtain ⟨hs, ha, minimal⟩ := joint_recommend sub he
    exact congrArg some (forced A (mem_powerset.mpr hs) (minimal D ok) ha)

end NetworkPQC.Threshold.Topology
