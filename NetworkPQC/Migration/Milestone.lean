module

public import NetworkPQC.Migration.Schedule
public import Mathlib.Data.Finset.Union

@[expose] public section

/-!
# A required early cohort, a frozen set and a per-wave cap

The least closed superset is the minimum cumulative adoption at a
checkpoint. It can be attained without increasing the largest atomic
wave needed to finish the rollout.
-/

namespace NetworkPQC.Migration

open Finset

section Closure

variable {V : Type} [DecidableEq V] {E : List (V × V)} {U R D : Finset V}

theorem grow_least (sub : R ⊆ D) (closed : Closed E D) (n : ℕ) : grow E R n ⊆ D := by
  induction n generalizing R with
  | zero => exact sub
  | succ n ih =>
    simp only [grow]
    split
    · exact sub
    · apply ih
      intro y mem
      rcases mem_expand.mp mem with inD | ⟨x,hx,edge⟩
      · exact sub inD
      · exact closed edge (sub hx)

def required (U : Finset V) (E : List (V × V)) (R : Finset V) := grow E R U.card

theorem required_spec (h : Internal E U) (ru : R ⊆ U) :
    R ⊆ required U E R ∧ required U E R ⊆ U ∧ Closed E (required U E R) ∧
    ∀ D, R ⊆ D → Closed E D → required U E R ⊆ D :=
  ⟨subset_grow _,grow_least ru (fun _ _ p _ => (h p).2) _,
    saturated h ru _ (Nat.le_add_left _ _),fun _ sub closed => grow_least sub closed _⟩

/-- A union of prerequisite closures is enough even when they overlap. -/
theorem required_union (h : Internal E U) (ru : R ⊆ U) :
    required U E R = R.biUnion (closure U E) := by
  obtain ⟨contains,_,closed,least⟩ := required_spec h ru
  apply Subset.antisymm
  · apply least
    · intro x hx
      exact mem_biUnion.mpr ⟨x,hx,(mem_closure h (ru hx)).mpr .refl⟩
    · intro x y edge mem
      obtain ⟨a,ha,path⟩ := mem_biUnion.mp mem
      rw [mem_closure h (ru ha)] at path
      exact mem_biUnion.mpr ⟨a,ha,(mem_closure h (ru ha)).mpr (path.tail edge)⟩
  · intro y mem
    obtain ⟨x,hx,path⟩ := mem_biUnion.mp mem
    exact closed.reach (contains hx) ((mem_closure h (ru hx)).mp path)

end Closure

section Priority

variable {V : Type} [LinearOrder V] {tests : List (Test V)}
  {U D R F : Finset V} {E : List (V × V)} {m k : ℕ}

/-- Keep the component order within each side of the checkpoint. -/
def priority (U : Finset V) (E : List (V × V)) (D : Finset V) (x : V) : ℕ :=
  if x ∈ D then schedule U E x else U.card + 1 + schedule U E x

theorem schedule_le (U : Finset V) (E : List (V × V)) (x : V) :
    schedule U E x ≤ U.card := card_le_card (filter_subset _ _)

theorem priority_ordered (h : Internal E U) (closed : Closed E D) :
    Ordered E (priority U E D) := by
  intro x y dep
  have ord := ordered_schedule h dep
  by_cases hx : x ∈ D
  · simpa [priority,hx,closed dep hx] using ord
  · have := schedule_le U E y
    unfold priority
    split <;> omega

theorem priority_point (E : List (V × V)) (du : D ⊆ U) :
    prior U (priority U E D) (U.card+1) = D := by
  ext x
  have := schedule_le U E x
  rw [prior,mem_filter]
  by_cases hx : x ∈ D
  · simp [priority,hx,du hx,Nat.lt_succ_of_le this]
  · simp [priority,hx]

theorem priority_bound (h : Internal E U) (D : Finset V) :
    AtMost U (priority U E D) (minimum U E) := by
  intro n
  let slot := if n ≤ U.card then n else n - (U.card+1)
  suffices sub : batch U (priority U E D) n ⊆ batch U (schedule U E) slot from
    (card_le_card sub).trans (atMost_schedule h slot)
  intro x hx
  obtain ⟨mem,eq⟩ := mem_filter.mp hx
  apply mem_filter.mpr
  refine ⟨mem,?_⟩
  have := schedule_le U E x
  unfold priority at eq
  unfold slot
  split at eq <;> split <;> omega

/-- R must have switched, F must still be old, and at most m IDs can
have switched at this checkpoint. Each wave of the complete rollout is
limited to k IDs. Frozen IDs may change after the checkpoint. -/
def Checkpoint (U R F : Finset V) (tests : List (Test V)) (m k : ℕ) : Prop :=
  ∃ time n, Atomic tests U time ∧ AtMost U time k ∧ R ⊆ prior U time n ∧
    Disjoint (prior U time n) F ∧ (prior U time n).card ≤ m

theorem checkpoint_iff (scope : Scoped tests U) (ru : R ⊆ U) :
    Checkpoint U R F tests m k ↔
      endpoints tests = true ∧ minimum U (needs tests) ≤ k ∧
      Disjoint (required U (needs tests) R) F ∧ (required U (needs tests) R).card ≤ m := by
  obtain ⟨contains,inside,closed,least⟩ := required_spec scope.internal ru
  constructor
  · rintro ⟨time,n,a,b,targets,frozen,cap⟩
    obtain ⟨ok,w⟩ := (atomic_minimum scope).mp ⟨time,a,b⟩
    have sub := least _ targets ((accepts_iff ok).mp (a n))
    exact ⟨ok,w,Disjoint.mono_left sub frozen,(card_le_card sub).trans cap⟩
  · rintro ⟨ok,w,frozen,cap⟩
    refine ⟨priority U (needs tests) (required U (needs tests) R), U.card+1,
      (atomic_iff scope).mpr ⟨ok,priority_ordered scope.internal closed⟩,
      fun n => (priority_bound scope.internal _ n).trans w,?_⟩
    rw [priority_point _ inside]
    exact ⟨contains,frozen,cap⟩

end Priority

end NetworkPQC.Migration
