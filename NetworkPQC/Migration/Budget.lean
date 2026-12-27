module

public import NetworkPQC.Migration.Certificate

@[expose] public section

/-!
# Executable checkpoint budgets

One verified proposal decides feasibility for any checkpoint budget,
wave cap and frozen list. Its exact early cohort and optimal width let
the query decide existence across all schedules. When a wave can be
partially visible, the additional strict order test is exact as well.
-/

namespace NetworkPQC.Migration

open Finset

section Interleaving

variable {V : Type} [LinearOrder V] {U R F : Finset V} {tests : List (Test V)}
  {time : V → ℕ} {m k : ℕ}

/-- The checkpoint is between waves. Tests must also hold while any
subset of each wave has switched. -/
def InterleavedCheckpoint (U R F : Finset V) (tests : List (Test V)) (m k : ℕ) : Prop :=
  ∃ time n, Interleaved tests U time ∧ AtMost U time k ∧ R ⊆ prior U time n ∧
    Disjoint (prior U time n) F ∧ (prior U time n).card ≤ m

theorem Atomic.interleaved_of_singletons (a : Atomic tests U time)
    (scope : Scoped tests U) (bound : AtMost U time 1) :
    Interleaved tests U time := by
  obtain ⟨ok,ord⟩ := (atomic_iff scope).mp a
  apply (interleaved_iff scope).mpr
  refine ⟨ok,?_⟩
  intro x y edge ne
  apply lt_of_le_of_ne (ord edge)
  intro eq
  obtain ⟨hx,hy⟩ := scope.internal edge
  exact ne (card_le_one_iff.mp (bound (time x))
    (mem_filter.mpr ⟨hx,rfl⟩) (mem_filter.mpr ⟨hy,eq⟩))

theorem interleaved_checkpoint_iff (scope : Scoped tests U) (ru : R ⊆ U) :
    InterleavedCheckpoint U R F tests m k ↔
      Checkpoint U R F tests m k ∧ minimum U (needs tests) ≤ 1 := by
  constructor
  · rintro ⟨t,n,a,b,rest⟩
    exact ⟨⟨t,n,a.atomic,b,rest⟩,((interleaved_iff scope).mp a).2.no_cycle scope.internal⟩
  · rintro ⟨checkpoint,one⟩
    obtain ⟨ok,width,rest⟩ := (checkpoint_iff scope ru).mp checkpoint
    have small : Checkpoint U R F tests m (min 1 k) :=
      (checkpoint_iff scope ru).mpr ⟨ok,le_min one width,rest⟩
    obtain ⟨t,n,a,b,point⟩ := small
    exact ⟨t,n,a.interleaved_of_singletons scope (fun i => (b i).trans (min_le_left _ _)),
      fun i => (b i).trans (min_le_right _ _),point⟩

end Interleaving

namespace Certificate

def cohort (xs : List ℕ) (p : Proposal) :=
  xs.filter fun x => decide (p.table.time x < p.boundary)

def conflicts (xs frozen : List ℕ) (p : Proposal) :=
  let F := Std.HashSet.ofList frozen
  (cohort xs p).filter (fun x => F.contains x)

def fits (xs frozen : List ℕ) (p : Proposal) (m k : ℕ) :=
  decide (p.width ≤ k) && (conflicts xs frozen p).isEmpty && decide ((cohort xs p).length ≤ m)

variable {xs rs fs : List ℕ} {inputs : List (Test ℕ)} {p : Proposal} {m k : ℕ}

/-- The CLI uses this same decision in the two visibility modes. -/
def allows (xs frozen : List ℕ) (tests : List (Test ℕ)) (p : Proposal)
    (m k : ℕ) (expose : Bool) : Bool :=
  fits xs frozen p m k && (!expose || strict (needs tests) p.table.time)

theorem verified_scope (h : verify xs rs inputs p = true) :
    Scoped inputs xs.toFinset ∧ rs.toFinset ⊆ xs.toFinset := by
  simp only [verify,early,Bool.and_eq_true,inScope_iff,List.all_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1.1.1.1,?_⟩
  intro x hx
  simpa using (h.2.1 x (List.mem_toFinset.mp hx)).1

theorem cohort_exact (h : verify xs rs inputs p = true) :
    (cohort xs p).toFinset = required xs.toFinset (needs inputs) rs.toFinset := by
  rw [← (verified h).2.2.2.1]
  ext x
  simp [cohort,prior]

theorem conflicts_empty_iff :
    (conflicts xs fs p).isEmpty = true ↔ Disjoint (cohort xs p).toFinset fs.toFinset := by
  simp [conflicts,Finset.disjoint_left]

/-- Only the inventory needs unique IDs. Repeating a target or a frozen
ID has no effect on either side. -/
theorem fits_iff (h : verify xs rs inputs p = true) (nodup : xs.Nodup) :
    fits xs fs p m k = true ↔ Checkpoint xs.toFinset rs.toFinset fs.toFinset inputs m k := by
  obtain ⟨scope,ru⟩ := verified_scope h
  obtain ⟨a,_,width,_⟩ := verified h
  have unique : (cohort xs p).Nodup := nodup.filter _
  rw [checkpoint_iff scope ru,and_iff_right (a.endpoints_ok scope)]
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq,conflicts_empty_iff,
    ← List.toFinset_card_of_nodup unique,cohort_exact h,width,and_assoc]

theorem strict_verified_iff (h : verify xs rs inputs p = true) :
    strict (needs inputs) p.table.time = true ↔ minimum xs.toFinset (needs inputs) ≤ 1 := by
  have scope := (verified_scope h).1
  obtain ⟨a,b,width,_,strictness⟩ := verified h
  rw [strictness]
  exact ⟨fun i => ((interleaved_iff scope).mp i).2.no_cycle scope.internal,
    fun one => a.interleaved_of_singletons scope (fun n => (b n).trans (width.le.trans one))⟩

theorem fits_interleaved_iff (h : verify xs rs inputs p = true) (nodup : xs.Nodup) :
    (fits xs fs p m k && strict (needs inputs) p.table.time) = true ↔
      InterleavedCheckpoint xs.toFinset rs.toFinset fs.toFinset inputs m k := by
  obtain ⟨scope,ru⟩ := verified_scope h
  rw [Bool.and_eq_true,fits_iff h nodup,strict_verified_iff h,interleaved_checkpoint_iff scope ru]

end Certificate

end NetworkPQC.Migration
