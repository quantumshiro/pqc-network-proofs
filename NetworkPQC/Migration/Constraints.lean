module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Logic.Relation

@[expose] public section

/-!
# From endpoint compatibility tables to ordering obligations

A vertex represents one local change from its old configuration to its
new configuration. A test can depend on the two endpoint bits only.
All tests must pass. We distinguish observing only committed batches
from observing any subset of a batch while it is applied.
-/

namespace NetworkPQC.Migration

open Finset

variable {V : Type} [DecidableEq V]

structure Test (V : Type) where
  left : V
  right : V
  before : Bool
  leftOnly : Bool
  rightOnly : Bool
  after : Bool
  deriving DecidableEq, Repr

def Test.eval (e : Test V) (l r : Bool) : Bool :=
  if l then (if r then e.after else e.leftOnly)
  else (if r then e.rightOnly else e.before)

def Test.check (e : Test V) (D : Finset V) :=
  e.eval (decide (e.left ∈ D)) (decide (e.right ∈ D))

/-- A directed pair (x,y) says that making x visible requires y.
A failed mixed mode therefore imposes an order, possibly equality. -/
def Test.needs (e : Test V) : List (V × V) :=
  (if e.leftOnly then [] else [(e.left,e.right)]) ++
  (if e.rightOnly then [] else [(e.right,e.left)])

def endpoints (tests : List (Test V)) : Bool := tests.all fun e => e.before && e.after

def accepts (tests : List (Test V)) (D : Finset V) : Bool := tests.all (·.check D)

def needs (tests : List (Test V)) : List (V × V) := tests.flatMap Test.needs

abbrev Depends (E : List (V × V)) (x y : V) : Prop := (x,y) ∈ E

def Closed (E : List (V × V)) (D : Finset V) : Prop :=
  ∀ ⦃x y⦄, Depends E x y → x ∈ D → y ∈ D

def Scoped (tests : List (Test V)) (U : Finset V) : Prop :=
  ∀ e ∈ tests, e.left ∈ U ∧ e.right ∈ U

def Internal (E : List (V × V)) (U : Finset V) : Prop :=
  ∀ ⦃x y⦄, Depends E x y → x ∈ U ∧ y ∈ U

variable {tests : List (Test V)} {U D : Finset V} {E : List (V × V)} {x y : V}

omit [DecidableEq V] in
theorem mem_needs {e : Test V} :
    (x,y) ∈ e.needs ↔
      (e.leftOnly = false ∧ x = e.left ∧ y = e.right) ∨
      (e.rightOnly = false ∧ x = e.right ∧ y = e.left) := by
  cases h : e.leftOnly <;> cases h' : e.rightOnly <;> simp [Test.needs,h,h']

omit [DecidableEq V] in
theorem Scoped.internal (h : Scoped tests U) : Internal (needs tests) U := by
  intro x y dep
  obtain ⟨e,mem,hit⟩ := List.mem_flatMap.mp dep
  rcases mem_needs.mp hit with ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩
  · exact h _ mem
  · exact (h _ mem).symm

omit [DecidableEq V] in
theorem endpoints_iff : endpoints tests = true ↔
    ∀ e ∈ tests, e.before = true ∧ e.after = true := by
  simp [endpoints]

theorem check_iff {e : Test V} (ok : e.before = true ∧ e.after = true) :
    e.check D = true ↔ Closed e.needs D := by
  have closed : Closed e.needs D ↔
      (e.leftOnly = false → e.left ∈ D → e.right ∈ D) ∧
      (e.rightOnly = false → e.right ∈ D → e.left ∈ D) := by
    constructor
    · intro h
      exact ⟨fun bad => h (mem_needs.mpr (.inl ⟨bad,rfl,rfl⟩)),
        fun bad => h (mem_needs.mpr (.inr ⟨bad,rfl,rfl⟩))⟩
    · rintro ⟨l,r⟩ x y edge
      rcases mem_needs.mp edge with ⟨bad,rfl,rfl⟩ | ⟨bad,rfl,rfl⟩
      · exact l bad
      · exact r bad
  rw [closed]
  by_cases l : e.left ∈ D <;> by_cases r : e.right ∈ D <;>
    simp [Test.check,Test.eval,l,r,ok.1,ok.2]

theorem accepts_iff (ok : endpoints tests = true) :
    accepts tests D = true ↔ Closed (needs tests) D := by
  rw [accepts, List.all_eq_true]
  constructor
  · intro h x y dep
    obtain ⟨e,mem,edge⟩ := List.mem_flatMap.mp dep
    exact (check_iff (endpoints_iff.mp ok _ mem)).mp (h e mem) edge
  · intro h e mem
    exact (check_iff (endpoints_iff.mp ok _ mem)).mpr
      fun _ _ dep => h (List.mem_flatMap.mpr ⟨e,mem,dep⟩)

/-- The IDs already switched before wave n, and the IDs in the wave. -/
def prior (U : Finset V) (time : V → ℕ) (n : ℕ) := U.filter (fun x => time x < n)
def batch (U : Finset V) (time : V → ℕ) (n : ℕ) := U.filter (fun x => time x = n)

def AtMost (U : Finset V) (time : V → ℕ) (k : ℕ) : Prop :=
  ∀ n, (batch U time n).card ≤ k

/-- Only the completed waves are visible to dependent tests. -/
def Atomic (tests : List (Test V)) (U : Finset V) (time : V → ℕ) : Prop :=
  ∀ n, accepts tests (prior U time n) = true

/-- Any subset of the current wave may already be visible. -/
def Interleaved (tests : List (Test V)) (U : Finset V) (time : V → ℕ) : Prop :=
  ∀ n, ∀ X ⊆ batch U time n, accepts tests (prior U time n ∪ X) = true

def Ordered (E : List (V × V)) (time : V → ℕ) : Prop :=
  ∀ ⦃x y⦄, Depends E x y → time y ≤ time x

def Separated (E : List (V × V)) (time : V → ℕ) : Prop :=
  ∀ ⦃x y⦄, Depends E x y → x ≠ y → time y < time x

variable {time : V → ℕ}

theorem Interleaved.atomic (h : Interleaved tests U time) : Atomic tests U time := by
  intro n
  simpa using h n ∅ (empty_subset _)

theorem Atomic.endpoints_ok (h : Atomic tests U time) (scope : Scoped tests U) :
    endpoints tests = true := by
  refine endpoints_iff.mpr ?_
  intro e mem
  obtain ⟨l,r⟩ := scope e mem
  have before := List.all_eq_true.mp (h 0) e mem
  have after := List.all_eq_true.mp (h (time e.left + time e.right + 1)) e mem
  constructor
  · simpa [Test.check,Test.eval,prior] using before
  · have a : time e.left < time e.left + time e.right + 1 := by omega
    have b : time e.right < time e.left + time e.right + 1 := by omega
    simpa [Test.check,Test.eval,prior,l,r,a,b] using after

theorem atomic_iff (scope : Scoped tests U) :
    Atomic tests U time ↔ endpoints tests = true ∧ Ordered (needs tests) time := by
  constructor
  · intro h
    have ok := h.endpoints_ok scope
    refine ⟨ok,?_⟩
    intro x y dep
    have closed := (accepts_iff ok).mp (h (time x + 1))
    have mem : x ∈ prior U time (time x + 1) :=
      mem_filter.mpr ⟨(scope.internal dep).1,Nat.lt_succ_self _⟩
    exact Nat.le_of_lt_succ (mem_filter.mp (closed dep mem)).2
  · rintro ⟨ok,ord⟩ n
    apply (accepts_iff ok).mpr
    intro x y dep h
    exact mem_filter.mpr ⟨(scope.internal dep).2,lt_of_le_of_lt (ord dep) (mem_filter.mp h).2⟩

theorem interleaved_iff (scope : Scoped tests U) :
    Interleaved tests U time ↔ endpoints tests = true ∧ Separated (needs tests) time := by
  constructor
  · intro h
    have ok := h.atomic.endpoints_ok scope
    refine ⟨ok,?_⟩
    intro x y dep ne
    have one : {x} ⊆ batch U time (time x) :=
      singleton_subset_iff.mpr (mem_filter.mpr ⟨(scope.internal dep).1,rfl⟩)
    have closed := (accepts_iff ok).mp (h (time x) _ one)
    have hy := closed dep (mem_union_right _ (mem_singleton_self x))
    exact (mem_filter.mp ((mem_union.mp hy).resolve_right
      fun he => ne (mem_singleton.mp he).symm)).2
  · rintro ⟨ok,ord⟩ n X sub
    apply (accepts_iff ok).mpr
    intro x y dep h
    by_cases eq : x = y
    · exact eq ▸ h
    have le : time x ≤ n := by
      rcases mem_union.mp h with a | b
      · exact (mem_filter.mp a).2.le
      · exact (mem_filter.mp (sub b)).2.le
    exact mem_union_left _ (mem_filter.mpr ⟨(scope.internal dep).2,
      lt_of_lt_of_le (ord dep eq) le⟩)

end NetworkPQC.Migration
