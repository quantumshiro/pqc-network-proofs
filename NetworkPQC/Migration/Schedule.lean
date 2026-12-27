module

public import NetworkPQC.Migration.Closure
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Lex
public import Mathlib.Order.Prod.Lex.Basic

@[expose] public section

/-!
# Exact simultaneous change threshold

For an atomic wave the minimum possible maximum batch size equals the
size of the largest strongly connected component. If partial waves are
visible, each component must have size at most one. We explicitly build
a schedule using only finite sets and a deterministic tie break.
-/

namespace NetworkPQC.Migration

open Finset

section Lower

variable {V : Type} {E : List (V × V)} {U : Finset V}
  {time : V → ℕ} {x y : V} {k : ℕ}

theorem Ordered.reach (ord : Ordered E time) (p : Reach E x y) : time y ≤ time x := by
  induction p with
  | refl => exact le_rfl
  | tail _ edge ih => exact le_trans (ord edge) ih

theorem Separated.ordered (ord : Separated E time) : Ordered E time := by
  intro a b dep
  by_cases eq : a = b
  · rw [eq]
  · exact (ord dep eq).le

theorem Separated.reach (ord : Separated E time) (p : Reach E x y) :
    x = y ∨ time y < time x := by
  induction p with
  | refl => exact .inl rfl
  | @tail b c path edge ih =>
    by_cases eq : b = c
    · exact eq ▸ ih
    · exact .inr (lt_of_lt_of_le (ord edge eq) (ord.ordered.reach path))

variable [DecidableEq V]

def minimum (U : Finset V) (E : List (V × V)) : ℕ :=
  U.sup fun x => (together U E x).card

theorem minimum_le : minimum U E ≤ k ↔ ∀ x ∈ U, (together U E x).card ≤ k := by
  rw [minimum,Finset.sup_le_iff]

theorem Ordered.simultaneous (ord : Ordered E time) (h : Internal E U) (hx : x ∈ U) :
    together U E x ⊆ batch U time (time x) := by
  intro y mem
  obtain ⟨hy,xy,yx⟩ := (mem_together h hx).mp mem
  exact mem_filter.mpr ⟨hy,le_antisymm (ord.reach xy) (ord.reach yx)⟩

theorem lower (h : Internal E U) (ord : Ordered E time) (width : AtMost U time k) :
    minimum U E ≤ k :=
  minimum_le.mpr fun x hx => le_trans (card_le_card (ord.simultaneous h hx)) (width (time x))

theorem Separated.no_cycle (ord : Separated E time) (h : Internal E U) :
    minimum U E ≤ 1 := by
  apply minimum_le.mpr
  intro x hx
  suffices sub : together U E x ⊆ {x} from (card_le_card sub).trans (by simp)
  intro y mem
  obtain ⟨_,xy,yx⟩ := (mem_together h hx).mp mem
  exact mem_singleton.mpr ((ord.reach xy).resolve_right
    (not_lt_of_ge (ord.ordered.reach yx))).symm

end Lower

section Construction

variable {V : Type} [LinearOrder V] {U : Finset V} {E : List (V × V)}
  {x y : V} {tests : List (Test V)} {k : ℕ}

/-- A predecessor must have a smaller closure or the very same closure.
Sort only to separate incomparable components of identical cardinality. -/
def key (U : Finset V) (E : List (V × V)) (x : V) : ℕ ×ₗ List V :=
  let C := closure U E x
  toLex (C.card,C.sort (· ≤ ·))

def schedule (U : Finset V) (E : List (V × V)) (x : V) : ℕ :=
  (U.filter fun y => key U E y < key U E x).card

theorem earlier (hx : x ∈ U) (lt : key U E x < key U E y) :
    schedule U E x < schedule U E y := by
  apply card_lt_card
  constructor
  · intro z hz
    obtain ⟨mem,h⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem,lt_trans h lt⟩
  · intro sub
    exact lt_irrefl _ (mem_filter.mp (sub (mem_filter.mpr ⟨hx,lt⟩))).2

theorem closure_eq_iff (h : Internal E U) (hx : x ∈ U) (hy : y ∈ U) :
    closure U E x = closure U E y ↔ Reach E x y ∧ Reach E y x := by
  constructor
  · intro eq
    constructor
    · rw [← mem_closure h hx,eq,mem_closure h hy]
    · rw [← mem_closure h hy,← eq,mem_closure h hx]
  · rintro ⟨a,b⟩
    ext v
    rw [mem_closure h hx,mem_closure h hy]
    exact ⟨fun p => b.trans p,fun p => a.trans p⟩

theorem same_wave_iff (h : Internal E U) (hx : x ∈ U) (hy : y ∈ U) :
    schedule U E x = schedule U E y ↔ Reach E x y ∧ Reach E y x := by
  rw [← closure_eq_iff h hx hy]
  constructor
  · intro eq
    have equal : key U E x = key U E y := by
      rcases lt_trichotomy (key U E x) (key U E y) with a | a | a
      · exact False.elim ((earlier hx a).ne eq)
      · exact a
      · exact False.elim ((earlier hy a).ne eq.symm)
    have lists := congrArg (fun z : ℕ ×ₗ List V => (ofLex z).2.toFinset) equal
    simpa [key] using lists
  · intro eq
    have keys : key U E x = key U E y := by simp [key,eq]
    simp [schedule,keys]

theorem ordered_schedule (h : Internal E U) : Ordered E (schedule U E) := by
  intro x y edge
  obtain ⟨hx,hy⟩ := h edge
  have sub : closure U E y ⊆ closure U E x := by
    intro z mem
    exact (mem_closure h hx).mpr (((mem_closure h hy).mp mem).head edge)
  by_cases eq : closure U E y = closure U E x
  · exact ((same_wave_iff h hy hx).mpr ((closure_eq_iff h hy hx).mp eq)).le
  · have small := card_lt_card (ssubset_of_subset_of_ne sub eq)
    exact (earlier hy (Prod.Lex.toLex_lt_toLex.mpr (.inl small) :
      key U E y < key U E x)).le

theorem batch_eq (h : Internal E U) (hx : x ∈ U) :
    batch U (schedule U E) (schedule U E x) = together U E x := by
  ext y
  rw [batch,mem_filter,mem_together h hx]
  exact and_congr_right fun hy => (eq_comm.trans (same_wave_iff h hx hy))

theorem atMost_schedule (h : Internal E U) : AtMost U (schedule U E) (minimum U E) := by
  intro n
  rcases (batch U (schedule U E) n).eq_empty_or_nonempty with empty | ⟨x,hx⟩
  · simp [empty]
  · obtain ⟨mem,rfl⟩ := mem_filter.mp hx
    rw [batch_eq h mem]
    exact minimum_le.mp le_rfl x mem

theorem atomic_minimum (scope : Scoped tests U) :
    (∃ time, Atomic tests U time ∧ AtMost U time k) ↔
      endpoints tests = true ∧ minimum U (needs tests) ≤ k := by
  constructor
  · rintro ⟨_,a,b⟩
    obtain ⟨ok,ord⟩ := (atomic_iff scope).mp a
    exact ⟨ok,lower scope.internal ord b⟩
  · rintro ⟨ok,le⟩
    exact ⟨_,(atomic_iff scope).mpr ⟨ok,ordered_schedule scope.internal⟩,
      fun n => (atMost_schedule scope.internal n).trans le⟩

theorem interleaved_minimum (scope : Scoped tests U) :
    (∃ time, Interleaved tests U time ∧ AtMost U time k) ↔
      endpoints tests = true ∧ minimum U (needs tests) ≤ min 1 k := by
  constructor
  · rintro ⟨time,a,b⟩
    obtain ⟨ok,ord⟩ := (interleaved_iff scope).mp a
    exact ⟨ok,le_min (ord.no_cycle scope.internal) (lower scope.internal ord.ordered b)⟩
  · rintro ⟨ok,le⟩
    obtain ⟨one,small⟩ := le_min_iff.mp le
    refine ⟨schedule U (needs tests),(interleaved_iff scope).mpr ⟨ok,?_⟩,
      fun n => (atMost_schedule scope.internal n).trans small⟩
    intro a b dep ne
    have ord := ordered_schedule scope.internal dep
    obtain ⟨ha,hb⟩ := scope.internal dep
    apply lt_of_le_of_ne ord
    intro eq
    have hb' := (mem_together scope.internal ha).mpr
      ⟨hb,(same_wave_iff scope.internal ha hb).mp eq.symm⟩
    exact ne (card_le_one_iff.mp (minimum_le.mp one _ ha)
      (self_together scope.internal ha) hb')

end Construction

end NetworkPQC.Migration
