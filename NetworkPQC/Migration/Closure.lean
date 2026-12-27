module

public import NetworkPQC.Migration.Constraints

@[expose] public section

/-!
# Executable reachability and the set forced to move with a given ID

A (possibly cyclic) chain of prerequisites is interpreted using the
reflexive transitive closure in Mathlib. Repeated expansion from a seed
saturates on a finite inventory. This also checks reachability witnesses
for a schedule produced by a separate SCC algorithm.
-/

namespace NetworkPQC.Migration

open Finset Relation

variable {V : Type} [DecidableEq V] {E : List (V × V)} {U D : Finset V} {x y : V}

abbrev Reach (E : List (V × V)) := ReflTransGen (Depends E)

omit [DecidableEq V] in
theorem Closed.reach (h : Closed E D) (start : x ∈ D) (p : Reach E x y) : y ∈ D := by
  induction p with
  | refl => exact start
  | tail _ edge ih => exact h edge ih

def expand (E : List (V × V)) (D : Finset V) : Finset V :=
  D ∪ ((E.filter fun e => decide (e.1 ∈ D)).map Prod.snd).toFinset

theorem mem_expand :
    y ∈ expand E D ↔ y ∈ D ∨ ∃ x ∈ D, Depends E x y := by
  simp only [expand, mem_union, List.mem_toFinset, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨⟨x,z⟩,⟨edge,mem⟩,eq⟩
    change z = y at eq
    exact ⟨x,mem,eq ▸ edge⟩
  · rintro ⟨x,mem,edge⟩
    exact ⟨(x,y),⟨edge,mem⟩,rfl⟩

theorem subset_expand : D ⊆ expand E D := subset_union_left

theorem expand_in (h : Internal E U) (du : D ⊆ U) : expand E D ⊆ U := by
  intro y mem
  rcases mem_expand.mp mem with inD | ⟨x,_,edge⟩
  · exact du inD
  · exact (h edge).2

theorem expand_eq : expand E D = D ↔ Closed E D := by
  constructor
  · intro eq x y edge mem
    rw [← eq]
    exact mem_expand.mpr (.inr ⟨x,mem,edge⟩)
  · intro h
    apply Subset.antisymm _ subset_expand
    intro y mem
    rcases mem_expand.mp mem with inD | ⟨x,hx,edge⟩
    · exact inD
    · exact h edge hx

def grow (E : List (V × V)) (D : Finset V) : ℕ → Finset V
  | 0 => D
  | n+1 =>
    let next := expand E D
    if next = D then D else grow E next n

theorem subset_grow (n : ℕ) : D ⊆ grow E D n := by
  induction n generalizing D with
  | zero => exact Subset.rfl
  | succ n ih =>
    simp only [grow]
    split
    · exact Subset.rfl
    · exact Subset.trans subset_expand ih

theorem saturated (h : Internal E U) (du : D ⊆ U) (n : ℕ)
    (fuel : U.card ≤ D.card + n) : Closed E (grow E D n) := by
  induction n generalizing D with
  | zero =>
    have eq := eq_of_subset_of_card_le du (by simpa using fuel)
    rw [grow,eq]
    exact fun _ _ edge _ => (h edge).2
  | succ n ih =>
    have inside := expand_in h du
    simp only [grow]
    split
    next eq => exact expand_eq.mp eq
    next ne =>
      have gain : D.card < (expand E D).card :=
        lt_of_not_ge fun le => ne (eq_of_subset_of_card_le subset_expand le).symm
      exact ih inside (by omega)

theorem grow_reachable (h : ∀ y ∈ D, Reach E x y) (n : ℕ) : ∀ y ∈ grow E D n, Reach E x y := by
  induction n generalizing D with
  | zero => exact h
  | succ n ih =>
    simp only [grow]
    split
    · exact h
    · apply ih
      intro y mem
      rcases mem_expand.mp mem with inD | ⟨u,hu,edge⟩
      · exact h y inD
      · exact (h u hu).tail edge

def closure (U : Finset V) (E : List (V × V)) (x : V) := grow E {x} U.card

theorem mem_closure (h : Internal E U) (hx : x ∈ U) :
    y ∈ closure U E x ↔ Reach E x y := by
  constructor
  · exact grow_reachable (D := {x}) (by
      intro a ha
      obtain rfl := mem_singleton.mp ha
      exact .refl) U.card y
  · exact (saturated h (singleton_subset_iff.mpr hx) U.card
      (Nat.le_add_left _ _)).reach (subset_grow _ (mem_singleton_self x))

def backward (E : List (V × V)) : List (V × V) := E.map Prod.swap

omit [DecidableEq V] in
theorem backward_dep : Depends (backward E) x y ↔ Depends E y x := by
  simp [Depends,backward,Prod.ext_iff]

omit [DecidableEq V] in
theorem Internal.backward_in (h : Internal E U) : Internal (backward E) U :=
  fun _ _ e => (h (backward_dep.mp e)).symm

omit [DecidableEq V] in
theorem backward_reach : Reach (backward E) x y ↔ Reach E y x := by
  have eq : Depends (backward E) = Function.swap (Depends E) :=
    funext fun _ => funext fun _ => propext backward_dep
  unfold Reach
  rw [eq,reflTransGen_swap]

/-- Exactly one strongly connected component of the prerequisite graph. -/
def together (U : Finset V) (E : List (V × V)) (x : V) :=
  (U ∩ closure U E x) ∩ closure U (backward E) x

theorem mem_together (h : Internal E U) (hx : x ∈ U) :
    y ∈ together U E x ↔ y ∈ U ∧ Reach E x y ∧ Reach E y x := by
  simp only [together,mem_inter,mem_closure h hx,mem_closure h.backward_in hx,
    backward_reach,and_assoc]

theorem self_together (h : Internal E U) (hx : x ∈ U) : x ∈ together U E x :=
  (mem_together h hx).mpr ⟨hx,.refl,.refl⟩

/-- An operational characterization without reference to a schedule.
No valid partial deployment can distinguish the two vertices. -/
theorem forced_iff (h : Internal E U) (hx : x ∈ U) (hy : y ∈ U) :
    y ∈ together U E x ↔ ∀ C ⊆ U, Closed E C → (x ∈ C ↔ y ∈ C) := by
  rw [mem_together h hx]
  constructor
  · rintro ⟨_,a,b⟩ C _ closed
    exact ⟨fun mx => closed.reach mx a, fun my => closed.reach my b⟩
  · intro all
    have reach (v : V) (hv : v ∈ U) :=
      all (U ∩ closure U E v) inter_subset_left (by
        intro i j dep mi
        exact mem_inter.mpr ⟨(h dep).2,(mem_closure h hv).mpr
          (((mem_closure h hv).mp (mem_inter.mp mi).2).tail dep)⟩)
    exact ⟨hy,(mem_closure h hx).mp (mem_inter.mp ((reach x hx).mp
      (mem_inter.mpr ⟨hx,(mem_closure h hx).mpr .refl⟩))).2,
      (mem_closure h hy).mp (mem_inter.mp ((reach y hy).mpr
      (mem_inter.mpr ⟨hy,(mem_closure h hy).mpr .refl⟩))).2⟩

end NetworkPQC.Migration
