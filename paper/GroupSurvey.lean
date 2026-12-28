import CompactSampling
import QuotaSearch

/-!
# From a compact inventory to a certified minimum

The size fields count all eligible unconfirmed signers, including the
listed ones. The identities not appearing on paths need no storage.
-/

namespace Paper.GroupSurvey

open Finset Paper.CompactSampling Paper.QuotaSearch Paper.Scale
open NetworkPQC.Adoption.KnownSigners

set_option autoImplicit false

structure Inventory where
  n : ℕ
  h : ℕ
  P : Finset ℕ
  Q : Finset ℕ
  S : Finset ℕ
  t : ℕ
  ds : List (List (List ℕ))

namespace Inventory

variable (a : Inventory)

def paths := a.ds.flatten.flatten.toFinset

def Valid : Prop :=
  a.P.card ≤ a.n ∧ a.Q.card ≤ a.h ∧ Disjoint a.P a.Q ∧
  Disjoint a.P a.S ∧ Disjoint a.Q a.S ∧ a.P ⊆ a.paths ∧ a.Q ⊆ a.paths ∧ a.S ⊆ a.paths

instance : Decidable a.Valid := by unfold Valid; infer_instance

def Represents (G H : Finset ℕ) : Prop :=
  G.card = a.n ∧ H.card = a.h ∧ Disjoint G H ∧ Disjoint G a.S ∧ Disjoint H a.S ∧
  G ∩ a.paths = a.P ∧ H ∩ a.paths = a.Q

/-- Each well-formed compact input extends to two disjoint groups of
the promised sizes. There is no constraint on the fresh identifiers
beyond disjointness and absence from the path list. -/
theorem extend (v : a.Valid) : ∃ G H, a.Represents G H := by
  obtain ⟨lc,rc,pq,ps,qs,pp,qp,sp⟩ := v
  let b := a.paths.sup id + 1
  let m := b + (a.n - a.P.card)
  let e := m + (a.h - a.Q.card)
  let X := Ico b m
  let Y := Ico m e
  have small {i} (hi : i ∈ a.paths) : i < b :=
    Nat.lt_succ_of_le (le_sup (f := id) hi)
  have xb : Disjoint X a.paths := disjoint_left.mpr fun _ hi hj =>
    (not_lt_of_ge (mem_Ico.mp hi).1) (small hj)
  have yb : Disjoint Y a.paths := disjoint_left.mpr fun _ hi hj =>
    (not_lt_of_ge ((Nat.le_add_right b _).trans (mem_Ico.mp hi).1)) (small hj)
  have xy : Disjoint X Y := disjoint_left.mpr fun _ hi hj =>
    (not_lt_of_ge (mem_Ico.mp hj).1) (mem_Ico.mp hi).2
  refine ⟨a.P ∪ X, a.Q ∪ Y, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_union_of_disjoint (xb.mono_right pp).symm,show X = Ico b m from rfl,Nat.card_Ico]
    unfold m
    omega
  · rw [card_union_of_disjoint (yb.mono_right qp).symm,show Y = Ico m e from rfl,Nat.card_Ico]
    unfold e
    omega
  · exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨pq,(yb.mono_right pp).symm⟩,
      disjoint_union_right.mpr ⟨xb.mono_right qp,xy⟩⟩
  · exact disjoint_union_left.mpr ⟨ps,xb.mono_right sp⟩
  · exact disjoint_union_left.mpr ⟨qs,yb.mono_right sp⟩
  · rw [union_inter_distrib_right,inter_eq_left.mpr pp,disjoint_iff_inter_eq_empty.mp xb,union_empty]
  · rw [union_inter_distrib_right,inter_eq_left.mpr qp,disjoint_iff_inter_eq_empty.mp yb,union_empty]

def rate (k l : ℕ) : ℚ := evaluate a.n a.h k l a.P a.Q a.S a.t a.ds

/-- Any two completions of the inventory give the same entire table. -/
theorem exact {G H : Finset ℕ} (rep : a.Represents G H) :
    Exact G H a.S a.t a.ds a.rate := by
  obtain ⟨left,right,_,_,_,lp,rp⟩ := rep
  intro k l hk hl
  rw [rate,← left,← right,← lp,← rp]
  apply evaluate_cover a.t inter_subset_left inter_subset_left Subset.rfl
    _ _ inter_subset_left hk hl
  · exact Subset.trans sdiff_subset (by rw [inter_comm]; exact Subset.rfl)
  · exact Subset.trans sdiff_subset (by rw [inter_comm]; exact Subset.rfl)

def first (p : Plan) (goal : ℚ) := minimum p a.n a.h a.rate goal

theorem monotone (v : a.Valid) (p : Plan) : Monotone (value p a.n a.h a.rate) := by
  obtain ⟨G,H,rep⟩ := a.extend v
  rw [← rep.1, ← rep.2.1]
  exact value_mono p (a.exact rep)

theorem first_iff (v : a.Valid) (p : Plan) {goal : ℚ} {m : ℕ} :
    a.first p goal = some m ↔ m ≤ a.n + a.h ∧ goal ≤ value p a.n a.h a.rate m ∧
      ∀ i < m, value p a.n a.h a.rate i < goal :=
  minimum_some_of_mono (a.monotone v p)

theorem impossible_iff (v : a.Valid) (p : Plan) {goal : ℚ} :
    a.first p goal = none ↔ ∀ i ≤ a.n + a.h, value p a.n a.h a.rate i < goal :=
  minimum_none_of_mono (a.monotone v p)

end Inventory

end Paper.GroupSurvey
