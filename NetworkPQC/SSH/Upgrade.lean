module

public import NetworkPQC.SSH.Fleet

@[expose] public section

/-!
# Optimum SSH compatibility upgrade on a complete client-server mesh

An upgrade enables a missing hybrid KEX without changing the host key
or its trust. All endpoints are assumed eligible, so the objective
counts only KEXINIT interoperability. Each client and server role is
charged once, independently of the number of peers it serves.
-/

namespace NetworkPQC.SSH.Fleet

open Finset

def extend (a : Offer) : Offer :=
  { a with exchanges := (a.exchanges ++ [Kex.mlkem768x25519,Kex.sntrup761x25519]).eraseDups }

theorem extended {a : Offer} (ok : kind a ≠ .unavailable) : kind (extend a) = .both := by
  have h : Host.mldsa44Ed25519 ∈ a.hosts := by
    by_contra bad
    apply ok
    simp [kind,ml,sn,Offer.advertises,bad,classify]
  simp [kind,extend,ml,sn,Offer.advertises,h,classify]

variable {C S : Type} [DecidableEq C] [DecidableEq S]

def update (c : C → Offer) (X : Finset C) (i : C) :=
  if i ∈ X then extend (c i) else c i

def Mesh (U : Finset C) (V : Finset S) (c : C → Offer) (s : S → Offer)
    (X : Finset C) (Y : Finset S) : Prop :=
  ∀ i ∈ U, ∀ j ∈ V, canMatch (update c X i) (update s Y j) = true

instance (U : Finset C) (V : Finset S) (c : C → Offer) (s : S → Offer)
    (X : Finset C) (Y : Finset S) : Decidable (Mesh U V c s X Y) := by
  unfold Mesh
  infer_instance

variable {U X X' : Finset C} {V Y Y' : Finset S} {c : C → Offer} {s : S → Offer}

theorem update_iff {i : C} {j : S}
    (a : kind (c i) ≠ .unavailable) (b : kind (s j) ≠ .unavailable) :
    canMatch (update c X i) (update s Y j) = true ↔
      canMatch (c i) (s j) = true ∨ i ∈ X ∨ j ∈ Y := by
  by_cases x : i ∈ X <;> by_cases y : j ∈ Y <;>
    simp [update,x,y,kinds_iff,extended a,extended b,a,b]

omit [DecidableEq C] [DecidableEq S] in
/-- Cover a complete rectangle of incompatible pairs. Either all
clients on one side or all servers on the other must be updated. -/
theorem rectangle_iff :
    (∀ i ∈ U, ∀ j ∈ V, i ∈ X ∨ j ∈ Y) ↔ U ⊆ X ∨ V ⊆ Y := by
  constructor
  · intro all
    by_cases left : U ⊆ X
    · exact .inl left
    · obtain ⟨i,hi,hx⟩ := not_subset.mp left
      exact .inr fun j hj => (all i hi j hj).resolve_left hx
  · rintro (a|b) i hi j hj
    · exact .inl (a hi)
    · exact .inr (b hj)

theorem mesh_iff (hc : ∀ i ∈ U, kind (c i) ≠ .unavailable)
    (hs : ∀ j ∈ V, kind (s j) ≠ .unavailable) :
    Mesh U V c s X Y ↔
      (group U c .mlOnly ⊆ X ∨ group V s .snOnly ⊆ Y) ∧
      (group U c .snOnly ⊆ X ∨ group V s .mlOnly ⊆ Y) := by
  rw [← rectangle_iff,← rectangle_iff]
  constructor
  · intro all
    constructor
    · intro i hi j hj
      obtain ⟨ai,ki⟩ := mem_filter.mp hi
      obtain ⟨aj,kj⟩ := mem_filter.mp hj
      have eq := (update_iff (hc i ai) (hs j aj)).mp (all i ai j aj)
      exact eq.resolve_left (fun ok => ((kinds_iff _ _).mp ok).2.2 (.inl ⟨ki,kj⟩))
    · intro i hi j hj
      obtain ⟨ai,ki⟩ := mem_filter.mp hi
      obtain ⟨aj,kj⟩ := mem_filter.mp hj
      have eq := (update_iff (hc i ai) (hs j aj)).mp (all i ai j aj)
      exact eq.resolve_left (fun ok => ((kinds_iff _ _).mp ok).2.2 (.inr ⟨ki,kj⟩))
  · rintro ⟨a,b⟩ i hi j hj
    rw [update_iff (hc i hi) (hs j hj),kinds_iff]
    by_cases hit : i ∈ X ∨ j ∈ Y
    · exact .inr hit
    refine .inl ⟨hc i hi,hs j hj,?_⟩
    rintro (⟨u,v⟩|⟨u,v⟩)
    · exact hit (a i (mem_filter.mpr ⟨hi,u⟩) j (mem_filter.mpr ⟨hj,v⟩))
    · exact hit (b i (mem_filter.mpr ⟨hi,u⟩) j (mem_filter.mpr ⟨hj,v⟩))

def cost (U : Finset C) (V : Finset S) (c : C → Offer) (s : S → Offer) :=
  min (group U c .mlOnly).card (group V s .snOnly).card +
  min (group U c .snOnly).card (group V s .mlOnly).card

theorem rectangle_cost (h : U ⊆ X ∨ V ⊆ Y) :
    min U.card V.card ≤ (U ∩ X).card + (V ∩ Y).card := by
  rcases h with a | b
  · rw [inter_eq_left.mpr a]; omega
  · rw [inter_eq_left.mpr b]; omega

theorem disjoint_cost (h : Disjoint X X') :
    (X ∩ U).card + (X' ∩ U).card ≤ U.card := by
  rw [← card_union_of_disjoint (h.mono inter_subset_left inter_subset_left)]
  exact card_le_card (union_subset inter_subset_right inter_subset_right)

theorem cost_le (hc : ∀ i ∈ U, kind (c i) ≠ .unavailable)
    (hs : ∀ j ∈ V, kind (s j) ≠ .unavailable) (done : Mesh U V c s X Y) :
    cost U V c s ≤ X.card + Y.card := by
  obtain ⟨left,right⟩ := (mesh_iff hc hs).mp done
  have L := rectangle_cost left
  have R := rectangle_cost right
  have C1 := disjoint_cost (U := X) (apart U c)
  have S1 := disjoint_cost (U := Y) (apart V s)
  unfold cost
  omega

def side (U : Finset C) (V : Finset S) : Finset C × Finset S :=
  if U.card ≤ V.card then (U,∅) else (∅,V)

omit [DecidableEq C] [DecidableEq S] in
theorem side_spec (U : Finset C) (V : Finset S) :
    let p := side U V
    p.1 ⊆ U ∧ p.2 ⊆ V ∧ (U ⊆ p.1 ∨ V ⊆ p.2) ∧ p.1.card + p.2.card = min U.card V.card := by
  unfold side
  split
  · rename_i h; simp [min_eq_left h]
  · rename_i h; simp [min_eq_right (le_of_not_ge h)]

def plan (U : Finset C) (V : Finset S) (c : C → Offer) (s : S → Offer) : Finset C × Finset S :=
  let a := side (group U c .mlOnly) (group V s .snOnly)
  let b := side (group U c .snOnly) (group V s .mlOnly)
  (a.1 ∪ b.1,a.2 ∪ b.2)

theorem plan_spec (hc : ∀ i ∈ U, kind (c i) ≠ .unavailable)
    (hs : ∀ j ∈ V, kind (s j) ≠ .unavailable) :
    let p := plan U V c s
    p.1 ⊆ U ∧ p.2 ⊆ V ∧ Mesh U V c s p.1 p.2 ∧ p.1.card + p.2.card = cost U V c s := by
  obtain ⟨a,b,left,ca⟩ := side_spec (group U c .mlOnly) (group V s .snOnly)
  obtain ⟨d,e,right,cb⟩ := side_spec (group U c .snOnly) (group V s .mlOnly)
  simp only [plan]
  refine ⟨union_subset (Subset.trans a (filter_subset _ _)) (Subset.trans d (filter_subset _ _)),
    union_subset (Subset.trans b (filter_subset _ _)) (Subset.trans e (filter_subset _ _)),
    (mesh_iff hc hs).mpr ⟨left.imp (fun h => Subset.trans h subset_union_left)
      (fun h => Subset.trans h subset_union_left),right.imp
      (fun h => Subset.trans h subset_union_right) (fun h => Subset.trans h subset_union_right)⟩,?_⟩
  rw [card_union_of_disjoint ((apart U c).mono a d),
    card_union_of_disjoint ((apart V s).symm.mono b e),cost,← ca,← cb]
  omega

theorem minimum_iff {k : ℕ} (hc : ∀ i ∈ U, kind (c i) ≠ .unavailable)
    (hs : ∀ j ∈ V, kind (s j) ≠ .unavailable) :
    (∃ X ⊆ U, ∃ Y ⊆ V, X.card + Y.card ≤ k ∧ Mesh U V c s X Y) ↔ cost U V c s ≤ k := by
  constructor
  · rintro ⟨_,_,_,_,bound,ok⟩
    exact (cost_le hc hs ok).trans bound
  · intro h
    obtain ⟨a,b,ok,eq⟩ := plan_spec hc hs
    exact ⟨_,a,_,b,eq.le.trans h,ok⟩

/-- With no placement information, leaving just one incompatible pair
untouched can prevent success, regardless of the other roles. -/
theorem arbitrary_iff {k : ℕ} (hc : ∀ i ∈ U, kind (c i) ≠ .unavailable)
    (hs : ∀ j ∈ V, kind (s j) ≠ .unavailable) (budget : k ≤ U.card + V.card) :
    (∀ X ⊆ U, ∀ Y ⊆ V, k ≤ X.card + Y.card → Mesh U V c s X Y) ↔
      (∀ i ∈ U, ∀ j ∈ V, canMatch (c i) (s j) = true) ∨ U.card + V.card ≤ k + 1 := by
  constructor
  · intro all
    by_cases high : U.card + V.card ≤ k + 1
    · exact .inr high
    left
    intro i hi j hj
    have size : k ≤ (U.erase i).card + (V.erase j).card := by
      rw [card_erase_of_mem hi,card_erase_of_mem hj]
      omega
    have pair := all _ (erase_subset i U) _ (erase_subset j V) size i hi j hj
    exact ((update_iff (hc i hi) (hs j hj)).mp pair).resolve_right (by simp)
  · intro h X XU Y YV spent i hi j hj
    rw [update_iff (hc i hi) (hs j hj)]
    rcases h with full | high
    · exact .inl (full i hi j hj)
    right
    by_cases x : i ∈ X
    · exact .inl x
    right
    by_contra y
    have a := card_lt_card (show X ⊂ U from ⟨XU,fun sub => x (sub hi)⟩)
    have b := card_lt_card (show Y ⊂ V from ⟨YV,fun sub => y (sub hj)⟩)
    omega

/-- Count only endpoints for which dual support really adds a method. -/
def singles (U : Finset C) (c : C → Offer) : Finset C :=
  U.filter fun i => kind (c i) ≠ .both ∧ kind (c i) ≠ .unavailable

omit [DecidableEq C] in
theorem singles_ready (i : C) (hi : i ∈ singles U c) : kind (c i) ≠ .unavailable :=
  (mem_filter.mp hi).2.2

theorem singles_mesh (hc : ∀ i ∈ U, kind (c i) ≠ .unavailable)
    (hs : ∀ j ∈ V, kind (s j) ≠ .unavailable) :
    Mesh (singles U c) (singles V s) c s X Y ↔ Mesh U V c s X Y := by
  constructor
  · intro h i hi j hj
    rw [update_iff (hc i hi) (hs j hj)]
    by_cases a : kind (c i) = .both
    · exact .inl ((kinds_iff _ _).mpr (by simp [a,hs j hj]))
    by_cases b : kind (s j) = .both
    · exact .inl ((kinds_iff _ _).mpr (by simp [b,hc i hi]))
    exact (update_iff (hc i hi) (hs j hj)).mp
      (h i (mem_filter.mpr ⟨hi,a,hc i hi⟩) j (mem_filter.mpr ⟨hj,b,hs j hj⟩))
  · intro h i hi j hj
    exact h i (mem_filter.mp hi).1 j (mem_filter.mp hj).1

omit [DecidableEq C] in
theorem singles_group {k : Kind} (available : k ≠ .unavailable) (single : k ≠ .both) :
    group (singles U c) c k = group U c k := by
  ext i
  simp only [group,singles,mem_filter]
  grind

omit [DecidableEq C] [DecidableEq S] in
theorem singles_cost : cost (singles U c) (singles V s) c s = cost U V c s := by
  unfold cost
  rw [singles_group (by decide) (by decide), singles_group (by decide) (by decide),
      singles_group (by decide) (by decide), singles_group (by decide) (by decide)]

/-- Excluding already dual endpoints leaves the optimum unchanged. -/
theorem minimum_added_iff {k : ℕ} (hc : ∀ i ∈ U, kind (c i) ≠ .unavailable)
    (hs : ∀ j ∈ V, kind (s j) ≠ .unavailable) :
    (∃ X ⊆ singles U c, ∃ Y ⊆ singles V s, X.card + Y.card ≤ k ∧ Mesh U V c s X Y) ↔
       cost U V c s ≤ k := by
  simp only [← singles_mesh hc hs]
  rw [minimum_iff singles_ready singles_ready,singles_cost]

/-- When only genuine additions count, guaranteeing coverage over any
placement requires upgrading all but one single-method role, unless the
original mesh already had complete support. -/
theorem arbitrary_added_iff {k : ℕ} (hc : ∀ i ∈ U, kind (c i) ≠ .unavailable)
    (hs : ∀ j ∈ V, kind (s j) ≠ .unavailable)
    (budget : k ≤ (singles U c).card + (singles V s).card) :
    (∀ X ⊆ singles U c, ∀ Y ⊆ singles V s, k ≤ X.card + Y.card → Mesh U V c s X Y) ↔
    (∀ i ∈ U, ∀ j ∈ V, canMatch (c i) (s j) = true) ∨
      (singles U c).card + (singles V s).card ≤ k + 1 := by
  have eq := singles_mesh (X := ∅) (Y := ∅) hc hs
  simp only [Mesh,update,Finset.notMem_empty,ite_false] at eq
  simp only [← singles_mesh hc hs]
  rw [arbitrary_iff singles_ready singles_ready budget,eq]

end NetworkPQC.SSH.Fleet
