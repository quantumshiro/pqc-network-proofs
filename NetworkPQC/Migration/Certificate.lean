module

public import NetworkPQC.Migration.Milestone
public import Std.Data.HashSet.Lemmas

@[expose] public section

/-!
# Checking a proposed optimal schedule without trusting the graph solver

A proposal supplies a wave and a within-wave index for every ID, and
inverse lookups. These certify the upper bound by injection. The lower
bound uses two walks of actual edges, one in each direction, from a
common pivot. A third walk certifies the exact early cohort.
-/

namespace NetworkPQC.Migration.Certificate

open Finset

abbrev Edges := List (ℕ × ℕ)

def advance (graph : Std.HashSet (ℕ × ℕ)) (seen : Std.HashSet ℕ)
    (p : ℕ × ℕ) : Std.HashSet ℕ :=
  if p.1 ∈ seen ∧ p ∈ graph then seen.insert p.2 else seen

/-- Bogus or out-of-order edges add no evidence. -/
def scan (E : Edges) (seed : List ℕ) (walk : Edges) :=
  walk.foldl (advance (Std.HashSet.ofList E)) (Std.HashSet.ofList seed)

variable {E : Edges} {xs rs : List ℕ} {x y n k : ℕ} {tests : List (Test ℕ)}

theorem scan_preserves {P : ℕ → Prop}
    (step : ∀ ⦃a b⦄, Depends E a b → P a → P b)
    (base : ∀ a ∈ rs, P a) (walk : Edges) : ∀ a ∈ scan E rs walk, P a := by
  suffices aux : ∀ s : Std.HashSet ℕ, (∀ a ∈ s, P a) →
      ∀ a ∈ walk.foldl (advance (Std.HashSet.ofList E)) s, P a by
    exact aux _ (fun a ha => base a (by simpa using ha))
  induction walk with
  | nil => exact fun _ h => h
  | cons e rest ih =>
    intro s hs
    apply ih
    unfold advance
    split
    next h =>
      intro v hv
      obtain ⟨src,valid⟩ := h
      have edge : Depends E e.1 e.2 := by simpa [Depends] using valid
      rcases Std.HashSet.mem_insert.mp hv with hit | old
      · rw [← eq_of_beq hit]
        exact step edge (hs _ src)
      · exact hs _ old
    next => exact hs

theorem scan_reach {walk : Edges} (v : y ∈ scan E [x] walk) : Reach E x y :=
  scan_preserves (P := Reach E x) (fun _ _ e p => p.tail e)
    (fun a ha => by obtain rfl := List.mem_singleton.mp ha; exact .refl) walk y v

def inScope (xs : List ℕ) (tests : List (Test ℕ)) : Bool :=
  let U := Std.HashSet.ofList xs
  tests.all fun e => decide (e.left ∈ U ∧ e.right ∈ U)

theorem inScope_iff : inScope xs tests = true ↔ Scoped tests xs.toFinset := by
  simp [inScope,Scoped]

structure Table where
  time : ℕ → ℕ
  index : ℕ → ℕ
  owner : ℕ → ℕ → ℕ

def ordered (E : Edges) (t : ℕ → ℕ) := E.all fun (x,y) => decide (t y ≤ t x)

def strict (E : Edges) (t : ℕ → ℕ) :=
  E.all fun (x,y) => decide (x ≠ y → t y < t x)

theorem ordered_iff {t : ℕ → ℕ} : ordered E t = true ↔ Ordered E t := by
  simp only [ordered,List.all_eq_true,decide_eq_true_eq,Ordered,Depends]
  exact ⟨fun h x y => h (x,y),fun h ⟨_,_⟩ edge => h edge⟩

theorem strict_iff {t : ℕ → ℕ} : strict E t = true ↔ Separated E t := by
  simp only [strict,List.all_eq_true,decide_eq_true_eq,Separated,Depends]
  exact ⟨fun h x y => h (x,y),fun h ⟨_,_⟩ edge => h edge⟩

def upper (xs : List ℕ) (tab : Table) (k : ℕ) : Bool :=
  xs.all fun a => decide (tab.index a < k ∧ tab.owner (tab.time a) (tab.index a) = a)

theorem upper_sound {tab : Table} (h : upper xs tab k = true) :
    AtMost xs.toFinset tab.time k := by
  intro n
  have each (v : ℕ) (mem : v ∈ batch xs.toFinset tab.time n) :
      tab.index v < k ∧ tab.owner n (tab.index v) = v := by
    obtain ⟨hv,rfl⟩ := mem_filter.mp mem
    exact of_decide_eq_true (List.all_eq_true.mp h v (List.mem_toFinset.mp hv))
  have sub : Set.MapsTo tab.index (batch xs.toFinset tab.time n : Finset ℕ) (range k) :=
    fun v hv => mem_range.mpr (each v hv).1
  have inj : Set.InjOn tab.index (batch xs.toFinset tab.time n : Finset ℕ) := by
    intro a ha b hb eq
    exact (each a ha).2.symm.trans ((congrArg (tab.owner n) eq).trans (each b hb).2)
  exact (card_le_card_of_injOn tab.index sub inj).trans (card_range k).le

structure Witness where
  wave : ℕ
  pivot : ℕ
  outward : Edges
  inward : Edges

def lowerBound (xs : List ℕ) (E : Edges) (tab : Table) (k : ℕ) (w : Witness) : Bool :=
  let U := Std.HashSet.ofList xs
  let out := scan E [w.pivot] w.outward
  let back := scan (backward E) [w.pivot] w.inward
  k == 0 || (decide (w.pivot ∈ U) && (List.range k).all fun i =>
    let v := tab.owner w.wave i
    decide (v ∈ U ∧ tab.time v = w.wave ∧ tab.index v = i ∧ v ∈ out ∧ v ∈ back))

theorem lower_sound {tab : Table} {w : Witness} (scope : Internal E xs.toFinset)
    (h : lowerBound xs E tab k w = true) : k ≤ minimum xs.toFinset E := by
  simp only [lowerBound,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true,
    decide_eq_true_eq,List.all_eq_true,List.mem_range] at h
  rcases h with rfl | ⟨pivot,all⟩
  · exact Nat.zero_le _
  have member : w.pivot ∈ xs.toFinset := by simpa using pivot
  let f := tab.owner w.wave
  have each (i : ℕ) (hi : i ∈ range k) : f i ∈ together xs.toFinset E w.pivot ∧
      tab.index (f i) = i := by
    obtain ⟨valid,_,pos,out,back⟩ := all i (mem_range.mp hi)
    exact ⟨(mem_together scope member).mpr ⟨by simpa [f] using valid, scan_reach out,
      backward_reach.mp (scan_reach back)⟩,pos⟩
  have sub : Set.MapsTo f (range k) (together xs.toFinset E w.pivot) :=
    fun i hi => (each i hi).1
  have inj : Set.InjOn f (range k) := by
    intro i hi j hj eq
    exact (each i hi).2.symm.trans ((congrArg tab.index eq).trans (each j hj).2)
  exact (card_range k).ge.trans ((card_le_card_of_injOn f sub inj).trans
    (minimum_le.mp le_rfl _ member))

/-- The wave boundary is interpreted as the number of waves to take. -/
def early (xs rs : List ℕ) (E : Edges) (time : ℕ → ℕ) (n : ℕ) (tree : Edges) : Bool :=
  let U := Std.HashSet.ofList xs
  let seen := scan E rs tree
  (rs.all fun a => decide (a ∈ U ∧ time a < n)) &&
    (xs.all fun a => decide (time a < n → a ∈ seen))

theorem early_exact {time : ℕ → ℕ} {tree : Edges} (scope : Internal E xs.toFinset)
    (ord : Ordered E time) (h : early xs rs E time n tree = true) :
    prior xs.toFinset time n = required xs.toFinset E rs.toFinset := by
  simp only [early,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  have targets : rs.toFinset ⊆ prior xs.toFinset time n := by
    intro v hv
    exact mem_filter.mpr (by simpa using h.1 v (List.mem_toFinset.mp hv))
  obtain ⟨seed,_,close,least⟩ :=
    required_spec scope (Subset.trans targets (filter_subset _ _))
  apply Subset.antisymm
  · intro a ha
    obtain ⟨mem,lt⟩ := mem_filter.mp ha
    exact scan_preserves (P := fun v => v ∈ required xs.toFinset E rs.toFinset)
      close (fun _ hv => seed (List.mem_toFinset.mpr hv)) tree a
      (h.2 _ (List.mem_toFinset.mp mem) lt)
  · apply least _ targets
    intro a b e mem
    exact mem_filter.mpr ⟨(scope e).2,lt_of_le_of_lt (ord e) (mem_filter.mp mem).2⟩

structure Proposal where
  table : Table
  width : ℕ
  witness : Witness
  boundary : ℕ
  tree : Edges

def verify (xs rs : List ℕ) (tests : List (Test ℕ)) (p : Proposal) : Bool :=
  let E := needs tests
  inScope xs tests && endpoints tests && ordered E p.table.time &&
    upper xs p.table p.width && lowerBound xs E p.table p.width p.witness &&
    early xs rs E p.table.time p.boundary p.tree

theorem verified {p : Proposal} (h : verify xs rs tests p = true) :
    let U := xs.toFinset
    let time := p.table.time
    Atomic tests U time ∧ AtMost U time p.width ∧
    p.width = minimum U (needs tests) ∧
    prior U time p.boundary = required U (needs tests) rs.toFinset ∧
    (strict (needs tests) time = true ↔ Interleaved tests U time) := by
  simp only [verify,Bool.and_eq_true,inScope_iff,ordered_iff] at h
  obtain ⟨⟨⟨⟨⟨scope,ok⟩,ord⟩,top⟩,bottom⟩,e⟩ := h
  have bound := upper_sound top
  exact ⟨(atomic_iff scope).mpr ⟨ok,ord⟩,bound,
    le_antisymm (lower_sound scope.internal bottom) (lower scope.internal ord bound),
    early_exact scope.internal ord e,by rw [interleaved_iff scope, strict_iff, and_iff_right ok]⟩

end NetworkPQC.Migration.Certificate
