import NetworkPQC.BGP.Algorithms.Schedule

/-!
# An arbitrary line of policy endpoints

The interactive example assigns the same independent workload to
each adjacent pair. There are n links and n+1 endpoints. This is
independent of the number of segments carried in one advertisement.
-/

namespace NetworkPQC.BGP.Algorithms.Line

open PQC Migration Finset

def sites (base n : ℕ) := (range (n+1)).image (base + ·)

def edge (e : Test ℕ) (x : ℕ) : Test ℕ := {e with left := x, right := x+1}

def tests (e : Test ℕ) (base n : ℕ) :=
  (List.range n).map fun i => edge e (base+i)

def feeds (w : Work) (base n : ℕ) :=
  (List.range n).map fun i => {w with source := base+i, receiver := base+i+1}

variable {base n i k : ℕ} {e : Test ℕ} {w : Work} {a : Sig}

theorem compiled : ((feeds w base n).map fun f => f.entry a) = tests (w.entry a) base n := by
  rw [feeds,List.map_map,tests]
  apply List.map_congr_left
  intro j _
  by_cases same : w.previous = some a <;> simp [Function.comp_apply,Work.entry,edge,same] <;> rfl

theorem card : (sites base n).card = n + 1 := by
  rw [sites,card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h),card_range]

theorem site (hi : i ≤ n) : base+i ∈ sites base n :=
  mem_image.mpr ⟨i,mem_range.mpr (Nat.lt_succ_of_le hi),rfl⟩

theorem link (hi : i < n) : edge e (base+i) ∈ tests e base n :=
  List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩

theorem scope : Scoped (tests e base n) (sites base n) := by
  intro t mem
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
  have lt := List.mem_range.mp hj
  exact ⟨site lt.le,site (i := j+1) lt⟩

theorem ends (pos : 0 < n) :
    endpoints (tests e base n) = true ↔ e.before = true ∧ e.after = true := by
  rw [endpoints_iff]
  constructor
  · intro h
    exact h (edge e (base+0)) (link pos)
  · intro h t mem
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
    exact h

theorem lockstep (off : e.leftOnly = false) (symm : e.rightOnly = e.leftOnly)
    {t : ℕ → ℕ} (ok : Atomic (tests e base n) (sites base n) t) (hi : i ≤ n) :
    t (base+i) = t base := by
  have ord := ((atomic_iff scope).mp ok).2
  induction i with
  | zero => rfl
  | succ j ih =>
    have hit : edge e (base+j) ∈ tests e base n := link hi
    have fwd : Depends (needs (tests e base n)) (base+j) (base+j+1) :=
      List.mem_flatMap.mpr ⟨_,hit,mem_needs.mpr (.inl ⟨off,rfl,rfl⟩)⟩
    have back : Depends (needs (tests e base n)) (base+j+1) (base+j) :=
      List.mem_flatMap.mpr ⟨_,hit,mem_needs.mpr (.inr ⟨symm.trans off,rfl,rfl⟩)⟩
    exact (le_antisymm (ord fwd) (ord back)).trans (ih (by omega))

theorem exact_batch (pos : 0 < n) (symm : e.rightOnly = e.leftOnly) :
    (∃ t, Atomic (tests e base n) (sites base n) t ∧ AtMost (sites base n) t k) ↔
      e.before = true ∧ e.after = true ∧ (if e.leftOnly then 1 else n+1) ≤ k := by
  constructor
  · rintro ⟨t,ok,bound⟩
    have both := (ends pos).mp (ok.endpoints_ok scope)
    refine ⟨both.1,both.2,?_⟩
    cases bridge : e.leftOnly with
    | true =>
      have start : base ∈ sites base n := site (i := 0) (Nat.zero_le _)
      have nonempty : (batch (sites base n) t (t base)).Nonempty :=
        ⟨base,mem_filter.mpr ⟨start,rfl⟩⟩
      exact (card_pos.mpr nonempty).trans_le (bound _)
    | false =>
      have all : sites base n ⊆ batch (sites base n) t (t base) := by
        intro x hx
        refine mem_filter.mpr ⟨hx,?_⟩
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
        exact lockstep bridge symm ok (Nat.le_of_lt_succ (mem_range.mp hj))
      exact card.ge.trans ((card_le_card all).trans (bound _))
  · rintro ⟨before,after,cap⟩
    have endpoint : endpoints (tests e base n) = true := (ends pos).mpr ⟨before,after⟩
    split at cap
    · rename_i on
      refine ⟨id, (atomic_iff scope).mpr ⟨endpoint,?_⟩,fun m => le_trans ?_ cap⟩
      · intro x y h
        obtain ⟨t,ht,step⟩ := List.mem_flatMap.mp h
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
        simp [Test.needs,edge,on,symm] at step
      · exact card_le_one_iff.mpr fun hx hy =>
          (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    · refine ⟨fun _ => 0,(atomic_iff scope).mpr ⟨endpoint,fun _ _ _ => le_rfl⟩,fun m => ?_⟩
      exact (card_le_card (filter_subset _ _)).trans (card.le.trans cap)

theorem partial_iff (pos : 0 < n) (symm : e.rightOnly = e.leftOnly) :
    (∃ t, Interleaved (tests e base n) (sites base n) t ∧ AtMost (sites base n) t k) ↔
      e.before = true ∧ e.after = true ∧ e.leftOnly = true ∧ 1 ≤ k := by
  rw [interleaved_minimum scope,← atomic_minimum scope,exact_batch pos symm]
  cases e.leftOnly <;> simp
  omega

theorem work_iff (pos : 0 < n) :
    (∃ t, Atomic ((feeds w base n).map (·.entry a)) (sites base n) t ∧
      AtMost (sites base n) t k) ↔
    w.single (initial w.previous) ≤ limit w.extended ∧ w.single a.bytes ≤ limit w.extended ∧
      (if (w.previous = some a ∨ w.dual = true) ∧ w.overlap a ≤ limit w.extended
       then 1 else n+1) ≤ k := by
  rw [compiled,exact_batch pos (Work.symmetric w a),Work.before_iff,Work.after_iff]
  simp only [Work.bridge_iff]

end NetworkPQC.BGP.Algorithms.Line
