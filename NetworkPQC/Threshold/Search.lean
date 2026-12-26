module

public import NetworkPQC.Threshold.Topology

@[expose] public section

/-!
# Deciding the placement threshold without enumerating the population

Search branches on a member of a remaining route. One branch removes
every route containing that member. With maximum route length h and a
failure budget k, the tree has at most h^i nodes at level i ≤ k.
A finite family of eligible signer lists is the only required input.
-/

namespace NetworkPQC.Threshold.Topology

open Finset

variable {V : Type*} [DecidableEq V] {U H : Finset V} {ps : List (List V)} {k : ℕ}

def family (ps : List (List V)) : Finset (Finset V) :=
  (ps.map List.toFinset).toFinset

theorem cuts_family_iff :
    Cuts (family ps) H ↔ ∀ p ∈ ps, ∃ v ∈ p, v ∈ H := by
  simp [Cuts, family]

/-- A bounded decision procedure. The empty family is already cut.
A route with no remaining dependencies cannot be cut. -/
def canCut : ℕ → List (List V) → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | t + 1, p :: rest =>
    p.any (fun v => canCut t (rest.filter fun q => decide (v ∉ q)))

theorem canCut_iff :
    canCut k ps = true ↔ ∃ H : Finset V, H.card ≤ k ∧ Cuts (family ps) H := by
  simp only [cuts_family_iff]
  induction k generalizing ps with
  | zero =>
    cases ps <;> simp [canCut]
  | succ t ih =>
    cases ps with
    | nil => exact ⟨fun _ => ⟨∅, by simp⟩, fun _ => rfl⟩
    | cons p rest =>
      rw [canCut, List.any_eq_true]
      constructor
      · rintro ⟨v, hv, h⟩
        obtain ⟨H, small, hits⟩ := ih.mp h
        refine ⟨insert v H, (card_insert_le _ _).trans (Nat.succ_le_succ small), ?_⟩
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hr
        · exact ⟨v, hv, mem_insert_self ..⟩
        by_cases present : v ∈ q
        · exact ⟨v, present, mem_insert_self ..⟩
        obtain ⟨x, hx, hm⟩ := hits q (List.mem_filter.mpr ⟨hr, decide_eq_true present⟩)
        exact ⟨x, hx, mem_insert_of_mem hm⟩
      · rintro ⟨H, small, hits⟩
        obtain ⟨v, hv, hm⟩ := hits p List.mem_cons_self
        refine ⟨v, hv, ih.mpr ⟨H.erase v, by rw [card_erase_of_mem hm]; omega, ?_⟩⟩
        intro q hq
        obtain ⟨hr, missing⟩ := List.mem_filter.mp hq
        obtain ⟨x, hx, mem⟩ := hits q (List.mem_cons_of_mem _ hr)
        exact ⟨x, hx, mem_erase.mpr ⟨fun he => of_decide_eq_true missing (he ▸ hx), mem⟩⟩

/-- The failure budget may be tested directly without computing a global minimum. -/
theorem resilient_iff (sub : ∀ p ∈ family ps, p ⊆ U) :
    Robust U k (Available (family ps)) ↔ canCut k ps = false := by
  rw [Bool.eq_false_iff, Ne, canCut_iff]
  constructor
  · rintro survive ⟨H, size, cut⟩
    have hc : Cuts (family ps) (H ∩ U) := by
      intro p hp
      obtain ⟨v, hv, hh⟩ := cut p hp
      exact ⟨v, hv, mem_inter.mpr ⟨hh, sub p hp hv⟩⟩
    exact (missing_iff sub).mpr hc
      (survive _ inter_subset_right ((card_le_card inter_subset_left).trans size))
  · intro no H _ size
    by_contra lost
    exact no ⟨H, size, (missing_iff sub).mp lost⟩

def search (n : ℕ) (ps : List (List V)) : ℕ :=
  ((List.range (n + 1)).find? fun t => canCut t ps).getD (n + 1)

theorem bounded_search_eq (sub : ∀ p ∈ family ps, p ⊆ U)
    {bound : ℕ} (hb : bound ≤ U.card) (le : cutNumber U (family ps) ≤ bound + 1) :
    search bound ps = cutNumber U (family ps) := by
  have test (j : ℕ) (hj : j ≤ U.card) :
      canCut j ps = false ↔ j < cutNumber U (family ps) :=
    (resilient_iff sub).symm.trans (loss_iff sub hj)
  unfold search
  cases he : (List.range (bound + 1)).find? (fun t => canCut t ps) with
  | none =>
    have clear := List.find?_range_eq_none.mp he bound (Nat.lt_succ_self _)
    have := (test _ hb).mp (by simpa using clear)
    exact Nat.le_antisymm this le
  | some i =>
    obtain ⟨found, mem, before⟩ := List.find?_range_eq_some.mp he
    have hi := (Nat.le_of_lt_succ (List.mem_range.mp mem)).trans hb
    have upper : cutNumber U (family ps) ≤ i := by
      by_contra! bad
      exact Bool.false_ne_true (((test i hi).mpr bad).symm.trans found)
    refine Nat.le_antisymm ?_ upper
    change i ≤ _
    by_contra! bad
    have := (test _ (upper.trans hi)).mp (by simpa using before _ bad)
    omega

/-- The same sentinel as 'cutNumber' is returned if a permanent route exists. -/
theorem search_eq (sub : ∀ p ∈ family ps, p ⊆ U) :
    search U.card ps = cutNumber U (family ps) :=
  bounded_search_eq sub le_rfl (min'_le _ _ (mem_insert_self ..))

theorem finite_cut (nonempty : [] ∉ ps) : canCut ps.length ps = true := by
  rw [canCut_iff]
  simp only [cuts_family_iff]
  induction ps with
  | nil => exact ⟨∅, by simp⟩
  | cons p ps ih =>
    simp only [List.mem_cons, not_or] at nonempty
    obtain ⟨hp, rest⟩ := nonempty
    obtain ⟨H, size, hit⟩ := ih rest
    cases p with
    | nil => exact (hp rfl).elim
    | cons v vs =>
      refine ⟨insert v H, (card_insert_le _ _).trans (Nat.succ_le_succ size), ?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | h
      · exact ⟨v, List.mem_cons_self, mem_insert_self ..⟩
      obtain ⟨x, hx, mem⟩ := hit q h
      exact ⟨x, hx, mem_insert_of_mem mem⟩

/-- Allocation uses the number of candidate routes, even if the population
has millions of unrelated identities. -/
def iterative (n : ℕ) (ps : List (List V)) : ℕ :=
  if [] ∈ ps then n + 1 else search (min n ps.length) ps

theorem iterative_eq (sub : ∀ p ∈ family ps, p ⊆ U) :
    iterative U.card ps = cutNumber U (family ps) := by
  have le : cutNumber U (family ps) ≤ U.card + 1 := min'_le _ _ (mem_insert_self ..)
  unfold iterative
  split
  · rename_i mem
    have lower : U.card < cutNumber U (family ps) := by
      apply (below_cut_iff le_rfl).mpr
      intro H _ cut
      have := cuts_family_iff.mp cut [] mem
      simp at this
    exact Nat.le_antisymm lower le
  · rename_i none
    refine bounded_search_eq sub (min_le_left ..) ?_
    by_cases small : ps.length ≤ U.card
    · have present := finite_cut none
      have clear := (resilient_iff sub (k := ps.length)).symm.trans (loss_iff sub small)
      have : ¬ps.length < cutNumber U (family ps) := by
        intro bad
        exact Bool.false_ne_true ((clear.mpr bad).symm.trans present)
      omega
    · omega

/-- When no identity occurs twice, each route costs a separate omission. -/
theorem disjoint_lower (disj : ps.flatten.Nodup) (cut : Cuts (family ps) H) :
    ps.length ≤ H.card := by
  rw [cuts_family_iff] at cut
  induction ps generalizing H with
  | nil => simp
  | cons p rest ih =>
    obtain ⟨head, tail⟩ := List.forall_mem_cons.mp cut
    obtain ⟨v, hv, hm⟩ := head
    rw [List.flatten_cons, List.nodup_append] at disj
    have lower : rest.length ≤ (H.erase v).card := by
      apply ih disj.2.1
      intro q hq
      obtain ⟨x, hx, mem⟩ := tail q hq
      have ne := disj.2.2 v hv x (List.mem_flatten.mpr ⟨q, hq, hx⟩)
      exact ⟨x, hx, mem_erase.mpr ⟨Ne.symm ne, mem⟩⟩
    rw [card_erase_of_mem hm] at lower
    have := Finset.card_pos.mpr (show H.Nonempty from ⟨v, hm⟩)
    rw [List.length_cons]
    omega

theorem disjoint_exact (sub : ∀ p ∈ family ps, p ⊆ U)
    (nonempty : [] ∉ ps) (disj : ps.flatten.Nodup) :
    ps.length = cutNumber U (family ps) := by
  have cover : Cuts (family ps) U := by
    intro p hp
    have orig := hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    cases q with
    | nil => exact (nonempty hq).elim
    | cons v vs =>
      have mem : v ∈ (v :: vs).toFinset := by simp
      exact ⟨v, mem, sub _ orig mem⟩
  have size := disjoint_lower disj cover
  apply Nat.le_antisymm
  · have mem : cutNumber U (family ps) ∈ cutSizes U (family ps) := min'_mem _ _
    rcases mem_insert.mp mem with sentinel | valid
    · omega
    obtain ⟨H, hs, eq⟩ := mem_image.mp valid
    exact (disjoint_lower disj (mem_filter.mp hs).2).trans_eq eq
  · by_contra! bad
    have survived := (loss_iff sub size).mpr bad
    have impossible := (resilient_iff sub).mp survived
    exact Bool.false_ne_true (impossible.symm.trans (finite_cut nonempty))

/-- Avoid the exponential search in the common case of pairwise
disjoint routes. Repetition within a route merely disables the shortcut. -/
def fastSearch (n : ℕ) (ps : List (List V)) : ℕ :=
  if [] ∉ ps ∧ ps.flatten.Nodup then ps.length else iterative n ps

theorem fastSearch_eq (sub : ∀ p ∈ family ps, p ⊆ U) :
    fastSearch U.card ps = cutNumber U (family ps) := by
  unfold fastSearch
  split
  next h => exact disjoint_exact sub h.1 h.2
  next => exact iterative_eq sub

/-- Direct check for a given outage size. Branch only when necessary. -/
def tolerates (k : ℕ) (ps : List (List V)) : Bool :=
  if [] ∉ ps ∧ ps.flatten.Nodup then decide (k < ps.length) else !canCut k ps

theorem tolerates_iff (sub : ∀ p ∈ family ps, p ⊆ U) (hk : k ≤ U.card) :
    tolerates k ps = true ↔ Robust U k (Available (family ps)) := by
  unfold tolerates
  split
  next h => rw [decide_eq_true_eq, disjoint_exact sub h.1 h.2, loss_iff sub hk]
  next => rw [Bool.not_eq_true', resilient_iff sub]

end NetworkPQC.Threshold.Topology
