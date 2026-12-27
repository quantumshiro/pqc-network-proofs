import Bridge
import Mathlib.Data.Finset.Max

/-!
# Which senders need to supply paired blocks?

All single blocks work. Before the switch the receiver accepts either
complete check. The sites in B can supply a working pair on every outgoing
feed. Sites outside B send only their current block. The graph is finite
and has no self feeds. No deadline or release window is imposed.

An obstruction is a nonempty set with at least one outgoing feed per
member to a site of the same set. These sets can be recognized without
choosing a representation of a cycle.
-/

namespace Paper.Provision
open Finset NetworkPQC NetworkPQC.Migration
open Paper.Policy

set_option autoImplicit false

abbrev Graph := List (ℕ × ℕ)

def Proper (U : Finset ℕ) (G : Graph) :=
  ∀ ⦃x y⦄, (x,y) ∈ G → x ∈ U ∧ y ∈ U ∧ x ≠ y

def test (B : Finset ℕ) (edge : ℕ × ℕ) : Test ℕ :=
  ⟨edge.1, edge.2, true, true, decide (edge.1 ∈ B), true⟩

theorem from_policy (q : Test ℕ) (B : Finset ℕ)
    (old : q.before = true) (new : q.after = true)
    (pair : q.rightOnly = decide (q.left ∈ B)) :
    bridgeFirst q = test B (q.left, q.right) := by
  simp [bridgeFirst, test, old, new, pair]

def Obstruction (G : Graph) (X : Finset ℕ) :=
  X.Nonempty ∧ ∀ x ∈ X, ∃ y ∈ X, (x,y) ∈ G

def Hits (U : Finset ℕ) (G : Graph) (B : Finset ℕ) :=
  ∀ X ⊆ U, Obstruction G X → ∃ x ∈ X, x ∈ B

def CanSwitch (U : Finset ℕ) (G : Graph) (B : Finset ℕ) (D k : ℕ) :=
  ∃ t, Interleaved (G.map (test B)) U t ∧
    InFlight (G.map (test B)) t (fun _ => D) ∧ AtMost U t k

variable {U B X : Finset ℕ} {G : Graph} {D k m z : ℕ}

theorem scope (h : Proper U G) : Scoped (G.map (test B)) U := by
  intro q hq
  obtain ⟨⟨x, y⟩, hxy, rfl⟩ := List.mem_map.mp hq
  exact ⟨(h hxy).1, (h hxy).2.1⟩

theorem edge_iff {x y : ℕ} :
    Depends (needs (G.map (test B))) y x ↔ (x,y) ∈ G ∧ x ∉ B := by
  constructor
  · intro h
    obtain ⟨q, hq, dep⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨a,b⟩, hab, rfl⟩ := List.mem_map.mp hq
    simp [mem_needs, test] at dep
    exact ⟨by simpa [dep.2.1, dep.2.2], by rw [dep.2.2]; exact dep.1⟩
  · rintro ⟨h, hx⟩
    exact List.mem_flatMap.mpr ⟨_, List.mem_map_of_mem (f := test B) h,
      mem_needs.mpr (.inr ⟨by simp [test, hx], rfl, rfl⟩)⟩

theorem necessary (h : Proper U G) (ok : CanSwitch U G B D k) : Hits U G B := by
  obtain ⟨t, vis, -⟩ := ok
  intro X sub trap
  obtain ⟨x, hx, last⟩ := X.exists_max_image t trap.1
  obtain ⟨y, hy, e⟩ := trap.2 x hx
  by_cases yes : x ∈ B
  · exact ⟨x, hx, yes⟩
  · have earlier := ((interleaved_iff (scope h)).mp vis).2
      (edge_iff.mpr ⟨e, yes⟩) (h e).2.2.symm
    exact (not_lt_of_ge (last _ hy) earlier).elim

/-- Repeatedly put a sink of the remaining constraints last. -/
theorem ordering (hit : Hits U G B) (sub : X ⊆ U) :
    ∃ r : ℕ → ℕ, (∀ x ∈ X, r x < X.card) ∧ (X : Set ℕ).InjOn r ∧
      ∀ x ∈ X, ∀ y ∈ X, (x,y) ∈ G → x ∉ B → r x < r y := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    rcases X.eq_empty_or_nonempty with empty | nonempty
    · subst X
      exact ⟨id, by simp, fun _ _ _ _ eq => eq, by simp⟩
    have sink : ∃ a ∈ X, ∀ y ∈ X, (a,y) ∈ G → a ∈ B := by
      by_contra! no
      have trap : Obstruction G X := ⟨nonempty, by
        intro x hx
        obtain ⟨y, hy, e, -⟩ := no x hx
        exact ⟨y, hy, e⟩⟩
      obtain ⟨a, ha, yes⟩ := hit X sub trap
      obtain ⟨_, -, -, notin⟩ := no a ha
      exact notin yes
    obtain ⟨a, ha, sink⟩ := sink
    obtain ⟨r, small, inj, ord⟩ :=
      ih (X.erase a) (erase_ssubset ha) (Subset.trans (erase_subset _ _) sub)
    have lt := card_lt_card (erase_ssubset ha)
    refine ⟨fun i => if i = a then (X.erase a).card else r i, ?_, ?_, ?_⟩
    · intro x hx
      dsimp only
      split
      · exact lt
      · rename_i ne
        exact (small x (mem_erase.mpr ⟨ne, hx⟩)).trans lt
    · intro x hx y hy eq
      by_cases xa : x = a <;> by_cases ya : y = a
      · exact xa.trans ya.symm
      · exact ((small _ (mem_erase.mpr ⟨ya, hy⟩)).ne (by simpa [xa, ya] using eq.symm)).elim
      · exact ((small _ (mem_erase.mpr ⟨xa, hx⟩)).ne (by simpa [xa, ya] using eq)).elim
      · exact inj (mem_erase.mpr ⟨xa, hx⟩) (mem_erase.mpr ⟨ya, hy⟩) (by simpa [xa, ya] using eq)
    · intro x hx y hy e miss
      have ne : x ≠ a := by
        rintro rfl
        exact miss (sink _ hy e)
      have mem : x ∈ X.erase a := mem_erase.mpr ⟨ne, hx⟩
      dsimp only
      rw [ite_eq_right ne]
      split
      · exact small _ mem
      · rename_i ya
        exact ord _ mem _ (mem_erase.mpr ⟨ya, hy⟩) e miss

theorem placement_iff (h : Proper U G) (cap : 1 ≤ k) :
    CanSwitch U G B D k ↔ Hits U G B := by
  refine ⟨necessary h, ?_⟩
  intro hit
  obtain ⟨r, _, inj, ord⟩ := ordering hit Subset.rfl
  let t := fun x => r x * (D+1)
  have gap (x y) (e : (x,y) ∈ G) (hx : x ∉ B) : t x + (D+1) ≤ t y := by
    obtain ⟨mx, my, -⟩ := h e
    have earlier : r x + 1 ≤ r y := ord _ mx _ my e hx
    simpa only [Nat.succ_mul] using Nat.mul_le_mul_right (D+1) earlier
  have ends : endpoints (G.map (test B)) = true := by
    apply endpoints_iff.mpr
    intro q hq
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq
    exact ⟨rfl, rfl⟩
  have order : Separated (needs (G.map (test B))) t := by
    intro y x edge _
    obtain ⟨e, hx⟩ := edge_iff.mp edge
    have := gap x y e hx
    omega
  refine ⟨t, (interleaved_iff (scope h)).mpr ⟨ends, order⟩,
    inFlight_iff.mpr ⟨ends, order.ordered, ?_⟩, ?_⟩
  · intro q hq fail
    obtain ⟨⟨x,y⟩, e, rfl⟩ := List.mem_map.mp hq
    have hx : x ∉ B := by simpa [test] using fail
    exact (Nat.add_le_add_left (Nat.le_succ D) _).trans (gap x y e hx)
  · intro j
    refine le_trans (card_le_one_iff.mpr ?_) cap
    intro x y hx hy
    obtain ⟨mx, tx⟩ := mem_filter.mp hx
    obtain ⟨my, ty⟩ := mem_filter.mp hy
    exact inj mx my (Nat.eq_of_mul_eq_mul_right (Nat.succ_pos D) (tx.trans ty.symm))

/-- After any permitted loss of paired sending capability one may choose
a new order. No site or single-block capability is removed. -/
def Flexible (U : Finset ℕ) (G : Graph) (B : Finset ℕ) (D k z : ℕ) :=
  ∀ L ⊆ B, L.card ≤ z → CanSwitch U G (B \ L) D k

theorem outage_iff (h : Proper U G) (cap : 1 ≤ k) :
    Flexible U G B D k z ↔
      ∀ X ⊆ U, Obstruction G X → z < (X ∩ B).card := by
  constructor
  · intro safe X sub trap
    by_contra! hurt
    obtain ⟨x, hx, mem⟩ :=
      (placement_iff h cap).mp (safe _ inter_subset_right hurt) _ sub trap
    obtain ⟨hb, miss⟩ := mem_sdiff.mp mem
    exact miss (mem_inter.mpr ⟨hx, hb⟩)
  · intro survive L sub loss
    apply (placement_iff h cap).mpr
    intro X hx trap
    by_contra! fail
    have all : X ∩ B ⊆ L := by
      intro v hv
      obtain ⟨mx, mb⟩ := mem_inter.mp hv
      by_contra missing
      exact fail v mx (mem_sdiff.mpr ⟨mb, missing⟩)
    exact (survive X hx trap).not_ge ((card_le_card all).trans loss)

/-- If only a lower bound on the number of paired senders is known,
the smallest obstruction controls the worst placement. -/
theorem arbitrary_iff (h : Proper U G) (cap : 1 ≤ k) (room : m ≤ U.card) :
    (∀ B ⊆ U, m ≤ B.card → Flexible U G B D k z) ↔
      ∀ X ⊆ U, Obstruction G X → U.card - (m-z) < X.card := by
  constructor
  · intro all X hx trap
    have residual := card_sdiff_of_subset hx
    obtain ⟨A, asub, size⟩ := exists_subset_card_eq (min_le_right m (U \ X).card)
    obtain ⟨B, ab, bu, card⟩ := exists_subsuperset_card_eq (Subset.trans asub sdiff_subset)
      (size.le.trans (min_le_left _ _)) room
    have small : X ∩ B ⊆ B \ A := by
      intro v hv
      obtain ⟨mx, mb⟩ := mem_inter.mp hv
      exact mem_sdiff.mpr ⟨mb, fun a => (mem_sdiff.mp (asub a)).2 mx⟩
    have large := (outage_iff h cap).mp (all B bu card.ge) X hx trap
    have bound := (card_le_card small).trans (card_sdiff_of_subset ab).le
    omega
  · intro enough B sub count
    apply (outage_iff h cap).mpr
    intro X hx trap
    have large := enough X hx trap
    have maxSize := card_le_card (union_subset hx sub)
    have sum := card_union_add_card_inter X B
    have size := card_le_card hx
    omega

/-- Commit to the switch indices before learning which sites lose
pairing. This only fixes the times, not the emitted blocks. -/
def Fixed (U : Finset ℕ) (G : Graph) (B : Finset ℕ) (D k z : ℕ) :=
  ∃ t, ∀ L ⊆ B, L.card ≤ z →
    Interleaved (G.map (test (B \ L))) U t ∧
    InFlight (G.map (test (B \ L))) t (fun _ => D) ∧ AtMost U t k

theorem fixed_iff (h : Proper U G) (cap : 1 ≤ k) (loss : 1 ≤ z) :
    Fixed U G B D k z ↔ Hits U G ∅ := by
  constructor
  · rintro ⟨t, all⟩ X sub trap
    obtain ⟨x, hx, last⟩ := X.exists_max_image t trap.1
    obtain ⟨y, hy, e⟩ := trap.2 x hx
    let L := B ∩ {x}
    have small : L.card ≤ z := (card_le_card inter_subset_right).trans (by simpa using loss)
    have miss : x ∉ B \ L := by simp [L]
    have vis := (all L inter_subset_left small).1
    have earlier := ((interleaved_iff (scope h)).mp vis).2
      (edge_iff.mpr ⟨e, miss⟩) (h e).2.2.symm
    exact (not_lt_of_ge (last _ hy) earlier).elim
  · intro hit
    obtain ⟨t, vis, sent, width⟩ := (placement_iff (D := D) h cap).mpr hit
    refine ⟨t, ?_⟩
    intro L _ _
    have better (x y) (a b : Bool) :
        (test ∅ (x,y)).eval a b = true → (test (B \ L) (x,y)).eval a b = true := by
      cases a <;> cases b <;> simp [test, Test.eval]
    refine ⟨?_, ?_, width⟩
    · intro j S sub
      apply List.all_eq_true.mpr
      intro q hq
      obtain ⟨⟨x,y⟩, e, rfl⟩ := List.mem_map.mp hq
      exact better x y (decide (x ∈ prior U t j ∪ S)) (decide (y ∈ prior U t j ∪ S))
        (List.all_eq_true.mp (vis j S sub) _ (List.mem_map_of_mem e))
    · intro q hq j d hd
      obtain ⟨⟨x,y⟩, e, rfl⟩ := List.mem_map.mp hq
      exact better x y (decide (t x < j)) (decide (t y < j + d))
        (sent _ (List.mem_map_of_mem e) j d hd)

/-- Enumerate the obstruction sets for small graphs. -/
def obstructions (U : Finset ℕ) (G : Graph) :=
  U.powerset.filter fun X => X.Nonempty ∧ ∀ x ∈ X, ∃ y ∈ X, (x,y) ∈ G

theorem mem_obstructions :
    X ∈ obstructions U G ↔ X ⊆ U ∧ Obstruction G X := by
  simp only [obstructions, mem_filter, mem_powerset, Obstruction]

def check (F : Finset (Finset ℕ)) (B : Finset ℕ) (z : ℕ) :=
  decide (∀ X ∈ F, z < (X ∩ B).card)

theorem check_iff (h : Proper U G) (cap : 1 ≤ k) :
    check (obstructions U G) B z = true ↔ Flexible U G B D k z := by
  rw [check, decide_eq_true_eq, outage_iff h cap]
  exact ⟨fun all X sub trap => all X (mem_obstructions.mpr ⟨sub, trap⟩),
    fun all X hx => (mem_obstructions.mp hx).elim (all X)⟩

#print axioms from_policy
#print axioms placement_iff
#print axioms outage_iff
#print axioms arbitrary_iff
#print axioms fixed_iff
#print axioms check_iff
end Paper.Provision
