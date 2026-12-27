import Policy
import Windows
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A change in which transition policy preserves delivery

For one change per site and an unchanged readiness assumption, compare
(a) pairing when available with an old receiver requiring classical,
(b) single messages with a receiver accepting either before cutover,
(c) pairing when available with that same early acceptance rule.
The conclusions concern delivery of the specified advertisements only.
-/
namespace Paper.Policy

open Finset NetworkPQC NetworkPQC.BGP NetworkPQC.BGP.Waves
open NetworkPQC.BGP.Algorithms NetworkPQC.Migration NetworkPQC.PQC
open Paper.Windows

set_option autoImplicit false
set_option maxRecDepth 16384

/-- The union of the two tables. Only the sender-first cell of the
original rule can be relaxed. -/
def bridgeFirst (q : Test ℕ) : Test ℕ :=
  ⟨q.left, q.right, q.before, q.leftOnly || q.after, q.rightOnly, q.after⟩

theorem union_eval (q : Test ℕ) (a b : Bool) :
    (bridgeFirst q).eval a b = (q.eval a b || (permissive q).eval a b) := by
  cases a <;> cases b <;> simp [Test.eval, bridgeFirst, permissive]

variable {PK S : Type}

def bridgeDelivery (f : Feed PK S) (left right : Bool) :=
  let u := f.packet (f.emission left)
  let pq := admit f.crypto .pqOnly f.db f.session u
  if right then pq else (admit f.crypto .legacy f.db f.session u || pq)

/-- A single fixed emission rule implements the union. It does not need
to know which state the receiver is in when the packet arrives. -/
theorem bridge_eq (f : Feed PK S) (old : f.passes .legacy = true)
    (new : f.passes .pqOnly = true) (a b : Bool) :
    bridgeDelivery f a b = (bridgeFirst f.contract).eval a b := by
  cases dual : f.bridge with
  | true =>
    have ok := Transition.mixed_phase_overlap ((Bool.and_eq_true _ _).mp dual).2 .pqOnly
    cases a <;> cases b <;>
      simp [bridgeDelivery, Feed.emission, dual, ok, Feed.packet, bridgeFirst,
        Test.eval, Feed.contract, old, new] at *
  | false =>
    have same : bridgeDelivery f a b = singleDelivery f a b := by
      simp [bridgeDelivery, singleDelivery, Feed.emission, dual]
    rw [same, delivery_eq]
    simp [bridgeFirst, Feed.contract, dual, permissive]

variable {U : Finset ℕ} {tests : List (Test ℕ)} {r due t : ℕ → ℕ}
  {base n D k H : ℕ} {expose : Bool} {delay : ℕ → ℕ → ℕ}

/-- Delay is a property of the feed, unchanged by the policy. A list can
contain differently sized feeds and may include self feeds. -/
def fixedPlan (tests : List (Test ℕ)) (U : Finset ℕ) (delay : ℕ → ℕ → ℕ)
    (expose : Bool) (k : ℕ) (r due t : ℕ → ℕ) :=
  Plan tests U (fun e => delay e.left e.right) expose k r due t

/-- Preserve an entire schedule, with its capacity, visibility, delivery
bounds and windows. The original policy can vary from feed to feed. -/
theorem preserves {policy : Test ℕ → Test ℕ}
    (allowed : ∀ q ∈ tests, policy q = q ∨ policy q = permissive q)
    (ok : fixedPlan (tests.map policy) U delay expose k r due t) :
    fixedPlan (tests.map bridgeFirst) U delay expose k r due t := by
  have lift (q) (hq : q ∈ tests) (a b : ℕ → Bool)
      (pass : (policy q).eval (a (policy q).left) (b (policy q).right) = true) :
      (bridgeFirst q).eval (a (bridgeFirst q).left) (b (bridgeFirst q).right) = true := by
    rw [union_eval, Bool.or_eq_true]
    rcases allowed q hq with h | h
    · rw [h] at pass
      exact .inl pass
    · rw [h] at pass
      exact .inr pass
  refine ⟨ok.1, ok.2.1, ?_, ?_⟩
  · intro e he s d hd
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
    refine lift q hq (fun i => decide (t i < s)) (fun i => decide (t i < s+d)) ?_
    apply ok.2.2.1 _ (List.mem_map_of_mem hq) s d
    rcases allowed q hq with h | h <;> rw [h] <;> exact hd
  · intro showBatch s X sub
    apply List.all_eq_true.mpr
    intro e he
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
    let moved := fun i => decide (i ∈ prior U t s ∪ X)
    exact lift q hq moved moved
      (List.all_eq_true.mp (ok.2.2.2 showBatch s X sub) _ (List.mem_map_of_mem hq))

/-- Every site must switch by H, including isolated sites. -/
def complete (q : Test ℕ) (base n D k H : ℕ) :=
  ∃ time, viable q base n D k time ∧ ∀ x ∈ Line.sites base n, time x ≤ H

theorem slots (cap : AtMost U t k) (finish : ∀ x ∈ U, t x ≤ H) :
    U.card ≤ (H+1)*k := by
  have maps : (U : Set ℕ).MapsTo t (range (H+1)) := fun x hx =>
    mem_range.mpr (Nat.lt_succ_of_le (finish x hx))
  calc
    U.card = ∑ j ∈ range (H+1), (batch U t j).card := card_eq_sum_card_fiberwise maps
    _ ≤ ∑ _j ∈ range (H+1), k := sum_le_sum (fun j _ => cap j)
    _ = (H+1)*k := by simp

/-- Pack consecutive site indices into batches of k. Distinct sites in
a batch have distinct remainders. -/
theorem packing (room : n+1 ≤ (H+1)*k) (base : ℕ) :
    ∃ time, AtMost (Line.sites base n) time k ∧ ∀ x ∈ Line.sites base n, time x ≤ H := by
  have pos : 0 < k := by
    by_contra! bad
    simp [show k = 0 by omega] at room
  let time := fun x => (x-base) / k
  let index := fun x => (x-base) % k
  refine ⟨time, ?_, ?_⟩
  · intro j
    let B := batch (Line.sites base n) time j
    have sub : (B : Set ℕ).MapsTo index (range k) :=
      fun _ _ => mem_range.mpr (Nat.mod_lt _ pos)
    have inj : (B : Set ℕ).InjOn index := by
      intro x hx y hy eq
      obtain ⟨mx, tx⟩ := mem_filter.mp hx
      obtain ⟨my, ty⟩ := mem_filter.mp hy
      obtain ⟨i, _, rfl⟩ := mem_image.mp mx
      obtain ⟨l, _, rfl⟩ := mem_image.mp my
      simp only [time, index, Nat.add_sub_cancel_left] at eq tx ty
      have hi := Nat.div_add_mod i k
      have hl := Nat.div_add_mod l k
      rw [tx] at hi
      rw [ty] at hl
      omega
    exact (card_le_card_of_injOn index sub inj).trans (card_range k).le
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    simp only [time, Nat.add_sub_cancel_left]
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pos).mpr ((mem_range.mp hi).trans_le room))

theorem free_iff {q : Test ℕ} (before : q.before = true) (after : q.after = true)
    (left : q.leftOnly = true) (right : q.rightOnly = true) :
    complete q base n D k H ↔ n+1 ≤ (H+1)*k := by
  constructor
  · rintro ⟨time, ok, finish⟩
    exact Line.card.ge.trans (slots ok.2.2 finish)
  · intro room
    obtain ⟨time, cap, finish⟩ := packing room base
    have always (p) (hp : p ∈ Line.tests q base n) (a b : Bool) : p.eval a b = true := by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
      simp [Line.edge, Test.eval, before, after, left, right]
    refine ⟨time, ⟨?_, ?_, cap⟩, finish⟩
    · intro j X _
      exact List.all_eq_true.mpr (fun p hp => always p hp _ _)
    · intro p hp s d _
      exact always p hp _ _

theorem cells (e : ℕ) (h : SLHHash) :
    ((eight e h).leftOnly = true ↔ e ≤ 1656) ∧
    (eight e h).rightOnly = (eight e h).leftOnly ∧
    ((eight e h).before = true ∧ (eight e h).after = true ↔ e ≤ 2411) := by
  have len : (Sig.slh h .s128).bytes = 7856 := by cases h <;> decide +kernel
  refine ⟨?_, Work.symmetric _ _, ?_⟩
  · unfold eight
    rw [Work.bridge_iff]
    simp [Work.overlap, Work.paired_bytes, len, initial, limit]
    omega
  · unfold eight
    rw [Work.before_iff, Work.after_iff, Work.single_bytes, Work.single_bytes, len]
    simp [initial, limit]
    omega

theorem paired_iff (pos : 0 < n) (e : ℕ) (h : SLHHash) :
    complete (eight e h) 64496 n D k H ↔ e ≤ 1656 ∧ n+1 ≤ (H+1)*k := by
  obtain ⟨side, symm, ends⟩ := cells e h
  constructor
  · rintro ⟨time, ok, finish⟩
    have left := ((Line.partial_iff pos symm).mp ⟨time, ok.1, ok.2.2⟩).2.2.1
    exact ⟨side.mp left, Line.card.ge.trans (slots ok.2.2 finish)⟩
  · rintro ⟨size, room⟩
    obtain ⟨before, after⟩ := ends.mpr (by omega)
    exact (free_iff before after (side.mpr size) (symm.trans (side.mpr size))).mpr room

theorem singles_iff (pos : 0 < n) (e : ℕ) (h : SLHHash) :
    complete (permissive (eight e h)) 64496 n D k H ↔
      e ≤ 2411 ∧ 1 ≤ k ∧ n * max 1 D ≤ H := by
  constructor
  · rintro ⟨time, ok, finish⟩
    exact (eight_iff pos e h).mp ⟨time, ok, finish _ (Line.site le_rfl)⟩
  · rintro ⟨size, cap, bound⟩
    obtain ⟨before, after⟩ := (cells e h).2.2.mpr size
    refine ⟨serial 64496 D, serial_ok before after after cap, ?_⟩
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    simp only [serial, Nat.add_sub_cancel_left]
    exact (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (mem_range.mp hi))).trans bound

theorem bridge_iff (pos : 0 < n) (e : ℕ) (h : SLHHash) :
    complete (bridgeFirst (eight e h)) 64496 n D k H ↔
      if e ≤ 1656 then n+1 ≤ (H+1)*k
      else e ≤ 2411 ∧ 1 ≤ k ∧ n * max 1 D ≤ H := by
  obtain ⟨side, symm, ends⟩ := cells e h
  split
  · rename_i small
    obtain ⟨before, after⟩ := ends.mpr (by omega)
    exact free_iff before after (by simp [bridgeFirst, after]) (symm.trans (side.mpr small))
  · rename_i large
    have no := Bool.eq_false_iff.mpr (fun h => large (side.mp h))
    have eq : bridgeFirst (eight e h) = permissive (eight e h) := by
      simp [bridgeFirst, permissive, no, symm]
    rw [eq, singles_iff pos]

#print axioms bridge_eq
#print axioms union_eval
#print axioms preserves
#print axioms paired_iff
#print axioms singles_iff
#print axioms bridge_iff
end Paper.Policy
