import NetworkPQC.BGP.Algorithms.Line
import NetworkPQC.BGP.Algorithms.Verifier
import NetworkPQC.Migration.Transit

/-!
Sensitivity analysis for the mixed-state contract in the paper.

The pre-cutover receiver in this counterfactual test accepts a successful
old OR new check. The post-cutover receiver requires PQ. Each sender emits
one complete pre-provisioned block. These are independent interface tests,
not permission to strip a block from a transiting BGPsec advertisement.
-/
namespace Paper.Policy

open Finset NetworkPQC NetworkPQC.BGP NetworkPQC.BGP.Waves
open NetworkPQC.BGP.Algorithms NetworkPQC.Migration NetworkPQC.PQC

set_option autoImplicit false
set_option maxRecDepth 16384

/-- Entries 00, 10, 01, 11. A sender-first switch is acceptable. -/
def permissive (q : Test ℕ) : Test ℕ :=
  ⟨q.left, q.right, q.before, q.after, false, q.after⟩

variable {PK S : Type}

def singleDelivery (f : Feed PK S) (left right : Bool) :=
  let u := f.packet (phase left)
  let pq := admit f.crypto .pqOnly f.db f.session u
  if right then pq else (admit f.crypto .legacy f.db f.session u || pq)

/-- Connect the alternative table to the same generated packets and the
same two admission functions used by the original feed model. -/
theorem delivery_eq (f : Feed PK S) (left right : Bool) :
    singleDelivery f left right = (permissive f.contract).eval left right := by
  have pq := Feed.no_mixed_single (f := f) (a := false) (b := true) (by decide)
  have old := Feed.no_mixed_single (f := f) (a := true) (b := false) (by decide)
  cases left <;> cases right <;>
    simp [singleDelivery, permissive, Feed.contract, Feed.passes, Test.eval, phase] at *
  all_goals simp_all

variable {q : Test ℕ} {base n D k deadline : ℕ} {t : ℕ → ℕ}

def viable (q : Test ℕ) (base n D k : ℕ) (t : ℕ → ℕ) : Prop :=
  Interleaved (Line.tests q base n) (Line.sites base n) t ∧
  InFlight (Line.tests q base n) t (fun _ => D) ∧
  AtMost (Line.sites base n) t k

theorem necessary (bad : q.rightOnly = false) (ok : viable q base n D k t)
    (i : ℕ) (hi : i < n) : t (base+i) + max 1 D ≤ t (base+i+1) := by
  have mem := Line.link (e := q) (base := base) hi
  have gap : t (base+i) + D ≤ t (base+i+1) := ok.2.1.gap mem bad
  have dep : Depends (needs (Line.tests q base n)) (base+i+1) (base+i) :=
    List.mem_flatMap.mpr ⟨_, mem, mem_needs.mpr (.inr ⟨bad, rfl, rfl⟩)⟩
  have order := ((interleaved_iff Line.scope).mp ok.1).2 dep (by omega)
  omega

theorem lower (bad : q.rightOnly = false) (ok : viable q base n D k t)
    (i : ℕ) (hi : i ≤ n) : i * max 1 D ≤ t (base+i) := by
  induction i with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc]
    exact (Nat.add_le_add_right (ih (by omega)) _).trans (necessary bad ok j hi)

def serial (base D x : ℕ) := (x - base) * max 1 D

theorem serial_step (base D i : ℕ) :
    serial base D (base+i+1) = serial base D (base+i) + max 1 D := by
  simp only [serial, Nat.add_sub_cancel_left, Nat.add_assoc, Nat.succ_mul]

theorem serial_ok (before : q.before = true) (after : q.after = true)
    (allow : q.leftOnly = true) (budget : 1 ≤ k) : viable q base n D k (serial base D) := by
  have ends : endpoints (Line.tests q base n) = true := by
    apply endpoints_iff.mpr
    intro e he
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
    exact ⟨before, after⟩
  have order : Separated (needs (Line.tests q base n)) (serial base D) := by
    intro x y dep _
    obtain ⟨e, he, pair⟩ := List.mem_flatMap.mp dep
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
    rcases mem_needs.mp pair with ⟨h, -, -⟩ | ⟨_, rfl, rfl⟩
    · exact (Bool.false_ne_true (h.symm.trans allow)).elim
    · simp only [Line.edge, serial_step]
      omega
  refine ⟨(interleaved_iff Line.scope).mpr ⟨ends, order⟩,
    inFlight_iff.mpr ⟨ends, order.ordered, ?_⟩, ?_⟩
  · intro e he _
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
    simp only [Line.edge, serial_step]
    omega
  · intro m
    refine le_trans (card_le_one_iff.mpr ?_) budget
    intro x y hx hy
    obtain ⟨mx, ex⟩ := mem_filter.mp hx
    obtain ⟨my, ey⟩ := mem_filter.mp hy
    obtain ⟨a, _, rfl⟩ := mem_image.mp mx
    obtain ⟨b, _, rfl⟩ := mem_image.mp my
    have eq := ex.trans ey.symm
    simp only [serial, Nat.add_sub_cancel_left] at eq
    exact congrArg (base + ·) (Nat.eq_of_mul_eq_mul_right (by omega) eq)

/-- The last site's switch index is measured from zero. Messages sent
at tick t(x) still use the old format. -/
theorem deadline_iff (pos : 0 < n) :
    (∃ t, viable (permissive q) base n D k t ∧ t (base+n) ≤ deadline) ↔
    q.before = true ∧ q.after = true ∧ 1 ≤ k ∧ n * max 1 D ≤ deadline := by
  constructor
  · rintro ⟨t, ok, last⟩
    have ends := (Line.ends pos).mp (ok.1.atomic.endpoints_ok Line.scope)
    have mem : base ∈ Line.sites base n := Line.site (i := 0) (Nat.zero_le n)
    have nb : (batch (Line.sites base n) t (t base)).Nonempty :=
      ⟨base, mem_filter.mpr ⟨mem, rfl⟩⟩
    exact ⟨ends.1, ends.2, (card_pos.mpr nb).trans_le (ok.2.2 _),
      (lower rfl ok n le_rfl).trans last⟩
  · rintro ⟨before, after, budget, finish⟩
    exact ⟨serial base D, serial_ok before after after budget, by simpa [serial]⟩

/-- A positive delay defeats the symmetric no-overlap contract even
with atomic visibility and no upper bound on the batch size. -/
theorem blocked (pos : 0 < n) (delay : 0 < D)
    (h₁ : q.leftOnly = false) (h₂ : q.rightOnly = false) (time : ℕ → ℕ) :
    ¬ InFlight (Line.tests q base n) time (fun _ => D) := by
  intro ok
  have mem := Line.link (e := q) (base := base) (i := 0) pos
  have gap : time (base+0) + D ≤ time (base+0+1) := ok.gap mem h₂
  have dep : Depends (needs (Line.tests q base n)) (base+0) (base+0+1) :=
    List.mem_flatMap.mpr ⟨_, mem, mem_needs.mpr (.inl ⟨h₁, rfl, rfl⟩)⟩
  have order := (inFlight_iff.mp ok).2.1 dep
  omega

/-- Same workloads and size bounds as in Paper.atomic. The single-only
variant also changes emission whenever a pair would have fit. -/
def eight (e : ℕ) (h : SLHHash) : Test ℕ :=
  (Work.mk 64496 64497 8 e true true none).entry (.slh h .s128)

theorem eight_iff (pos : 0 < n) (e : ℕ) (h : SLHHash) :
    (∃ t, viable (permissive (eight e h)) 64496 n D k t ∧
      t (64496+n) ≤ deadline) ↔
      e ≤ 2411 ∧ 1 ≤ k ∧ n * max 1 D ≤ deadline := by
  have len : (Sig.slh h .s128).bytes = 7856 := by cases h <;> decide +kernel
  rw [deadline_iff pos]
  unfold eight
  rw [Work.before_iff, Work.after_iff, Work.single_bytes, Work.single_bytes, len]
  simp [initial, limit]
  omega

theorem eight_blocked (pos : 0 < n) (delay : 0 < D) {e : ℕ}
    (oversize : 1656 < e) (h : SLHHash) (time : ℕ → ℕ) :
    ¬ InFlight (Line.tests (eight e h) 64496 n) time (fun _ => D) := by
  have no : (eight e h).leftOnly = false := by
    apply Bool.eq_false_iff.mpr
    intro accepted
    unfold eight at accepted
    rw [Work.bridge_iff] at accepted
    have len : (Sig.slh h .s128).bytes = 7856 := by cases h <;> decide +kernel
    simp [Work.overlap, Work.paired_bytes, len, initial, limit] at accepted
    omega
  exact blocked pos delay no ((Work.symmetric _ _).trans no) time

#print axioms eight_iff
#print axioms eight_blocked
#print axioms delivery_eq
#print axioms deadline_iff
#print axioms blocked
end Paper.Policy
