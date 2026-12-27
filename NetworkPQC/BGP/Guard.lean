import NetworkPQC.BGP.Waves
import NetworkPQC.Migration.Guard

/-!
# What must be sent when policy changes race with delivery?

The sender chooses one block format or holds an advertisement back at
each tick, before learning the actual delay or receiver switch time.
All four endpoints of the timing intervals are attainable. No message
transport, retransmission, or route convergence is asserted.
-/

namespace NetworkPQC.BGP.Waves.Feed

open Migration Finset

variable {PK S : Type} {f : Feed PK S} {w : Timing} {n : ℕ} {p : Phase}

/-- An enabled emission accepted under every possible receiving policy.
A single block is always allowed by the sender policy. -/
def Reliable (f : Feed PK S) (w : Timing) (n : ℕ) (p : Phase) : Prop :=
  (p = .dual → f.allowDual = true) ∧
  w.Robust n (fun moved => admit f.crypto (phase moved) f.db f.session (f.packet p) = true)

open Placement in
theorem received_after {world : World PK S} {t d : ℕ}
    (trust : Faithful world .pq (f.db .pq)) (disc : Disciplined world .pq)
    (record : Records world f.sign) (choice : f.Reliable w n p)
    (possible : w.Possible t d) (changed : t ≤ n + d) :
    Safe world f.session (f.packet p) := by
  apply generated_safe trust disc record
  simpa [phase,changed] using choice.2 t d possible

theorem reliable_in_band (ok : w.Valid) (hn : n ∈ w.band) :
    f.Reliable w n p ↔ p = .dual ∧ f.bridge = true := by
  rw [Reliable,Timing.both_iff ok hn]
  change (_ ∧ admit f.crypto .legacy f.db f.session (f.packet p) = true ∧
    admit f.crypto .pqOnly f.db f.session (f.packet p) = true) ↔ _
  rw [← dual_iff_both]
  constructor
  · rintro ⟨enabled,accepted⟩
    have dual : p = .dual :=
      (Transition.compatible_iff _ _).mp (Transition.must_offer accepted) |>.elim id id
    subst p
    exact ⟨rfl,Bool.and_eq_true _ _ |>.mpr ⟨enabled rfl,accepted⟩⟩
  · rintro ⟨rfl,both⟩
    obtain ⟨a,b⟩ := (Bool.and_eq_true _ _).mp both
    exact ⟨fun _ => a,b⟩

/-- Outside the ambiguous interval, send the appropriate single block.
Inside it, send both if possible, otherwise withhold this send. -/
def dispatch (bridge : Bool) (w : Timing) (n : ℕ) : Option Phase :=
  if n < w.start then some .legacy
  else if w.stop ≤ n then some .pqOnly
  else if bridge then some .dual else none

def Compliant (f : Feed PK S) (w : Timing) (send : ℕ → Option Phase) : Prop :=
  ∀ n p, send n = some p → f.Reliable w n p

theorem dispatch_compliant (ok : w.Valid) (old : f.passes .legacy = true)
    (new : f.passes .pqOnly = true) : f.Compliant w (dispatch f.bridge w) := by
  intro n p
  unfold dispatch
  split
  next h =>
    rintro ⟨⟩
    refine ⟨by simp, (Timing.robust_iff ok).mpr ⟨fun _ => old,?_⟩⟩
    unfold Timing.start at h
    omega
  next h =>
    split
    next h' =>
      rintro ⟨⟩
      refine ⟨by simp, (Timing.robust_iff ok).mpr ⟨?_,fun _ => new⟩⟩
      unfold Timing.stop at h'
      omega
    next h' =>
      have inside : n ∈ w.band := mem_Ico.mpr ⟨le_of_not_gt h,lt_of_not_ge h'⟩
      split
      next b =>
        rintro ⟨⟩
        exact (reliable_in_band ok inside).mpr ⟨rfl,b⟩
      next => simp

theorem dispatch_none_iff (b : Bool) :
    dispatch b w n = none ↔ n ∈ w.band ∧ b = false := by
  simp only [dispatch,Timing.band,mem_Ico]
  split_ifs <;> simp_all

/-- Sending under both endpoint policies is necessary for each tick
in the interval. With no valid bridge all such sends must wait. -/
theorem must_wait {send : ℕ → Option Phase} (ok : w.Valid)
    (safe : f.Compliant w send) (off : f.bridge = false)
    (hn : n ∈ w.band) : send n = none := by
  cases h : send n with
  | none => rfl
  | some p =>
    have yes := ((reliable_in_band ok hn).mp (safe n p h)).2
    simp [off] at yes

/-- Count withheld opportunities in any finite set of requested sends.
This value counts slots, not seconds of downtime or distinct routes. -/
def held (send : ℕ → Option Phase) (slots : Finset ℕ) :=
  slots.filter fun i => send i = none

def unavoidable (b : Bool) (w : Timing) (slots : Finset ℕ) :=
  if b then ∅ else slots ∩ w.band

theorem held_dispatch (b : Bool) (w : Timing) (slots : Finset ℕ) :
    held (dispatch b w) slots = unavoidable b w slots := by
  ext
  cases b <;> simp [held,dispatch_none_iff,unavoidable]

theorem unavoidable_subset (ok : w.Valid) {send : ℕ → Option Phase}
    (safe : f.Compliant w send) (slots : Finset ℕ) :
    unavoidable f.bridge w slots ⊆ held send slots := by
  cases b : f.bridge with
  | true => simp [unavoidable]
  | false =>
    intro i hi
    obtain ⟨s,t⟩ := mem_inter.mp (show i ∈ slots ∩ w.band from hi)
    exact mem_filter.mpr ⟨s,must_wait ok safe b t⟩

theorem hold_budget_iff (ok : w.Valid) (old : f.passes .legacy = true)
    (new : f.passes .pqOnly = true) (slots : Finset ℕ) (k : ℕ) :
    (∃ send, f.Compliant w send ∧ (held send slots).card ≤ k) ↔
      (unavoidable f.bridge w slots).card ≤ k := by
  constructor
  · rintro ⟨send,safe,h⟩
    exact (card_le_card (unavoidable_subset ok safe slots)).trans h
  · intro h
    exact ⟨_,dispatch_compliant ok old new,by rwa [held_dispatch]⟩

theorem continuous_iff (ok : w.Valid) (old : f.passes .legacy = true)
    (new : f.passes .pqOnly = true) :
    (∃ send, f.Compliant w send ∧ ∀ n, send n ≠ none) ↔
      f.bridge = true ∨ w.width = 0 := by
  constructor
  · rintro ⟨send,safe,all⟩
    by_cases off : f.bridge = false
    · right
      rw [← Timing.count,card_eq_zero]
      exact eq_empty_of_forall_notMem (fun i hi => all i (must_wait ok safe off hi))
    · exact Or.inl (Bool.eq_true_of_not_eq_false off)
  · intro h
    refine ⟨_,dispatch_compliant ok old new,?_⟩
    intro n bad
    obtain ⟨inside,off⟩ := (dispatch_none_iff _).mp bad
    rcases h with on | zero
    · simp [off] at on
    · rw [← Timing.count,card_eq_zero] at zero
      simp [zero] at inside

end NetworkPQC.BGP.Waves.Feed
