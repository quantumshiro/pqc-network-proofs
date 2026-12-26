module

public import Mathlib.Data.List.Basic

@[expose] public section

/-!
# QUIC server amplification budgets across multiple paths

A key identifies one connection, peer address and validation epoch. Each
event is a UDP payload byte count attributed to that key, or a trusted
address-validation event. Neither address evidence nor packet parsing is
implemented here. A proposed trace is rejected at the first over-budget
transmission. A rejected trace describes a schedule that needs adjustment.
-/

namespace NetworkPQC.QUIC

structure Account where
  received : ℕ
  sent : ℕ
  validated : Bool
  deriving DecidableEq, Repr

def fresh : Account := ⟨0,0,false⟩

/-- Unvalidated paths must have enough budget for the stated demand. -/
def Account.Covers (a : Account) (d : ℕ) : Prop :=
  a.validated = true ∨ a.sent + d ≤ 3 * a.received

instance (a : Account) (d : ℕ) : Decidable (a.Covers d) := by
  unfold Account.Covers
  infer_instance

inductive Action where
  | receive (bytes : ℕ)
  | transmit (bytes : ℕ)
  | validate
  deriving DecidableEq, Repr

def Action.apply (x : Action) (a : Account) : Account :=
  match x with
  | .receive b => { a with received := a.received + b }
  | .transmit b => { a with sent := a.sent + b }
  | .validate => { a with validated := true }

/-- Budget needed just before an event, given the demand just afterwards.
A validation lifts the cap for the rest of this epoch. -/
def Action.need (x : Action) (d : ℕ) : ℕ :=
  match x with
  | .receive b => d - 3*b
  | .transmit b => b + d
  | .validate => 0

theorem Action.need_iff (x : Action) (d : ℕ) (a : Account) (safe : a.Covers 0) :
    a.Covers (x.need d) ↔ (x.apply a).Covers d := by
  cases hv : a.validated <;> cases x <;> simp [need, apply, Account.Covers, hv] at * <;> omega

variable {P : Type} [DecidableEq P]

structure Event (P : Type) where
  path : P
  action : Action
  deriving DecidableEq, Repr

abbrev Ledger (P : Type) := P → Account

def Safe (s : Ledger P) : Prop := ∀ p, (s p).Covers 0

def start : Ledger P := fun _ => fresh

omit [DecidableEq P] in
theorem start_safe : Safe (start : Ledger P) := by
  intro _
  exact Or.inr (Nat.le_refl 0)

def step (s : Ledger P) (e : Event P) : Ledger P :=
  fun p => if e.path = p then e.action.apply (s p) else s p

theorem independent (s : Ledger P) (e : Event P) {p : P} (h : e.path ≠ p) :
    step s e p = s p := by simp [step,h]

def tally (s : Ledger P) (es : List (Event P)) : Ledger P := es.foldl step s

def check (s : Ledger P) : List (Event P) → Bool
  | [] => true
  | e :: es => decide ((e.action.apply (s e.path)).Covers 0) && check (step s e) es

def EveryPrefix (s : Ledger P) (es : List (Event P)) : Prop :=
  ∀ xs ys, es = xs ++ ys → Safe (tally s xs)

variable {s : Ledger P} {e : Event P} {es : List (Event P)}

theorem step_safe (h : Safe s) :
    Safe (step s e) ↔ (e.action.apply (s e.path)).Covers 0 := by
  constructor
  · intro hs
    simpa [step] using hs e.path
  · intro hx p
    by_cases eq : e.path = p
    · subst p
      simpa [step] using hx
    · rw [independent s e eq]; exact h p

theorem every_cons :
    EveryPrefix s (e :: es) ↔ Safe s ∧ EveryPrefix (step s e) es := by
  constructor
  · intro h
    exact ⟨h [] _ rfl,fun xs ys eq => h (e :: xs) ys (by rw [eq]; rfl)⟩
  · rintro ⟨safe,rest⟩ (_|⟨x,xs⟩) ys eq
    · exact safe
    · obtain ⟨rfl,he⟩ := List.cons.inj eq
      exact rest xs ys he

/-- The forward procedure accepts exactly the schedules satisfying the
limit at *every* prefix, not only at the end of the transcript. -/
theorem check_iff (h : Safe s) :
    check s es = true ↔ EveryPrefix s es := by
  induction es generalizing s with
  | nil =>
    refine ⟨fun _ xs ys eq => ?_,fun _ => rfl⟩
    obtain ⟨rfl,_⟩ := List.append_eq_nil_iff.mp eq.symm
    exact h
  | cons e es ih =>
    rw [check, Bool.and_eq_true, decide_eq_true_eq, ← step_safe h, every_cons]
    constructor
    · rintro ⟨next,ok⟩
      exact ⟨h,(ih next).mp ok⟩
    · rintro ⟨_,rest⟩
      have next : Safe (step s e) := rest [] _ rfl
      exact ⟨next,(ih next).mpr rest⟩

def demand (p : P) : List (Event P) → ℕ
  | [] => 0
  | e :: es =>
    if e.path = p then e.action.need (demand p es) else demand p es

/-- One backwards pass per key gives the exact initial credit required. -/
theorem budget_iff (h : Safe s) :
    EveryPrefix s es ↔ ∀ p, (s p).Covers (demand p es) := by
  induction es generalizing s with
  | nil =>
    rw [← check_iff h]
    exact ⟨fun _ => h,fun _ => rfl⟩
  | cons e es ih =>
    have shift (p : P) :
        (s p).Covers (demand p (e :: es)) ↔ (step s e p).Covers (demand p es) := by
      by_cases eq : e.path = p
      · simp only [demand, step, ite_eq_left eq]
        exact Action.need_iff _ _ _ (h p)
      · simp only [demand, step, ite_eq_right eq]
    rw [every_cons, forall_congr' shift]
    constructor
    · rintro ⟨_,rest⟩
      exact (ih (rest [] _ rfl)).mp rest
    · intro all
      have safe : Safe (step s e) := by
        intro p
        exact (all p).imp_right (fun bound => Nat.le_trans (Nat.add_le_add_left (Nat.zero_le _) _) bound)
      exact ⟨h,(ih safe).mpr all⟩

/-- Minimal additional attributable inbound payload, in bytes, before a
schedule begins. This is a lower bound, independent of packetization. -/
def extra (a : Account) (d : ℕ) : ℕ :=
  if a.validated then 0 else (a.sent + d + 2) / 3 - a.received

theorem extra_iff (a : Account) (d b : ℕ) :
    extra a d ≤ b ↔ (Action.receive b |>.apply a).Covers d := by
  cases hv : a.validated <;> simp [extra, hv, Action.apply, Account.Covers]
  omega

def prefund (s : Ledger P) (bytes : P → ℕ) : Ledger P :=
  fun p => (Action.receive (bytes p)).apply (s p)

omit [DecidableEq P] in
theorem prefund_safe (h : Safe s) (bytes : P → ℕ) : Safe (prefund s bytes) := by
  intro p
  have safe := h p
  exact safe.imp_right (fun bound => Nat.le_trans bound (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)))

theorem minimum_input_iff (h : Safe s) (bytes : P → ℕ) :
    check (prefund s bytes) es = true ↔ ∀ p, extra (s p) (demand p es) ≤ bytes p := by
  rw [check_iff (prefund_safe h _), budget_iff (prefund_safe h _)]
  exact forall_congr' fun p => (extra_iff _ _ _).symm

end NetworkPQC.QUIC
