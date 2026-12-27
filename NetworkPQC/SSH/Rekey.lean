module

public import NetworkPQC.SSH.Evidence

@[expose] public section

/-!
# Directional cutover at SSH_MSG_NEWKEYS

Model one endpoint from the end of the initial exchange. A proposed
replacement is checked before activation. Sending NEWKEYS changes the
outbound keys for subsequent packets. Receiving NEWKEYS changes inbound
keys. A second exchange cannot start before both changes complete.
The original exchange hash remains the session identifier.
-/

namespace NetworkPQC.SSH

inductive Pending where
  | idle
  | ready (r : Receipt)
  | sent (r : Receipt)
  | received (r : Receipt)
  deriving DecidableEq, Repr

structure State where
  sessionId : Nat
  tx : Receipt
  rx : Receipt
  pending : Pending
  deriving DecidableEq, Repr

def initial (v : Verifier) (r : Receipt) : State :=
  ⟨v.digest r.exchange,r,r,.idle⟩

inductive Event where
  | negotiate (r : Receipt)
  | sendNew
  | receiveNew
  deriving DecidableEq, Repr

def step (v : Verifier) (peer : Peer) (p : Policy) (s : State) (e : Event) : Option State :=
  match e,s.pending with
  | .negotiate r,.idle => if accept v peer p r then some {s with pending := .ready r} else none
  | .sendNew,.ready r => some {s with tx := r, pending := .sent r}
  | .sendNew,.received r => some {s with tx := r, pending := .idle}
  | .receiveNew,.ready r => some {s with rx := r, pending := .received r}
  | .receiveNew,.sent r => some {s with rx := r, pending := .idle}
  | _,_ => none

def run (v : Verifier) (peer : Peer) (p : Policy) (s : State) : List Event → Option State
  | [] => some s
  | e :: es => (step v peer p s e).bind fun next => run v peer p next es

def Staged (G : Receipt → Prop) : Pending → Prop
  | .idle => True
  | .ready r | .sent r | .received r => G r

def Both (G : Receipt → Prop) (s : State) : Prop := G s.tx ∧ G s.rx

/-- If all new proposals have a given property, its exact propagation
depends on the two independent NEWKEYS events, even in partial traces. -/
def Effect (G : Receipt → Prop) (s t : State) (es : List Event) : Prop :=
  t.sessionId = s.sessionId ∧ Staged G t.pending ∧
    (G t.tx ↔ G s.tx ∨ Event.sendNew ∈ es) ∧
    (G t.rx ↔ G s.rx ∨ Event.receiveNew ∈ es)

variable {G : Receipt → Prop} {v : Verifier} {peer : Peer} {p : Policy}
    {s t : State} {e : Event} {es : List Event}

theorem step_effect (all : ∀ r, accept v peer p r = true → G r) (prior : Staged G s.pending)
    (ok : step v peer p s e = some t) : Effect G s t [e] := by
  cases e with
  | negotiate r =>
    cases hp : s.pending <;> simp [step,hp] at ok
    obtain ⟨h,rfl⟩ := ok
    simp [Effect,Staged,all _ h]
  | sendNew =>
    cases hp : s.pending <;> simp [step,hp,Staged] at ok prior
    all_goals subst t; simp [Effect,Staged,prior]
  | receiveNew =>
    cases hp : s.pending <;> simp [step,hp,Staged] at ok prior
    all_goals subst t; simp [Effect,Staged,prior]

theorem run_effect (all : ∀ r, accept v peer p r = true → G r) (prior : Staged G s.pending)
    (ok : run v peer p s es = some t) : Effect G s t es := by
  induction es generalizing s with
  | nil =>
    obtain rfl := Option.some.inj ok
    simp [Effect,prior]
  | cons e es ih =>
    obtain ⟨u,h1,h2⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨id1,staged,tx1,rx1⟩ := step_effect all prior h1
    obtain ⟨id2,done,tx2,rx2⟩ := ih staged h2
    refine ⟨id2.trans id1,done,?_,?_⟩
    · simp only [tx2,tx1,List.mem_cons,List.not_mem_nil,or_false,or_assoc]
    · simp only [rx2,rx1,List.mem_cons,List.not_mem_nil,or_false,or_assoc]

def Meets (p : Policy) (r : Receipt) : Prop := p.allows r.exchange.suite = true

/-- No weaker exchange may be awaiting activation at the policy change.
When both previous directions are below the new standard, both switches
are necessary and sufficient for compliance. -/
theorem cutover_iff (pending : Staged (Meets p) s.pending)
    (oldTx : ¬Meets p s.tx) (oldRx : ¬Meets p s.rx)
    (ok : run v peer p s es = some t) :
    Both (Meets p) t ↔ Event.sendNew ∈ es ∧ Event.receiveNew ∈ es := by
  have all (r) (h : accept v peer p r = true) : Meets p r := (accept_iff.mp h).2.2.2.2
  obtain ⟨_,_,tx,rx⟩ := run_effect all pending ok
  simp [Both,tx,rx,oldTx,oldRx]

/-- Successful proposals are not retroactive. The initial state is
among the prefixes and can carry older keys in both directions. -/
def Throughout (G : Receipt → Prop) (v : Verifier) (peer : Peer)
    (p : Policy) (s : State) (es : List Event) : Prop :=
  ∀ before after, es = before ++ after → ∀ u, run v peer p s before = some u → Both G u

theorem throughout_iff (all : ∀ r, accept v peer p r = true → G r)
    (pending : Staged G s.pending) :
    Throughout G v peer p s es ↔ Both G s := by
  constructor
  · intro h
    exact h [] es rfl s rfl
  · intro old before _ _ u ok
    obtain ⟨_,_,tx,rx⟩ := run_effect all pending ok
    exact ⟨tx.mpr (Or.inl old.1),rx.mpr (Or.inl old.2)⟩

theorem session_fixed {r : Receipt} (ok : run v peer p (initial v r) es = some t) :
    t.sessionId = v.digest r.exchange :=
  (run_effect (G := fun _ => True) (fun _ _ => trivial) (by trivial) ok).1

/-- Even from an initially weak state with no pending exchange, a valid
strict rekey yields independent trust guarantees for both new directions
as soon as both signals have occurred. -/
theorem rekey_safe {w : World} (sound : Sound v w) (pending : s.pending = .idle)
    (ok : run v peer hardened s es = some t)
    (sent : Event.sendNew ∈ es) (received : Event.receiveNew ∈ es) :
    Both (Safe w peer) t := by
  have ready : Staged (Safe w peer) s.pending := by simp [pending,Staged]
  obtain ⟨_,_,tx,rx⟩ := run_effect (fun _ h => safe_of_hardened sound h) ready ok
  exact ⟨tx.mpr (Or.inr sent),rx.mpr (Or.inr received)⟩

end NetworkPQC.SSH
