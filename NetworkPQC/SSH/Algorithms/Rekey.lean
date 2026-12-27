module

public import NetworkPQC.SSH.Algorithms.Coverage
public import NetworkPQC.SSH.Rekey

@[expose] public section

/-!
# Connecting method checks to the SSH receipt and NEWKEYS machine

This refinement applies to the three exact names in SSH.Kex. Neither a
NIST-curve ML-KEM method nor a vendor alias is relabelled as a base name.
-/

namespace NetworkPQC.SSH.Algorithms

def Menu.ofOffer (a : Offer) : Menu := ⟨a.exchanges.map Method.base,a.hosts⟩

theorem first_base (c s : List Kex) :
    first (c.map Method.base) (s.map Method.base) = (first c s).map Method.base := by
  induction c with
  | nil => rfl
  | cons k ks ih =>
    unfold first at *
    have mem : Method.base k ∈ s.map Method.base ↔ k ∈ s := by simp
    rw [List.map_cons,List.find?_cons,List.find?_cons,ih]
    simp only [mem]
    split <;> rfl

theorem choose_base (c s : Offer) (x : Suite) :
    (Menu.ofOffer c).choose (Menu.ofOffer s) = some (.base x.kex,x.host) ↔
      c.choose s = some x := by
  rw [Menu.chosen_iff,Offer.choose_iff]
  simp [Menu.ofOffer,first_base]

/-- base.verify checks the Ed25519 component of the selected host
algorithm. The ML-DSA component checks the same composite key, digest
and signature identifiers. Both must pass for a composite signature. -/
structure Instrument where
  base : Verifier
  mlVerified : Nat → Nat → Nat → Bool
  measured : Transcript → Lengths

namespace Instrument

def auth (a : Instrument) : Verifier :=
  {a.base with verify := fun h k d s =>
    a.base.verify h k d s && (!h.composite || a.mlVerified k d s)}

/-- Additional local checks only. Transcript hashing, pinning and
signature checks still use the original transcript. -/
def guard (a : Instrument) (g : Plan) : Verifier :=
  {a.auth with completed := fun t =>
    let k := Method.base t.suite.kex
    a.base.completed t && g.usable k && decide (a.measured t = k.fields)}

def observe (a : Instrument) (i : Peer) (r : Receipt) : Report :=
  let t := r.exchange
  let d := a.base.digest t
  ⟨.base t.suite.kex,t.suite.host,a.measured t,a.base.completed t,
    a.base.trusted i t.suite.host t.hostKey,
    a.base.verify t.suite.host t.hostKey d r.signature,
    a.mlVerified t.hostKey d r.signature⟩

variable {a : Instrument} {g : Plan} {i : Peer} {r : Receipt} {w : World}
  {s t : State} {es : List Event}

theorem accept_iff_report :
    accept (a.guard g) i hardened r = true ↔
      check g (Menu.ofOffer r.exchange.client) (Menu.ofOffer r.exchange.server)
        (a.observe i r) = true := by
  rw [accept_iff,check_iff,hardened_iff]
  simp only [guard,auth,observe,choose_base,Bool.and_eq_true,Bool.or_eq_true,
    Bool.not_eq_true',decide_eq_true_eq]
  have hybrid (k : Kex) (ok : g.usable (.base k) = true) : k.hybrid = true :=
    (Method.base_hybrid k).symm.trans ((Bool.and_eq_true _ _).mp
      ((Bool.and_eq_true _ _).mp ok).1).1
  grind

/-- Authentication is assumed sound for the combined verifier. No
authenticity premise is made on the classical component by itself. -/
theorem guard_sound (sound : Sound a.auth w) : Sound (a.guard g) w where
  pin := sound.pin
  auth := sound.auth
  key := fun peer x signed hybrid ok =>
    sound.key peer x signed hybrid ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ok).1).1

def Current (a : Instrument) (g : Plan) (w : World) (i : Peer) (r : Receipt) : Prop :=
  Safe w i r ∧ check g (Menu.ofOffer r.exchange.client) (Menu.ofOffer r.exchange.server)
    (a.observe i r) = true

theorem current_of_accept (sound : Sound (a.guard g) w)
    (ok : accept (a.guard g) i hardened r = true) : a.Current g w i r :=
  ⟨safe_of_hardened sound ok,accept_iff_report.mp ok⟩

/-- Check the still-pending receipt at the policy change, even after
one direction switched. A failed check does not undo an activation. -/
def recheck (a : Instrument) (g : Plan) (i : Peer) : Pending → Bool
  | .idle => true
  | .ready r | .sent r | .received r => accept (a.guard g) i hardened r

theorem recheck_iff (sound : Sound (a.guard g) w) (pending : Pending) :
    a.recheck g i pending = true ↔ Staged (a.Current g w i) pending := by
  have exactCheck (x : Receipt) :
      accept (a.guard g) i hardened x = true ↔ a.Current g w i x :=
    ⟨current_of_accept sound,fun ok => accept_iff_report.mpr ok.2⟩
  cases pending <;> simp [recheck,Staged,exactCheck]

/-- A family withdrawal can invalidate an already hybrid exchange.
For successful traces, the exact activation condition is directional.
Any replacement accepted under an earlier policy must be checked too. -/
theorem cutover_iff (sound : Sound (a.guard g) w) (pending : a.recheck g i s.pending = true)
    (ok : run (a.guard g) i hardened s es = some t) :
    t.sessionId = s.sessionId ∧
      (Both (a.Current g w i) t ↔
        (a.Current g w i s.tx ∨ Event.sendNew ∈ es) ∧
        (a.Current g w i s.rx ∨ Event.receiveNew ∈ es)) := by
  have staged := (recheck_iff sound _).mp pending
  obtain ⟨same,_,tx,rx⟩ := run_effect (fun _ passed => current_of_accept sound passed) staged ok
  exact ⟨same,and_congr tx rx⟩

theorem retired (gone : (Method.base r.exchange.suite.kex).group ∈ g.withdrawn) :
    ¬ a.Current g w i r := by
  intro current
  have usable := (check_iff.mp current.2).2.1
  simp [observe,Plan.usable,gone] at usable

end Instrument

end NetworkPQC.SSH.Algorithms
