module

public import NetworkPQC.SSH.Algorithms.Rekey
public import NetworkPQC.SSH.Algorithms.Threshold
public import NetworkPQC.SSH.Main

@[expose] public section

/-!
# Reproducible SSH KEX and host-signature examples

The payload targets are local planning constraints. The checks below
use synthetic observations, not cryptographic verification or traffic.
-/

namespace NetworkPQC.SSH.Algorithms.Examples

def ml := Method.base .mlkem768x25519
def sn := Method.base .sntrup761x25519
def menu (methods : List Method) : Menu := ⟨methods,[.mldsa44Ed25519,.ed25519]⟩
def full := menu [.mlkem1024nistp384,.mlkem768nistp256,ml,sn,.sntrupOpenSSH,.base .curve25519]
def standard := target ⟨32768,32768⟩
def narrow := target ⟨1221,5014⟩

def choice (b : Lengths) :=
  ((full.restrict (target b)).choose full).map fun pair => pair.1.name

def choices := [⟨1194,5560⟩,⟨1195,4966⟩,⟨1221,5014⟩,⟨1221,5015⟩,
  ⟨1254,5048⟩,⟨1670,5560⟩].map choice

theorem boundaries : choices =
    [none,some sn.name,some sn.name,some ml.name,
     some Method.mlkem768nistp256.name,some Method.mlkem1024nistp384.name] := by
  decide +kernel

def groups (methods : List Method) : Nat :=
  (((menu methods).common full standard).image Method.group).card

theorem names_and_groups :
    (menu [sn]).choose (menu [.sntrupOpenSSH]) = none ∧
    (menu [sn,.sntrupOpenSSH]).choose (menu [.sntrupOpenSSH]) =
      some (.sntrupOpenSSH,.mldsa44Ed25519) ∧
    (menu [ml]).choose (menu [.mlkem768nistp256]) = none ∧
    groups [sn,.sntrupOpenSSH] = 1 ∧
    groups [ml,.mlkem768nistp256,.mlkem1024nistp384] = 1 ∧
    groups [ml,sn] = 2 := by decide +kernel

theorem exact_reserve (b : Lengths) :
    (∀ X : Finset Group, X.card ≤ 1 →
      ((full.restrict ((target b).remove X)).choose full).isSome = true) ↔
      1221 ≤ b.init ∧ 5015 ≤ b.reply := by
  have snShared : full.shared full sn := by unfold Menu.shared; decide
  have mlShared : full.shared full ml := by unfold Menu.shared; decide
  rw [Menu.reserve_iff snShared mlShared]
  exact and_iff_right (by unfold Menu.compatibleHost; decide)

def sample (m : Method) : Report := ⟨m,.mldsa44Ed25519,m.fields,true,true,true,true⟩

/-- An equally capable peer can still select a method outside the target.
Filtering initiates a distinct exchange and needs new evidence. -/
theorem postselection :
    (menu [ml,sn]).choose full = some (ml,.mldsa44Ed25519) ∧
    check narrow (menu [ml,sn]) full (sample ml) = false ∧
    check narrow (menu [ml,sn]) full (sample sn) = false ∧
    check narrow ((menu [ml,sn]).restrict narrow) full (sample sn) = true := by
  decide +kernel

theorem failed_evidence :
    check standard full full (sample .mlkem1024nistp384) = true ∧
    check standard full full {(sample .mlkem1024nistp384) with measured := ml.fields} = false ∧
    check standard full full {(sample .mlkem1024nistp384) with edVerified := false} = false ∧
    check standard full full {(sample .mlkem1024nistp384) with mlVerified := false} = false ∧
    check standard full full {(sample .mlkem1024nistp384) with trusted := false} = false := by
  decide +kernel

/-- The old fixture checks one synthetic signature identifier. Here a
second flag also requires the fixture's hybrid transcript tag. -/
def probe : Instrument where
  base := SSH.Examples.verifier
  mlVerified := fun _ digest _ => decide (digest = 22)
  measured := fun t => (Method.base t.suite.kex).fields

theorem probe_sound : Sound probe.auth SSH.Examples.world where
  pin := SSH.Examples.sound.pin
  auth := fun i x sig own composite ok =>
    SSH.Examples.sound.auth i x sig own composite ((Bool.and_eq_true _ _).mp ok).1
  key := SSH.Examples.sound.key

def before := SSH.Examples.new
def replacement := SSH.Examples.receipt 9 SSH.Examples.snOffer SSH.Examples.snOffer
  ⟨.sntrup761x25519,.mldsa44Ed25519⟩
def after := standard.remove {.mlkem}
def start := initial probe.auth before
def change := run (probe.guard after) 9 hardened

theorem exchange_trace :
    accept probe.auth 9 hardened before = true ∧
    change start [.negotiate before] = none ∧
    change start [.negotiate replacement,.sendNew] =
      some ⟨start.sessionId,replacement,before,.sent replacement⟩ ∧
    change start [.negotiate replacement,.sendNew,.receiveNew] =
      some ⟨start.sessionId,replacement,replacement,.idle⟩ := by decide +kernel

theorem direction_iff {es : List Event} {t : State} (ok : change start es = some t) :
    Both (probe.Current after SSH.Examples.world 9) t ↔
      Event.sendNew ∈ es ∧ Event.receiveNew ∈ es := by
  have gone : ¬probe.Current after SSH.Examples.world 9 before :=
    Instrument.retired (by decide)
  have effect := Instrument.cutover_iff (Instrument.guard_sound probe_sound) rfl ok
  simpa only [start,initial,gone,false_or] using effect.2

/-- A replacement preapproved before withdrawal can still become active. -/
theorem stale_pending :
    let current := initial probe.auth replacement
    let staged := {current with pending := Pending.ready before}
    run (probe.guard standard) 9 hardened current [.negotiate before] = some staged ∧
      probe.recheck after 9 staged.pending = false ∧
      change staged [.sendNew,.receiveNew] = some ⟨current.sessionId,before,before,.idle⟩ ∧
      after.usable (Method.base before.exchange.suite.kex) = false := by decide +kernel

end NetworkPQC.SSH.Algorithms.Examples
