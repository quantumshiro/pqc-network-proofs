import NetworkPQC.BGP.MLDSA
import NetworkPQC.BGP.Producer

/-!
# Pure ML-DSA sender for the experimental suite

Failure to finish within the supplied bound, a missing signing request
or a failed codec round trip yields no segment. The encoder checks typed
equality, not the result of signature verification. Functional correctness
of each emitted signature follows from the imported signature proof.
This is a reference model with explicit coins, not secret-key storage.
-/

namespace NetworkPQC.BGP.ML.Sender

open Octets MLDSA.Concrete Export

/-- One model input. Provisioning, authorization, entropy, and erasure
are external. Never run this research model with operational secrets. -/
structure Ticket where
  ski : SKI
  seed : MLDSA.Bytes 32
  coins : MLDSA.Bytes 32
  attempts : Nat

variable (a : MLDSA.ParameterSet)

def keys (t : Ticket) : Keys a :=
  MLDSA.keyGenFromSeed a.params (shake.primitives a.params) concreteNTTRingOps t.seed

def publicBytes (t : Ticket) : Bytes := encodeKey a (keys a t).1

def components (s : Signature a) :
    MLDSA.CommitHashBytes a.params × MLDSA.RqVec a.params.l × Vector Hint a.params.k :=
  (s.cTilde, s.z, s.h)

theorem components_inj {x y : Signature a} (eq : components a x = components a y) : x = y := by
  cases x
  cases y
  simp only [components, Prod.mk.injEq] at eq
  obtain ⟨rfl, rfl, rfl⟩ := eq
  rfl

def checkedEncode (s : Signature a) : Option Bytes := do
  let bs := encodeSig a s
  let value ← decodeSig a bs
  if components a value = components a s then some bs else none

theorem checked_iff {s : Signature a} {bs : Bytes} :
    checkedEncode a s = some bs ↔ bs = encodeSig a s ∧ decodeSig a bs = some s := by
  constructor
  · intro h
    unfold checkedEncode at h
    obtain ⟨v, hv, ok⟩ := Option.bind_eq_some_iff.mp h
    split at ok
    · next eq =>
      cases components_inj a eq
      cases ok
      exact ⟨rfl, hv⟩
    · contradiction
  · rintro ⟨rfl, h⟩
    simp [checkedEncode, h]

def runSign (t : Ticket) (m : Message Bytes) : Option (Signature a) :=
  let k := keys a t
  let pr := shake.primitives a.params
  let mu := pr.hashMessage k.2.tr (framed a (Wire.encode m))
  let mask := pr.hashPrivateSeed k.2.key t.coins mu
  MLDSA.fipsSignLoop a.params pr concreteNTTRingOps k.2 (pr.expandA k.1.rho) mu mask t.attempts

def issue (t : Ticket) (m : Message Bytes) : Option (Segment Bytes) := do
  let typed ← runSign a t m
  let bs ← checkedEncode a typed
  return ⟨t.ski, bs⟩

theorem issue_spec (old : Bytes → Bytes → Bytes → Bool)
    {t : Ticket} {m : Message Bytes} {out : Segment Bytes} (hl : m.lane = .pq)
    (ok : issue a t m = some out) :
    out.ski = t.ski ∧ out.sig.length = a.params.signatureBytes ∧
      (crypto a old).verify (publicBytes a t) m out.sig = true := by
  obtain ⟨sig, signed, packed⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨bs, encoded, eq⟩ := Option.bind_eq_some_iff.mp packed
  have outEq : (⟨t.ski, bs⟩ : Segment Bytes) = out := Option.some.inj eq
  obtain ⟨rfl, roundTrip⟩ := (checked_iff a).mp encoded
  subst out
  let k := keys a t
  let pr := shake.primitives a.params
  let mu := pr.hashMessage k.2.tr (framed a (Wire.encode m))
  have valid : MLDSA.validKeyPair a.params pr concreteNTTRingOps k.1 k.2 = true :=
    (MLDSA.validKeyPair_eq_true_iff _ _ _ _ _).mpr ⟨t.seed, rfl⟩
  exact ⟨rfl, decode_width a _ _ roundTrip, verify_success a old k.1 k.2 m hl sig
    (pr.hashPrivateSeed k.2.key t.coins mu) t.attempts valid signed roundTrip⟩

abbrev Requests := Hop → Message Bytes → Option Ticket

def signer (requests : Requests) : Signer Bytes
  | .classical, _, _ => none
  | .pq, h, m => (requests h m).bind fun t => issue a t m

def Registered (db : Snapshot Bytes) (requests : Requests) : Prop :=
  ∀ h m t, requests h m = some t →
    (⟨h.asn, t.ski, publicBytes a t⟩ : Binding Bytes) ∈ (db .pq).keys

theorem emits_valid (old : Bytes → Bytes → Bytes → Bool) {db : Snapshot Bytes}
    {requests : Requests} (registered : Registered a db requests) :
    EmitsValid (crypto a old) db (signer a requests) := by
  intro h m seg hl issued
  obtain ⟨t, chosen, made⟩ := Option.bind_eq_some_iff.mp issued
  obtain ⟨ski, len, ok⟩ := issue_spec a old hl made
  have enough : 0 < a.params.signatureBytes := by cases a <;> decide
  exact ⟨show 0 < seg.sig.length from len.symm ▸ enough, publicBytes a t,
    by rw [ski]; exact registered _ _ _ chosen, ok⟩

/-- No blanket assumption on successful signing or codec round trips.
Registration, a ready session and origin, and the address-family-specific
next-hop length are explicit. The additional two conditions are necessary
and sufficient for the specific frame, arbitrary finite path and coins. -/
theorem transmit_iff (old : Bytes → Bytes → Bytes → Bool) {db : Snapshot Bytes}
    {requests : Requests} (registered : Registered a db requests)
    {s : Session} {n : Prefix} {path : Path} (expected : Reception db s n path)
    {nh : Bytes} (next : nh.length = Packet.nextHopLength n.afi) :
    let c := crypto a old
    let sign := signer a requests
    let u := generate sign .pqOnly n s.receiver path
    let f : Packet.Frame := ⟨u, nh⟩
    Packet.receive c .pqOnly db s f.bytes = some f ↔
      (build sign .pq n s.receiver path).isSome = true ∧ u.bytes c ≤ limit s.extended :=
  packet_round_trip_iff expected (emits_valid a old registered) (fun _ => rfl) next

end NetworkPQC.BGP.ML.Sender
