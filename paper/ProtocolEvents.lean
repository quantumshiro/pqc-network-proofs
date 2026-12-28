import NetworkPQC.DNSSEC.Algorithms.Main
import NetworkPQC.TLS.Algorithms.Main
import NetworkPQC.QUIC.Algorithms.Main

/-!
# Binary events from three concrete protocol checks

Each experiment has its own meaning for x and y. The booleans choose
inputs to the existing checkers. The truth tables below are conclusions.
The experiments fix the remaining fields of the repository scenarios
and make no assumptions about probabilities or independence.
-/

namespace Paper.ProtocolEvents

open NetworkPQC NetworkPQC.PQC

set_option autoImplicit false

section DNS

open NetworkPQC.DNSSEC.Algorithms (Reply dnskey rrsig)
open NetworkPQC.DNSSEC.Algorithms.Scenario (leafKeys)

/-- During overlap, keep both ML-DSA-44 keys and a renewed signature,
then add one ML-DSA-65 key and its signature. After rollover use the
two-key ML-DSA-65 layout. The classical records remain in both replies. -/
def dnsReply (x : Bool) : Reply :=
  if x then leafKeys.overlap .ml44 else leafKeys

/-- The true setting selects the smaller TCP payload cap. The event
checks delivery of the full DNSKEY response including its PQ records. -/
def dns (x y : Bool) : Bool :=
  ((dnsReply x).exchange .ml65 (if y then 8192 else 12288)).arrives true

theorem dns_sizes :
    leafKeys.udp = 1232 ∧ leafKeys.total .ml44 = 5426 ∧
    dnskey leafKeys.owner .ml65 = 1968 ∧ rrsig leafKeys.owner leafKeys.signer .ml65 = 3352 ∧
    (dnsReply false).total .ml65 = 7595 ∧ (dnsReply true).total .ml65 = 10746 := by
  decide +kernel

/-- Both layouts need a complete retry over TCP. The cap excludes
the two-octet DNS length prefix. -/
theorem dns_tcp_iff (x : Bool) (cap : ℕ) :
    ((dnsReply x).exchange .ml65 cap).arrives true = true ↔
      (if x then 10746 else 7595) ≤ cap := by
  have need : (dnsReply x).requiredTCP .ml65 = (if x then 10746 else 7595) := by
    cases x <;> decide +kernel
  have bound : (if x then 10746 else 7595) ≤ DNSSEC.Algorithms.ceiling := by
    cases x <;> decide
  rw [Reply.requiredTCP_iff, need, le_min_iff, and_iff_right bound]

theorem dns_eq (x y : Bool) : dns x y = !(x && y) := by
  cases x <;> cases y <;> decide +kernel

end DNS

section TLS

open NetworkPQC.TLS.Algorithms
open NetworkPQC.TLS.Algorithms.Scenario (client direct)

/-- True chooses SLH-DSA-SHA2-128s, false chooses SLH-DSA-SHAKE-128s.
The two inputs select the server and client algorithms separately. -/
def tlsSig (b : Bool) : Sig := .slh (if b then .sha2 else .shake) .s128

/-- The single advertised scheme applies to both CertificateVerify and
the issuer signature because signature_algorithms_cert is absent. -/
def tlsOffer (y : Bool) : Offer :=
  {client with signatures := [.pq (tlsSig y)]}

def tls (x y : Bool) : Bool :=
  ((tlsOffer y).attempt (direct (tlsSig x)) .hybrid TLS.strict 16384).isSome

/-- One transmitted certificate, no intermediates. Both hash choices
fit the same reservation for Certificate and CertificateVerify. -/
theorem tls_sizes (x : Bool) :
    let c := direct (tlsSig x)
    c.wire.map Entry.certData = [8201] ∧ c.rawBytes = 15744 ∧ c.overhead = 334 ∧
    c.certificate = 8214 ∧ c.certificateVerify = 7864 ∧ c.authBytes = 16078 ∧
    c.fits 16384 = true := by
  cases x <;> decide +kernel

/-- A larger budget can address a size failure only when the precise
algorithm identities already agree. -/
theorem tls_budget_iff (x y : Bool) (budget : ℕ) :
    let c := direct (tlsSig x)
    (tlsOffer y).attempt c .hybrid TLS.strict budget = some (c.profile .hybrid) ↔
      x = y ∧ 16078 ≤ budget := by
  intro c
  have compatible : (tlsOffer y).schemes c = true ↔ x = y := by
    unfold c
    cases x <;> cases y <;> decide +kernel
  have valid : c.valid = true := (Scenario.all_profiles (tlsSig x)).1
  have size : c.authBytes = 16078 := (tls_sizes x).2.2.2.2.2.1
  have selected : (tlsOffer y).client.run TLS.strict [c.profile .hybrid] =
      some (c.profile .hybrid) := by
    unfold c
    cases x <;> cases y <;> decide +kernel
  rw [Offer.attempt_iff, compatible, ← Chain.valid_iff, size,
    and_iff_right valid, and_iff_left selected]

theorem tls_eq (x y : Bool) : tls x y = (x == y) := by
  cases x <;> cases y <;> decide +kernel

end TLS

section QUIC

open NetworkPQC.TLS.Algorithms (Entry)
open NetworkPQC.TLS.Algorithms.Scenario (client direct group other path)
open NetworkPQC.QUIC.Algorithms (Auth Hybrid Exchange)

/-- The server always selects X25519MLKEM768. The optional second
share is SecP256r1MLKEM768 in the same ClientHello. -/
def quicShares (x : Bool) : List Hybrid :=
  if x then [group, .secP256r1MLKEM768] else [group]

def quicSig (y : Bool) : Sig := if y then .ml44 else .ml87

/-- Use the TLS bridge so that exact scheme, chain, group and encoding
checks precede the QUIC first-flight test. The fixed 312 bytes exclude
both authentication messages. The bridge charges their full lengths. -/
def quic (x y : Bool) : Bool :=
  let s := quicSig y
  (TLS.Algorithms.Bridge.attempt (direct s) (Auth.direct s) other path client
    (quicShares x) group).isSome

def quicBase (x : Bool) : Exchange := other.offered (quicShares x) group

/-- All client Initial datagrams are credited to the unvalidated path
before sending the response. The budget is for complete TLS messages. -/
theorem quic_credit (x : Bool) :
    let b := quicBase x
    b.client = (if x then 2759 else 1506) ∧ b.server = 1226 ∧ b.encrypted = 312 ∧
    path.pack 1200 b.server = [1290] ∧
    path.pack 1200 b.client = (if x then [1350,1350,1200] else [1350,1200]) ∧
    b.received path = (if x then 3900 else 2550) ∧
    3 * b.received path = (if x then 11700 else 7650) ∧
    b.authBudget path = some (if x then 9586 else 5728) := by
  cases x <;> decide +kernel

theorem quic_sizes (y : Bool) :
    let c := direct (quicSig y)
    c.wire.map Entry.certData = [if y then 4049 else 7536] ∧
    c.rawBytes = (if y then 6152 else 11846) ∧ c.overhead = 338 ∧
    c.certificate = (if y then 4062 else 7549) ∧
    c.certificateVerify = (if y then 2428 else 4635) ∧
    c.authBytes = (if y then 6490 else 12184) := by
  cases y <;> decide +kernel

/-- This compares UDP payload bytes including packetization and Initial
padding. There is no second client flight, address validation or ACK
between receipt of the ClientHello and completion of the response. -/
theorem quic_flight (x y : Bool) :
    let f := (quicBase x).addAuth (direct (quicSig y)).authBytes
    f.encrypted = (if y then 6802 else 12496) ∧
    (f.response path).sum = (if y then 8476 else 14426) ∧
    (quic x y = true ↔ (f.response path).sum ≤ 3 * f.received path) := by
  cases x <;> cases y <;> decide +kernel

theorem quic_eq (x y : Bool) : quic x y = (x && y) := by
  cases x <;> cases y <;> decide +kernel

end QUIC

end Paper.ProtocolEvents
