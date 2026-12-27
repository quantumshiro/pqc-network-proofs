module

public import NetworkPQC.TLS.Algorithms.Records
public import NetworkPQC.TLS.Algorithms.QUIC

@[expose] public section

/-!
# Synthetic TLS credential comparisons

Reserve 256 encoded octets of other TBSCertificate fields per
certificate. No TLS CertificateEntry extensions unless specified.
Inputs with extreme sizes test length fields, not certificate validity.
-/

namespace NetworkPQC.TLS.Algorithms.Scenario

open PQC

def subject (s : Sig) : Subject := ⟨.pq s,256,[]⟩
def direct (s : Sig) := Chain.uniform (subject s) 0
def throughCA (s : Sig) := Chain.uniform (subject s) 1

def client : Offer := ⟨[.hybrid],[.hybrid],Sig.all.map Scheme.pq,none,false⟩

structure Row where
  name : String
  certificate : ℕ
  certificateVerify : ℕ
  total : ℕ
  records : ℕ
  withIntermediate : ℕ
  deriving Repr

def row (s : Sig) : Row :=
  let c := direct s
  ⟨s.name,c.certificate,c.certificateVerify,c.authBytes,
    (Records.pack c.authBytes).length,(throughCA s).authBytes⟩

def table : List Row := Sig.all.map row

theorem all_profiles (s : Sig) :
    (direct s).valid = true ∧ (throughCA s).valid = true ∧
    client.attempt (direct s) .hybrid strict (direct s).authBytes =
      some ((direct s).profile .hybrid) ∧
    client.attempt (direct s) .hybrid strict ((direct s).authBytes - 1) = none := by
  cases s with
  | slh h p => cases h <;> cases p <;> decide +kernel
  | _ => decide +kernel

theorem single_record :
    (Sig.all.filter fun s => (direct s).fits 16384) =
      [.ml44,.ml65,.ml87,.slh .sha2 .s128,.slh .shake .s128,.fn512,.fn1024] ∧
    (Sig.all.filter fun s => (throughCA s).fits 16384) =
      [.ml44,.ml65,.fn512,.fn1024] := by decide +kernel

/-- Distinct algorithms on the trust anchor, intermediate and leaf.
The sender's first certificate has an ML-DSA-87 public key and an
ML-DSA-65 issuer signature. -/
def mixed : Chain := ⟨.pq .ml44,[subject .ml65],subject .ml87⟩

def selective : Offer :=
  ⟨[.hybrid],[.hybrid],[.pq .ml87],some [.pq .ml44,.pq .ml65],false⟩

theorem mixed_chain :
    mixed.wire.map Entry.certData = [6218,4689] ∧
    mixed.certificate = 10925 ∧ mixed.certificateVerify = 4635 ∧
    mixed.authBytes = 15560 ∧ mixed.rawBytes = 14900 ∧
    selective.attempt mixed .hybrid strict 15560 = some (mixed.profile .hybrid) ∧
    selective.attempt mixed .hybrid strict 15559 = none ∧
    ({selective with certSignatures := none} : Offer).attempt mixed .hybrid strict 15560 = none := by
  decide +kernel

/-- A pure-PQ projected path is insufficient to infer agreement on an
algorithm, including when both choices have identical raw sizes. -/
theorem same_size_different_scheme :
    let a := direct (.slh .sha2 .s128)
    let b := direct (.slh .shake .s128)
    let one := {client with signatures := [.pq (.slh .sha2 .s128)]}
    a.authBytes = b.authBytes ∧ a.profile .hybrid = b.profile .hybrid ∧
    one.attempt a .hybrid strict 16384 = some (a.profile .hybrid) ∧
    one.attempt b .hybrid strict 16384 = none := by decide +kernel

theorem classical_issuer :
    let c : Chain := ⟨.ed25519,[],subject .ml44⟩
    let both := {client with certSignatures := some [.ed25519]}
    c.leaf.scheme.lane = .pq ∧
    both.attempt c .hybrid optional 65535 = some (c.profile .hybrid) ∧
    both.attempt c .hybrid strict 65535 = none ∧
    ¬(c.profile .hybrid).Authenticated := by
  simp only [Profile.authenticated_iff]
  decide +kernel

def withExtension (s : Sig) (n : ℕ) : Chain :=
  ⟨.pq s,[],{subject s with extensions := [n]}⟩

def giant (n : ℕ) : Chain :=
  ⟨.pq .ml44,[],{subject .ml44 with fields := n}⟩

/-- One octet more overflows the enclosing vector or Handshake body
even though the immediately nested payload still fits its length field. -/
theorem nested_limits :
    (withExtension .ml44 65531).valid = true ∧
    (withExtension .ml44 65532).valid = false ∧
    (giant 16773411).certificateBody = u24 ∧
    (giant 16773411).valid = true ∧
    (giant 16773412).listBytes ≤ u24 ∧
    (giant 16773412).valid = false := by decide +kernel

theorem extension_size (s : Sig) (n : ℕ) :
    (withExtension s n).authBytes = (direct s).authBytes + 4 + n := by
  rw [Chain.auth_exact,Chain.auth_exact]
  simp [subject,withExtension,direct,Chain.uniform,Chain.listBytes,Chain.wire,Chain.entries,
    Chain.issue,Entry.bytes,Entry.extensions,Entry.certData,Entry.tbs]
  omega

open NetworkPQC.QUIC.Algorithms

/-- In this example 312 octets remain in the handshake stream outside
both authentication messages. The 338 additional octets of DER and TLS
framing for a direct ML-DSA-44 certificate recover the earlier 650. -/
def path : Layout := ⟨1286,64,by decide,by decide⟩
def other : Framing := ⟨280,98,312⟩
def group := Hybrid.x25519MLKEM768
def base := other.offered [group] group

def quic (s : Sig) :=
  Bridge.attempt (direct s) (Auth.direct s) other path client [group] group

theorem flight :
    base.received path = 2550 ∧ base.authBudget path = some 5728 ∧
    (Bridge.framed (direct .ml44) other).handshakeOther = 650 ∧
    (base.addAuth (direct .ml44).authBytes).shortfall path = 276 ∧
    (Sig.all.filter fun s => (quic s).isSome) = [.fn512,.fn1024] ∧
    Bridge.attempt (direct .ml44) (Auth.direct .ml44) other path client
      [group,.secP256r1MLKEM768] group = some (Auth.direct .ml44).profile := by
  decide +kernel

/-- The key and two signatures fit when the fixed reservation omits
the entire authentication exchange. Restoring the DER and TLS fields
reverses the result under this same QUIC budget. -/
theorem overhead_matters :
    let g := Hybrid.secP384r1MLKEM1024
    let x := other.offered [g] g
    let a := Auth.direct .fn1024
    x.authBudget path = some 4532 ∧ a.bytes = 4353 ∧ (direct .fn1024).authBytes = 4691 ∧
    (x.addAuth a.bytes).fits path = true ∧
    (x.addAuth (direct .fn1024).authBytes).fits path = false ∧
    Bridge.attempt (direct .fn1024) a other path client [g] g = none := by decide +kernel

/-- Binary field lengths are unchanged by this single TLS extension,
yet one more payload byte can exhaust the QUIC allowance. -/
theorem quic_extension_iff (n : ℕ) :
    Bridge.attempt (withExtension .fn1024 n) (Auth.direct .fn1024)
      other path client [group] group = some (Auth.direct .fn1024).profile ↔ n ≤ 1033 := by
  let c := withExtension .fn1024 n
  have budget : (other.offered [group] group).authBudget path = some 5728 := flight.2.1
  have same : c.profile .hybrid = (Auth.direct .fn1024).profile := rfl
  have admissible : c.Encodable ↔ n ≤ 65531 := by
    have front : c.listBytes = 3395 + (4 + n) := by
      simp [c,withExtension,subject,Chain.listBytes,Chain.wire,Chain.entries,Chain.issue,
        Entry.bytes,Entry.certData,Entry.tbs,Entry.extensions]
      rfl
    rw [Chain.encodable_iff,front]
    simp [c,withExtension,Chain.wire,Chain.entries,Chain.issue,Entry.extensions,u16]
    omega
  have size : c.authBytes = 4691 + 4 + n := extension_size .fn1024 n
  rw [Bridge.attempt_iff,budget]
  simp only [Option.some.injEq,exists_eq_left']
  have setup : Bridge.Represents c (Auth.direct .fn1024) ∧ [group].Nodup ∧
      group ∈ [group] ∧ Group.hybrid ∈ client.client.shares :=
    ⟨⟨rfl,rfl,rfl⟩,by decide,by decide,by decide⟩
  rw [and_iff_right setup.1,and_iff_right setup.2.1,and_iff_right setup.2.2.1,
    and_iff_right setup.2.2.2,← same,Offer.attempt_iff client c,admissible,size,same]
  have schemes : client.schemes c = true := by rfl
  have run : client.client.run strict [(Auth.direct .fn1024).profile] =
      some (Auth.direct .fn1024).profile := by decide
  rw [and_iff_right schemes,and_iff_left run]
  omega

end NetworkPQC.TLS.Algorithms.Scenario
