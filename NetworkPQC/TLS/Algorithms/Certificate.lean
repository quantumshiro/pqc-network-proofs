module

public import NetworkPQC.TLS.Handshake
public import NetworkPQC.PQC.Signature
public import Mathlib.Algebra.BigOperators.Group.List.Basic

@[expose] public section

/-!
# TLS 1.3 X.509 paths with concrete signature profiles

A local trust anchor signs the first transmitted subject in validation
order. Each such subject signs the next certificate. The leaf signs
CertificateVerify. The TLS wire carries the certificates in reverse order
and omits the trust anchor. There is no claim of validation from sizes.
-/

namespace NetworkPQC.TLS.Algorithms

open PQC

inductive Scheme where
  | ed25519
  | pq (s : Sig)
  deriving DecidableEq, Repr

namespace Scheme

def lane : Scheme → Lane
  | .ed25519 => .classical
  | .pq _ => .pq

def key : Scheme → ℕ
  | .ed25519 => 32
  | .pq s => s.pkBytes

def signature : Scheme → ℕ
  | .ed25519 => 64
  | .pq s => s.bytes

/-- Full AlgorithmIdentifier with absent parameters. The FN-DSA rows
use a hypothetical OID of the same length as ML-DSA. -/
def identifier : Scheme → ℕ
  | .ed25519 => 7
  | .pq _ => 13

theorem pq_iff (s : Scheme) : s.lane = .pq ↔ ∃ p, s = .pq p := by
  cases s <;> simp [lane]

theorem signature_size (s : Scheme) : 0 < s.signature ∧ s.signature ≤ 65535 := by
  cases s with
  | ed25519 => decide
  | pq x =>
    have h := x.byte_bounds
    change 0 < x.bytes ∧ x.bytes ≤ 65535
    omega

end Scheme

namespace DER

/-- Length octets for definite DER lengths within the TLS certificate
bound. Lengths beyond the three-octet TLS limit fail the outer check. -/
def lengthBytes (n : ℕ) :=
  if n < 128 then 1 else if n < 256 then 2 else if n < 65536 then 3 else 4

/-- A one-octet tag, the length field, and the value. -/
def item (n : ℕ) := 1 + lengthBytes n + n

/-- Octet-aligned BIT STRING, including the unused-bit count octet. -/
def bits (n : ℕ) := item (1 + n)

def spki (subject : Scheme) := item (subject.identifier + bits subject.key)

theorem transitions :
    [127,128,255,256,65535,65536].map lengthBytes = [1,2,2,3,3,4] := by decide

end DER

/-- Fields is the encoded length of the remaining TBSCertificate fields.
Extensions holds the payload lengths of TLS CertificateEntry extensions,
separate from X.509 extensions already included in fields. -/
structure Subject where
  scheme : Scheme
  fields : ℕ
  extensions : List ℕ
  deriving DecidableEq, Repr

structure Entry where
  issuer : Scheme
  subject : Subject
  deriving DecidableEq, Repr

namespace Entry

variable (e : Entry)

/-- The issuer's identifier is present inside TBSCertificate and again
outside. SubjectPublicKeyInfo contains the subject's key and identifier. -/
def tbs := DER.item (e.subject.fields + e.issuer.identifier + DER.spki e.subject.scheme)
def certData := DER.item (e.tbs + e.issuer.identifier + DER.bits e.issuer.signature)
def extensions := (e.subject.extensions.map fun n => 4 + n).sum
def bytes := 3 + e.certData + 2 + e.extensions
def raw := e.subject.scheme.key + e.issuer.signature

theorem positive : 0 < e.certData := by unfold certData DER.item; omega

theorem raw_le : e.raw ≤ e.bytes := by
  unfold raw bytes certData tbs DER.spki DER.bits DER.item
  omega

end Entry

/-- The chain is nonempty by construction. A subject and its issuer may
use different algorithms. No self-signature of the anchor is transmitted. -/
structure Chain where
  anchor : Scheme
  middle : List Subject
  leaf : Subject
  deriving DecidableEq, Repr

namespace Chain

def issue : Scheme → List Subject → Subject → List Entry
  | issuer, [], leaf => [⟨issuer,leaf⟩]
  | issuer, x :: xs, leaf => ⟨issuer,x⟩ :: issue x.scheme xs leaf

variable (a : Scheme) (ms : List Subject) (leaf : Subject)

theorem issuers (a : Scheme) (ms : List Subject) (leaf : Subject) :
    (issue a ms leaf).map Entry.issuer = a :: ms.map Subject.scheme := by
  induction ms generalizing a with
  | nil => rfl
  | cons x xs ih => simp [issue,ih]

theorem subjects (a : Scheme) (ms : List Subject) (leaf : Subject) :
    (issue a ms leaf).map Entry.subject = ms ++ [leaf] := by
  induction ms generalizing a with
  | nil => rfl
  | cons x xs ih => simp [issue,ih]

theorem raw_sum :
    ((issue a ms leaf).map Entry.raw).sum =
      a.signature + (ms.map fun x => x.scheme.key + x.scheme.signature).sum + leaf.scheme.key := by
  induction ms generalizing a with
  | nil => simp [issue,Entry.raw]; omega
  | cons x xs ih =>
    simp only [issue,List.map_cons,List.sum_cons,ih]
    unfold Entry.raw
    dsimp
    omega

variable (c : Chain)

def entries := issue c.anchor c.middle c.leaf
def wire := c.entries.reverse
def signers := c.anchor :: c.middle.map Subject.scheme

theorem wire_subjects :
    c.wire.map Entry.subject = c.leaf :: c.middle.reverse := by
  rw [wire,List.map_reverse,entries,subjects]
  simp

theorem wire_issuers : (c.wire.map Entry.issuer).reverse = c.signers := by
  rw [wire,List.map_reverse,List.reverse_reverse,entries,issuers]
  rfl

def profile (g : Group) : Profile :=
  ⟨g,c.signers.map Scheme.lane,c.leaf.scheme.lane⟩

/-- Project only after checking the exact algorithms. The original
authentication proof follows the issuer path, then the leaf proof. -/
theorem authenticated_iff (g : Group) :
    (c.profile g).Authenticated ↔
      (∀ e ∈ c.wire, ∃ s, e.issuer = .pq s) ∧ (∃ s, c.leaf.scheme = .pq s) := by
  rw [Profile.authenticated_path_iff, profile, ← c.wire_issuers]
  simp [Scheme.pq_iff]

theorem protected_iff (g : Group) :
    (c.profile g).Protected ↔ g = .hybrid ∧
      (∀ e ∈ c.wire, ∃ s, e.issuer = .pq s) ∧ (∃ s, c.leaf.scheme = .pq s) := by
  rw [Profile.Protected,Profile.confidential_iff,authenticated_iff]
  exact and_congr ⟨of_decide_eq_true,decide_eq_true⟩ Iff.rfl

end Chain

end NetworkPQC.TLS.Algorithms
