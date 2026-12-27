module

public import NetworkPQC.TLS.Algorithms.Certificate

@[expose] public section

/-!
# TLS Certificate and CertificateVerify length fields

Use uncompressed X.509 certificates for server authentication with
empty certificate_request_context. Count handshake messages before
record or QUIC framing. Signature lengths come from the leaf key.
-/

namespace NetworkPQC.TLS.Algorithms

def u16 : ℕ := 65535
def u24 : ℕ := 16777215

private theorem part_le {α : Type} {xs : List α} {x : α} (f : α → ℕ) (mem : x ∈ xs) :
    f x ≤ (xs.map f).sum := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp mem with rfl | m
    · exact Nat.le_add_right ..
    · exact Nat.le_trans (ih m) (Nat.le_add_left ..)

namespace Chain

variable (c : Chain)

def listBytes := (c.wire.map Entry.bytes).sum
def certificateBody := 1 + 3 + c.listBytes
def verifyBody := 2 + 2 + c.leaf.scheme.signature
def certificate := 4 + c.certificateBody
def certificateVerify := 4 + c.verifyBody
def authBytes := c.certificate + c.certificateVerify

def rawBytes := (c.entries.map Entry.raw).sum + c.leaf.scheme.signature

theorem raw_exact :
    c.rawBytes = c.anchor.signature +
      (c.middle.map fun x => x.scheme.key + x.scheme.signature).sum +
      c.leaf.scheme.key + c.leaf.scheme.signature := by
  rw [rawBytes,entries,raw_sum]

theorem auth_exact : c.authBytes = 16 + c.listBytes + c.leaf.scheme.signature := by
  unfold authBytes certificate certificateBody certificateVerify verifyBody
  omega

/-- All transmitted DER and TLS framing that is absent from raw field
estimates. This quantity may change when the selected algorithms change. -/
def overhead := c.authBytes - c.rawBytes

theorem raw_le : c.rawBytes ≤ c.authBytes := by
  have cost (es : List Entry) : (es.map Entry.raw).sum ≤ (es.map Entry.bytes).sum := by
    induction es with
    | nil => simp
    | cons e es ih => exact Nat.add_le_add e.raw_le ih
  rw [rawBytes,auth_exact,listBytes,wire,List.map_reverse,List.sum_reverse]
  have := cost c.entries
  omega

theorem decomposition : c.authBytes = c.overhead + c.rawBytes :=
  (Nat.sub_add_cancel c.raw_le).symm

/-- Check the nested byte-vector lengths and each enclosing Handshake
body separately. The server always supplies a nonempty list. -/
def Encodable : Prop :=
  c.wire ≠ [] ∧
  (∀ e ∈ c.wire, 0 < e.certData ∧ e.certData ≤ u24 ∧ e.extensions ≤ u16 ∧
    ∀ n ∈ e.subject.extensions, n ≤ u16) ∧
  c.listBytes ≤ u24 ∧ c.certificateBody ≤ u24 ∧
  c.leaf.scheme.signature ≤ u16 ∧ c.verifyBody ≤ u24

/-- A server Certificate has four body octets outside certificate_list,
even with no request context. The list cannot occupy all 2^24-1 bytes. -/
theorem encodable_iff :
    c.Encodable ↔ c.listBytes ≤ 16777211 ∧ ∀ e ∈ c.wire, e.extensions ≤ u16 := by
  constructor
  · rintro ⟨_,valid,_,body,_,_⟩
    unfold certificateBody u24 at body
    exact ⟨by omega,fun e mem => (valid e mem).2.2.1⟩
  · rintro ⟨size,ext⟩
    have bound := c.leaf.scheme.signature_size
    refine ⟨?_,?_,by unfold u24; omega,by unfold certificateBody u24; omega,
      bound.2,by unfold verifyBody u24; omega⟩
    · intro empty
      have listed := c.wire_subjects
      rw [empty] at listed
      contradiction
    · intro e mem
      have limit := ext e mem
      refine ⟨e.positive,?_,limit,?_⟩
      · have part : e.bytes ≤ c.listBytes := part_le Entry.bytes mem
        unfold Entry.bytes at part
        unfold u24
        omega
      · intro n present
        have part : 4 + n ≤ e.extensions := part_le (fun k => 4 + k) present
        omega

def valid := decide (c.listBytes ≤ 16777211) && c.wire.all (fun e => decide (e.extensions ≤ u16))

theorem valid_iff : c.valid = true ↔ c.Encodable := by
  simp [valid,encodable_iff]

def fits (budget : ℕ) := c.valid && decide (c.authBytes ≤ budget)

theorem fits_iff (budget : ℕ) :
    c.fits budget = true ↔ c.Encodable ∧ c.authBytes ≤ budget := by
  simp only [fits,Bool.and_eq_true,valid_iff,decide_eq_true_eq]

/-- Equal-sized transmitted subjects using the same issuer and leaf
profile. Different certificate contents can have this same layout. -/
def uniform (x : Subject) (n : ℕ) : Chain := ⟨x.scheme,List.replicate n x,x⟩

theorem uniform_wire (x : Subject) (n : ℕ) :
    (uniform x n).wire = List.replicate (n+1) (Entry.mk x.scheme x) := by
  have eq : issue x.scheme (List.replicate n x) x =
      List.replicate (n+1) (Entry.mk x.scheme x) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ,List.replicate_succ (n := n+1),issue,ih]
  simp [wire,entries,uniform,eq]

theorem uniform_size (x : Subject) (n : ℕ) :
    (uniform x n).listBytes = (n+1) * (Entry.mk x.scheme x).bytes := by
  simp [listBytes,uniform_wire,List.sum_replicate]

/-- Exact ceiling on the number of transmitted certificates for a
homogeneous layout. n counts intermediates, the leaf is additional. -/
theorem uniform_limit_iff (x : Subject) (n budget : ℕ) :
    let e : Entry := ⟨x.scheme,x⟩
    (uniform x n).fits budget = true ↔
      e.extensions ≤ u16 ∧ 16 + x.scheme.signature ≤ budget ∧
      n + 1 ≤ min 16777211 (budget - (16 + x.scheme.signature)) / e.bytes := by
  intro e
  have pos : 0 < e.bytes := by unfold Entry.bytes; omega
  rw [fits_iff,encodable_iff,auth_exact,uniform_size,uniform_wire,Nat.le_div_iff_mul_le pos]
  have same : (∀ a ∈ List.replicate (n+1) e, a.extensions ≤ u16) ↔ e.extensions ≤ u16 := by
    simp
  rw [same]
  change ((_ * e.bytes ≤ _ ∧ _) ∧ 16 + _ * e.bytes + x.scheme.signature ≤ _) ↔ _
  omega

end Chain

end NetworkPQC.TLS.Algorithms
