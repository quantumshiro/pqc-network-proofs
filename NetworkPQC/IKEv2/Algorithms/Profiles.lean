module

public import NetworkPQC.IKEv2.Algorithms.Fragmentation

@[expose] public section

/-!
# Directional KE sizes for IKEv2

ML-KEM: draft-ietf-ipsecme-ikev2-mlkem-09, Table 1.
HQC: draft-reddy-ipsecme-ikev2-hqc-00, Table 2 (experimental).
The six profiles specify sizes. Trust and peer support are separate inputs.
-/

namespace NetworkPQC.IKEv2.Algorithms

inductive Direction where
  | request | response
  deriving Repr, DecidableEq

inductive KEM where
  | ml512 | ml768 | ml1024 | hqc1 | hqc3 | hqc5
  deriving Repr, DecidableEq

namespace KEM

def all : List KEM := [.ml512,.ml768,.ml1024,.hqc1,.hqc3,.hqc5]

/-- Normalized labels. HQC names have no wire assignment in this draft.
Use labels outside the 16-bit Transform ID space to make this explicit. -/
def method : KEM → Method
  | .ml512 => 35 | .ml768 => 36 | .ml1024 => 37
  | .hqc1 => 65536 | .hqc3 => 65537 | .hqc5 => 65538

def lookup (m : Method) : Option KEM := all.find? (fun k => m == k.method)

theorem lookup_iff {m : Method} {k : KEM} : lookup m = some k ↔ m = k.method := by
  constructor
  · exact fun h => eq_of_beq (List.find?_some (p := fun k : KEM => m == k.method) h)
  · rintro rfl
    cases k <;> decide

def ml : KEM → Bool
  | .ml512 | .ml768 | .ml1024 => true
  | _ => false

/-- Key exchange data only, in initiator/responder order. -/
def data : KEM → Nat × Nat
  | .ml512 => (800,768)
  | .ml768 => (1184,1088)
  | .ml1024 => (1568,1568)
  | .hqc1 => (2241,4433)
  | .hqc3 => (4514,8978)
  | .hqc5 => (7237,14421)

/-- One KE payload including its 8-byte header. -/
def ke (k : KEM) : Direction → Nat
  | .request => 8 + k.data.1
  | .response => 8 + k.data.2

theorem positive (k : KEM) (d : Direction) : 0 < k.ke d := by
  cases d <;> simp [ke] <;> omega

theorem lengths :
    (all.map fun k => (k.ke .request, k.ke .response)) =
      [(808,776),(1192,1096),(1576,1576),(2249,4441),(4522,8986),(7245,14429)] := by
  decide

/-- Size ordering only. This is not a security ordering. -/
theorem ordered : all.Pairwise (fun k l =>
    k.ke .request < l.ke .request ∧ k.ke .response < l.ke .response) := by decide

end KEM

/-- The local policy can choose which methods count as PQ. Unrecognized
labels including the classical first method do not count. -/
def classify (trusted : KEM → Bool) (m : Method) : Bool := (KEM.lookup m).any trusted

/-- Local UDP profile. Allow Curve25519 (RFC 8031 §3.1) or ML-KEM as
the first KE. Restrict the experimental HQC profiles to ADDKE. -/
def initialKE (d : Direction) (m : Method) : Option Nat :=
  if m == 31 then some 40 else
    (KEM.lookup m).bind fun k => if k.ml then some (k.ke d) else none

/-- Supply the budget at INIT separately in case encapsulation changes.
`initOther` excludes the fixed IKE header and KE, but includes the SA,
nonces, every Notify and any other payload. `authBody` includes every
inner payload of the single IKE_AUTH message in this direction. -/
structure Leg where
  initBudget : Nat
  initOther : Nat
  path : Path
  authBody : Nat
  deriving Repr, DecidableEq

structure Transport where
  request : Leg
  response : Leg
  initiatorFrag : Bool
  responderFrag : Bool
  deriving Repr, DecidableEq

namespace Transport

def both (t : Transport) : Bool := t.initiatorFrag && t.responderFrag

/-- Only the additional exchange, in isolation from INIT and AUTH. -/
def Carries (t : Transport) (k : KEM) : Prop :=
  t.request.path.Fits t.both (k.ke .request) ∧
  t.response.path.Fits t.both (k.ke .response)

instance (t : Transport) (k : KEM) : Decidable (t.Carries k) := by
  unfold Carries
  infer_instance

def packets (t : Transport) (k : KEM) : Option Nat × Option Nat :=
  (t.request.path.packets t.both (k.ke .request),
   t.response.path.packets t.both (k.ke .response))

/-- Smallest IKE byte budgets per direction, subject to inner limits. -/
def thresholds (t : Transport) (k : KEM) : Nat × Nat :=
  (t.request.path.threshold t.both (k.ke .request),
   t.response.path.threshold t.both (k.ke .response))

variable {t : Transport} {k l : KEM}

theorem carries_iff : t.Carries k ↔
    k.ke .request ≤ t.request.path.innerLimit ∧
    (t.thresholds k).1 ≤ t.request.path.budget ∧
    k.ke .response ≤ t.response.path.innerLimit ∧
    (t.thresholds k).2 ≤ t.response.path.budget := by
  simp only [Carries, thresholds, Path.threshold_iff (KEM.positive _ _), and_assoc]

/-- With one missing notification the SK bound applies in both directions. -/
theorem no_fragmentation (off : t.initiatorFrag = false ∨ t.responderFrag = false) :
    t.Carries k ↔
      k.ke .request ≤ t.request.path.innerLimit ∧
      sk + k.ke .request ≤ t.request.path.budget ∧
      k.ke .response ≤ t.response.path.innerLimit ∧
      sk + k.ke .response ≤ t.response.path.budget := by
  have h : t.both = false := by rcases off with h | h <;> simp [both, h]
  rw [carries_iff]
  simp [thresholds, h, Path.threshold, Path.slots]

/-- Under fixed path and receiver budgets, reducing both KE sizes
preserves ADDKE feasibility. This does not assert policy acceptance. -/
theorem smaller (ok : t.Carries l) (req : k.ke .request ≤ l.ke .request)
    (res : k.ke .response ≤ l.ke .response) : t.Carries k :=
  ⟨⟨k.positive _, Nat.le_trans req ok.1.2⟩, ⟨k.positive _, Nat.le_trans res ok.2.2⟩⟩

end Transport
end NetworkPQC.IKEv2.Algorithms
