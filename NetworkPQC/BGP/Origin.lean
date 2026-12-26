import NetworkPQC.Core.Policy

/-!
# Origin validation at a unicast eBGP ingress

Addresses are canonical sequences of significant bits in network order.
There are no unused padding bits in this representation. The AFI is part
of the prefix, including for the two different default routes.
-/

namespace NetworkPQC.BGP

abbrev ASN := Nat
abbrev SKI := BitVec 160

def validAS (n : ASN) : Bool := decide (0 < n ∧ n < 2 ^ 32)

inductive AFI where
  | ipv4
  | ipv6
  deriving DecidableEq, Repr, Inhabited

def AFI.width : AFI → Nat
  | .ipv4 => 32
  | .ipv6 => 128

structure Prefix where
  afi : AFI
  bits : List Bool
  deriving DecidableEq, Repr, Inhabited

def Prefix.wellFormed (n : Prefix) : Bool := decide (n.bits.length ≤ n.afi.width)

/-- An already validated ROA payload. AS0 VRPs can cover but cannot match. -/
structure VRP where
  net : Prefix
  maxLen : Nat
  origin : ASN
  deriving DecidableEq, Repr

namespace VRP

def Covers (v : VRP) (n : Prefix) : Prop :=
  v.net.afi = n.afi ∧ ∃ rest, n.bits = v.net.bits ++ rest

def Matches (v : VRP) (n : Prefix) (a : ASN) : Prop :=
  v.Covers n ∧ n.bits.length ≤ v.maxLen ∧ v.maxLen ≤ n.afi.width ∧
    v.origin = a ∧ 0 < a ∧ a < 2 ^ 32

def covers (v : VRP) (n : Prefix) : Bool :=
  decide (v.net.afi = n.afi) && v.net.bits.isPrefixOf n.bits

def matchesRoute (v : VRP) (n : Prefix) (a : ASN) : Bool :=
  v.covers n && decide (n.bits.length ≤ v.maxLen) &&
    decide (v.maxLen ≤ n.afi.width) && decide (v.origin = a) && validAS a

@[simp] theorem covers_iff (v : VRP) (n : Prefix) : v.covers n = true ↔ v.Covers n := by
  simp only [covers, Covers, Bool.and_eq_true, decide_eq_true_eq, List.isPrefixOf_iff_prefix, List.IsPrefix]
  simp only [eq_comm]

@[simp] theorem matches_iff (v : VRP) (n : Prefix) (a : ASN) :
    v.matchesRoute n a = true ↔ v.Matches n a := by
  simp [matchesRoute, Matches, validAS, and_assoc]

end VRP

inductive OriginState where
  | notFound
  | invalid
  | valid
  deriving DecidableEq, Repr

/-- RFC 6811 §2. Any matching VRP suffices even in overlapping sets. -/
def rov (vs : List VRP) (n : Prefix) (a : ASN) : OriginState :=
  if vs.any (·.matchesRoute n a) then .valid
  else if vs.any (·.covers n) then .invalid
  else .notFound

theorem rov_valid_iff {vs : List VRP} {n : Prefix} {a : ASN} :
    rov vs n a = .valid ↔ ∃ v ∈ vs, v.Matches n a := by
  unfold rov
  split <;> (try split) <;> simp_all

theorem rov_invalid_iff {vs : List VRP} {n : Prefix} {a : ASN} :
    rov vs n a = .invalid ↔ (∃ v ∈ vs, v.Covers n) ∧ ¬ ∃ v ∈ vs, v.Matches n a := by
  unfold rov
  split <;> (try split) <;> simp_all

theorem rov_notFound_iff {vs : List VRP} {n : Prefix} {a : ASN} :
    rov vs n a = .notFound ↔ ¬ ∃ v ∈ vs, v.Covers n := by
  have h : (∃ v ∈ vs, v.Matches n a) → ∃ v ∈ vs, v.Covers n := by
    rintro ⟨v, hv, h⟩
    exact ⟨v, hv, h.1⟩
  unfold rov
  split
  · rename_i hyes
    have hc := h (by simpa using hyes)
    simp [hc]
  · split <;> simp_all

theorem no_as_zero (vs : List VRP) (n : Prefix) : rov vs n 0 ≠ .valid := by
  simp [rov_valid_iff, VRP.Matches]

/-- A validated router certificate projected to the fields needed by RFC 8205.
A key lookup is scoped by lane, AS number and key identifier together. -/
structure Binding (PK : Type) where
  asn : ASN
  ski : SKI
  key : PK
  deriving Repr, DecidableEq

/-- One independently validated view. The certificate-signing algorithm and
the subject key algorithm need not be the same. -/
structure View (PK : Type) where
  ready : Bool
  vrps : List VRP
  keys : List (Binding PK)
  deriving Repr

abbrev Snapshot (PK : Type) := Lane → View PK

end NetworkPQC.BGP
