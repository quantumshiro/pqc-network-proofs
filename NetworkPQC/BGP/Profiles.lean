import NetworkPQC.BGP.Capacity
import LatticeCrypto.MLDSA.Params

/-!
# Example size profiles

Use VCVio's FIPS 204 parameters directly. These are hypothetical BGPsec
suites, not allocations. 72 is an explicit classical budgeting scenario,
not a claim that each ECDSA signature has the same DER size.
-/

namespace NetworkPQC.BGP.Profiles

def ml44 := MLDSA.mldsa44.signatureBytes
def ml65 := MLDSA.mldsa65.signatureBytes
def ml87 := MLDSA.mldsa87.signatureBytes

theorem table2 : ml44 = 2420 ∧ ml65 = 3309 ∧ ml87 = 4627 := by decide

/-- Minimal modeled IPv4 /24 message, without any additional attributes. -/
def v4 : Nat := overhead ⟨.ipv4, List.replicate 24 false⟩ 0

theorem overhead_v4 : v4 = 47 := by decide

def widths (both : Bool) (pq : Nat) : List Nat :=
  if both then [72, pq] else [pq]

def row (pq : Nat) : List Nat :=
  [capacity false v4 [pq], capacity false v4 [72, pq],
   capacity true v4 [pq], capacity true v4 [72, pq]]

theorem capacity_table :
    row ml44 = [1, 1, 26, 25] ∧ row ml65 = [1, 1, 19, 19] ∧
    row ml87 = [0, 0, 14, 13] := by decide

theorem example_sizes :
    forecast v4 [ml44] 2 = 4948 ∧ forecast v4 [72, ml44] 2 = 5139 ∧
    forecast v4 [ml44] 26 = 63700 ∧ forecast v4 [72, ml44] 26 = 66147 := by decide

/-- Sharp universal ceilings for the modeled one-prefix profile. Extra
attributes and the classical block can only reduce these ceilings. -/
theorem ml44_bound {S PK : Type} {c : Crypto PK S} {p : Phase} {db : Snapshot PK}
    {s : Session} {u : Update S} (ha : admit c p db s u = true)
    (hp : p ≠ .legacy) (lo : WidthFloor c .pq ml44) :
    u.path.length ≤ if s.extended then 26 else 1 := by
  have h := pq_length_bound ha hp ml44 lo
  have e : capacity s.extended 44 [ml44] = if s.extended then 26 else 1 := by
    cases s.extended <;> decide
  exact e ▸ h

theorem ml87_requires_extended {S PK : Type} {c : Crypto PK S} {p : Phase}
    {db : Snapshot PK} {s : Session} {u : Update S} (ha : admit c p db s u = true)
    (hp : p ≠ .legacy) (lo : WidthFloor c .pq ml87) : s.extended = true := by
  have h := pq_length_bound ha hp ml87 lo
  have hpos := List.length_pos_iff.mpr (admit_iff.mp ha).2.1.nonempty
  by_contra hno
  rw [Bool.eq_false_iff.mpr hno, show capacity false 44 [ml87] = 0 by decide] at h
  omega

/-- An illustrative dual deployment can be less available than either
single deployment on the same session. -/
theorem transition_gap :
    forecast v4 [72] 26 ≤ limit true ∧ forecast v4 [ml44] 26 ≤ limit true ∧
      limit true < forecast v4 [72, ml44] 26 := by decide

end NetworkPQC.BGP.Profiles
