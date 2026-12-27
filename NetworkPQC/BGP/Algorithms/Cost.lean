import NetworkPQC.PQC.Signature
import NetworkPQC.BGP.Waves
import NetworkPQC.BGP.Profiles

/-!
# BGPsec capacity when the algorithm changes

One IPv4 /24 per UPDATE, one signature per path segment per block.
The two blocks are complete. A route already using the requested
profile keeps its one block in all four policy states. Other fields
and signer readiness stay fixed throughout the comparison.
-/

namespace NetworkPQC.BGP.Algorithms

open PQC Migration

def initial : Option Sig → ℕ
  | none => 72
  | some a => a.bytes

structure Work where
  source : ASN
  receiver : ASN
  hops : ℕ
  extra : ℕ
  extended : Bool
  dual : Bool
  previous : Option Sig := none
  deriving Repr

namespace Work

def other (w : Work) := Profiles.v4 + w.extra
def single (w : Work) (size : ℕ) := forecast w.other [size] w.hops
def paired (w : Work) (a : Sig) := forecast w.other [initial w.previous,a.bytes] w.hops

/-- Bytes needed to serve both endpoints at once, ignoring whether
the local policy allows a two-block advertisement. -/
def overlap (w : Work) (a : Sig) :=
  if w.previous = some a then w.single a.bytes else w.paired a

def entry (w : Work) (a : Sig) : Test ASN :=
  let fits := decide (w.single a.bytes ≤ limit w.extended)
  if w.previous = some a then ⟨w.source,w.receiver,fits,fits,fits,fits⟩
  else Waves.sized w.source w.receiver w.other w.hops
    (initial w.previous) a.bytes w.extended w.dual

variable {w : Work} {a b : Sig}

theorem single_bytes (w : Work) (s : ℕ) :
    w.single s = 52 + w.extra + w.hops * (28 + s) := by
  simp only [single,other,Profiles.overhead_v4,forecast,fixedBytes,perHop,
    List.length_cons,List.length_nil,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,Nat.add_zero]
  rw [show 6 + (22 + s) = 28 + s by omega]
  omega

theorem paired_bytes (w : Work) (a : Sig) :
    w.paired a = 55 + w.extra + w.hops * (50 + initial w.previous + a.bytes) := by
  simp only [paired,other,Profiles.overhead_v4,forecast,fixedBytes,perHop,
    List.length_cons,List.length_nil,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,Nat.add_zero]
  rw [show 6 + (22 + initial w.previous + (22 + a.bytes)) =
    50 + initial w.previous + a.bytes by omega]
  omega

theorem single_mono {s t : ℕ} (le : s ≤ t) : w.single s ≤ w.single t := by
  rw [single_bytes,single_bytes]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left le _)) _

theorem paired_mono (le : a.bytes ≤ b.bytes) : w.paired a ≤ w.paired b := by
  rw [paired_bytes,paired_bytes]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left le _)) _

theorem single_le_pair : w.single a.bytes ≤ w.paired a := by
  rw [paired_bytes,single_bytes]
  exact Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ (by omega))

theorem left (w : Work) (a : Sig) : (w.entry a).left = w.source := by
  unfold entry
  split <;> rfl

theorem right (w : Work) (a : Sig) : (w.entry a).right = w.receiver := by
  unfold entry
  split <;> rfl

theorem before_iff : (w.entry a).before = true ↔
    w.single (initial w.previous) ≤ limit w.extended := by
  unfold entry
  split
  · rename_i eq
    rw [eq]
    exact decide_eq_true_iff
  · exact decide_eq_true_iff

theorem after_iff : (w.entry a).after = true ↔ w.single a.bytes ≤ limit w.extended := by
  unfold entry
  split <;> exact decide_eq_true_iff

theorem bridge_iff : (w.entry a).leftOnly = true ↔
    (w.previous = some a ∨ w.dual = true) ∧ w.overlap a ≤ limit w.extended := by
  by_cases eq : w.previous = some a <;> simp [entry,Waves.sized,overlap,paired,eq]

theorem symmetric (w : Work) (a : Sig) : (w.entry a).rightOnly = (w.entry a).leftOnly := by
  unfold entry
  split <;> rfl

/-- The exclusion is important. If b is already deployed, keeping b
needs a single block even if a different target a has a shorter signature. -/
theorem bridge_mono (le : a.bytes ≤ b.bytes) (change : w.previous ≠ some b)
    (ok : (w.entry b).leftOnly = true) : (w.entry a).leftOnly = true := by
  rw [bridge_iff,overlap,ite_eq_right change] at ok
  apply bridge_iff.mpr
  refine ⟨Or.inr (ok.1.resolve_left change),?_⟩
  have h := (paired_mono le).trans ok.2
  unfold overlap
  split
  · exact single_le_pair.trans h
  · exact h

theorem check_mono (le : a.bytes ≤ b.bytes) (change : w.previous ≠ some b)
    (D : Finset ASN) (ok : (w.entry b).check D = true) : (w.entry a).check D = true := by
  simp only [Test.check,Test.eval,left,right,symmetric] at ok ⊢
  cases hl : decide (w.source ∈ D) <;> cases hr : decide (w.receiver ∈ D) <;>
    simp only [hl,hr,Bool.false_eq_true,ite_false,ite_true,before_iff] at ok ⊢
  · exact ok
  · exact bridge_mono le change ok
  · exact bridge_mono le change ok
  · exact after_iff.mpr ((single_mono le).trans (after_iff.mp ok))

end Work

theorem slh_table (h : SLHHash) :
    SLHSet.all.map (fun p => Profiles.row (Sig.slh h p).bytes) =
      [[0,0,8,8],[0,0,3,3],[0,0,4,4],[0,0,1,1],[0,0,2,2],[0,0,1,1]] := by
  cases h <;> decide +kernel

theorem padded_table :
    Profiles.row Sig.fn512.bytes = [5,5,94,83] ∧
    Profiles.row Sig.fn1024.bytes = [3,2,50,46] := by decide

end NetworkPQC.BGP.Algorithms
