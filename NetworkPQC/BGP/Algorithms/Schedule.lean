import NetworkPQC.BGP.Algorithms.Cost
import NetworkPQC.Migration.Budget

/-!
# What is preserved when changing BGPsec signature profiles?

Fix all link policies, the non-crypto constraints and the available
signers. A shorter signature cannot force a larger migration wave if
the longer target really was a change on every affected link.
-/

namespace NetworkPQC.BGP.Algorithms

open PQC Migration

structure Scenario where
  feeds : List Work
  checks : List (Test ASN)
  nodes : Finset ASN
  targets : Finset ASN
  frozen : Finset ASN
  maxEarly : ℕ
  maxBatch : ℕ

namespace Scenario

def tests (s : Scenario) (a : Sig) := s.feeds.map (·.entry a) ++ s.checks

def width (s : Scenario) (a : Sig) := minimum s.nodes (needs (s.tests a))

def early (s : Scenario) (a : Sig) := required s.nodes (needs (s.tests a)) s.targets

def Valid (s : Scenario) :=
  (∀ w ∈ s.feeds, w.source ∈ s.nodes ∧ w.receiver ∈ s.nodes) ∧
    Scoped s.checks s.nodes ∧ s.targets ⊆ s.nodes

def Feasible (s : Scenario) (a : Sig) (expose : Bool) :=
  if expose then
    InterleavedCheckpoint s.nodes s.targets s.frozen (s.tests a) s.maxEarly s.maxBatch
  else Checkpoint s.nodes s.targets s.frozen (s.tests a) s.maxEarly s.maxBatch

/-- An executable criterion. The CLI uses a checked certificate to
avoid constructing all transitive closures independently. -/
def fits (s : Scenario) (a : Sig) (expose : Bool) : Bool :=
  decide (endpoints (s.tests a) = true ∧ s.width a ≤ s.maxBatch ∧
    Disjoint (s.early a) s.frozen ∧ (s.early a).card ≤ s.maxEarly ∧
    (expose = true → s.width a ≤ 1))

variable {s : Scenario} {a b : Sig} {expose : Bool}

theorem Valid.scope (ok : s.Valid) (a : Sig) : Scoped (s.tests a) s.nodes := by
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
    rw [Work.left,Work.right]
    exact ok.1 w hw
  · exact ok.2.1 t h

theorem fits_iff (ok : s.Valid) : s.fits a expose = true ↔ s.Feasible a expose := by
  rw [fits,decide_eq_true_iff]
  cases expose <;>
    simp [Feasible,interleaved_checkpoint_iff (ok.scope a) ok.2.2,
      checkpoint_iff (ok.scope a) ok.2.2,width,early,and_assoc]

/-- Same-size but different names remain distinct. The exception
for an unchanged link is a condition on identity, not length. -/
def Shrinks (s : Scenario) (a b : Sig) :=
  a.bytes ≤ b.bytes ∧ ∀ w ∈ s.feeds, w.previous ≠ some b

theorem Shrinks.preserve (sh : s.Shrinks a b) {D : Finset ASN}
    (ok : accepts (s.tests b) D = true) : accepts (s.tests a) D = true := by
  simp only [tests,accepts,List.all_eq_true,List.forall_mem_append,List.forall_mem_map] at ok ⊢
  exact ⟨fun w hw => Work.check_mono sh.1 (sh.2 w hw) D (ok.1 w hw),ok.2⟩

theorem Shrinks.scheduled (sh : s.Shrinks a b) {time : ASN → ℕ}
    (ok : Atomic (s.tests b) s.nodes time) : Atomic (s.tests a) s.nodes time :=
  fun n => sh.preserve (ok n)

theorem Shrinks.interleaved (sh : s.Shrinks a b) {time : ASN → ℕ}
    (ok : Interleaved (s.tests b) s.nodes time) : Interleaved (s.tests a) s.nodes time :=
  fun n X hX => sh.preserve (ok n X hX)

theorem Shrinks.feasible (sh : s.Shrinks a b) (ok : s.Feasible b expose) :
    s.Feasible a expose := by
  cases expose
  · obtain ⟨time,n,atB,rest⟩ := ok
    exact ⟨time,n,sh.scheduled atB,rest⟩
  · obtain ⟨time,n,atB,rest⟩ := ok
    exact ⟨time,n,sh.interleaved atB,rest⟩

/-- Comparing minima is meaningful only for feasible endpoints.
The early cohort shrinks by inclusion, not just in cardinality. -/
theorem Shrinks.optima (sh : s.Shrinks a b) (ok : s.Valid)
    (works : endpoints (s.tests b) = true) :
    endpoints (s.tests a) = true ∧ s.width a ≤ s.width b ∧ s.early a ⊆ s.early b := by
  obtain ⟨_,atB,bound⟩ := (atomic_minimum (ok.scope b) (k := s.width b)).mpr ⟨works,le_rfl⟩
  have both := (atomic_minimum (ok.scope a)).mp ⟨_,sh.scheduled atB,bound⟩
  have larger := required_spec (ok.scope b).internal ok.2.2
  have closed := (accepts_iff both.1).mp (sh.preserve ((accepts_iff works).mpr larger.2.2.1))
  exact ⟨both.1,both.2,(required_spec (ok.scope a).internal ok.2.2).2.2.2 _ larger.1 closed⟩

end Scenario

end NetworkPQC.BGP.Algorithms
