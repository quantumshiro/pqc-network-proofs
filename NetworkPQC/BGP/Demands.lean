import NetworkPQC.BGP.Placement
import NetworkPQC.Threshold.Backup

/-! A shared AS rollout for multiple receiving ASes and prefixes. -/

namespace NetworkPQC.BGP.Placement

open Export Deployment Threshold Threshold.Topology

variable {PK S : Type}

structure Demand (PK S : Type) where
  receiver : ASN
  net : Prefix
  emit : Phase
  verifier : Crypto PK S
  links : Links PK
  sign : Signer S
  permanent : Finset ASN
  paths : List Path

namespace Demand

def options (d : Demand PK S) : Family ASN :=
  candidates d.verifier d.links d.sign d.emit d.net d.receiver d.permanent d.paths

def delivered (d : Demand PK S) (D : Finset ASN) : Bool :=
  service d.verifier d.links d.sign d.emit d.net d.receiver d.permanent d.paths D

def safe (d : Demand PK S) (w : World PK S) (D : Finset ASN) : Prop :=
  SafeService w d.verifier d.links d.sign d.emit d.net d.receiver d.permanent d.paths D

variable {ds : List (Demand PK S)} {D U : Finset ASN} {m t : Nat} {w : World PK S}

theorem all_iff :
    (∀ d ∈ ds, d.delivered D = true) ↔ ∀ G ∈ ds.map options, Available G D := by
  simp only [List.forall_mem_map, delivered, service_iff, options]

/-- The same D is selected once and pays for the union of the chosen routes. -/
theorem planned_iff (sub : ∀ d ∈ ds, ∀ p ∈ d.options, p ⊆ U) (hm : m ≤ U.card) :
    (∃ D ⊆ U, D.card ≤ m ∧ ∀ d ∈ ds, d.delivered D = true) ↔
      least U.card (plans (ds.map options)) ≤ m := by
  simp only [all_iff]
  exact planned_all_iff (by simpa only [List.forall_mem_map] using sub) hm

theorem safe_all_iff (disc : Disciplined w .pq)
    (record : ∀ d ∈ ds, Records w d.sign)
    (trust : ∀ d ∈ ds, ∀ src, Faithful w .pq ((d.links src d.receiver).db .pq)) :
    (∀ d ∈ ds, d.safe w D) ↔ (∀ G ∈ ds.map options, Available G D) := by
  rw [← all_iff]
  exact forall_congr' fun d => forall_congr' fun hd => safe_service_iff disc (record d hd) (trust d hd)

/-- A single loss set affects all demands. Safety of each surviving
generated advertisement follows from that demand's own final session. -/
theorem robust_safe_iff (sub : ∀ d ∈ ds, ∀ p ∈ d.options, p ⊆ U)
    (disc : Disciplined w .pq)
    (record : ∀ d ∈ ds, Records w d.sign)
    (trust : ∀ d ∈ ds, ∀ src, Faithful w .pq ((d.links src d.receiver).db .pq))
    (ht : t ≤ U.card) :
    Robust U t (fun D => ∀ d ∈ ds, d.safe w D) ↔ t < minimumCut U (ds.map options) := by
  simp only [Robust, safe_all_iff disc record trust]
  apply all_robust_iff _ ht
  simpa only [List.forall_mem_map] using sub

/-- The operator picks a single rollout, before failures are known. -/
def reserve (t : Nat) (ds : List (Demand PK S)) : Option (Finset ASN) :=
  recommend (joint t (ds.map options))

/-- Minimality is across all possible deployments, even ones not tried
by the planner. The surviving route need not be fixed in advance. -/
theorem reserve_spec (sub : ∀ d ∈ ds, ∀ p ∈ d.options, p ⊆ U)
    (disc : Disciplined w .pq)
    (record : ∀ d ∈ ds, Records w d.sign)
    (trust : ∀ d ∈ ds, ∀ src, Faithful w .pq ((d.links src d.receiver).db .pq))
    (ok : reserve t ds = some D) :
    D ⊆ U ∧ Robust D t (fun live => ∀ d ∈ ds, d.safe w live) ∧
      ∀ A, Robust A t (fun live => ∀ d ∈ ds, d.safe w live) → D.card ≤ A.card := by
  simp only [Robust, safe_all_iff disc record trust]
  exact joint_recommend (by simpa only [List.forall_mem_map] using sub) ok

theorem reserve_none (disc : Disciplined w .pq)
    (record : ∀ d ∈ ds, Records w d.sign)
    (trust : ∀ d ∈ ds, ∀ src, Faithful w .pq ((d.links src d.receiver).db .pq)) :
    reserve t ds = none ↔ ¬∃ D, Robust D t (fun live => ∀ d ∈ ds, d.safe w live) := by
  simp only [reserve, joint_impossible, Robust, safe_all_iff disc record trust]

end Demand

end NetworkPQC.BGP.Placement
