import NetworkPQC.Examples.Nonvacuity
import NetworkPQC.Examples.Thresholds

/-!
# One complete, finite deployment with independent journals

The issuer signs three products under distinct serials. The signing
service handles only the two approved PQ messages. We exhibit the
policy change, actual selection, authorization derivation and path
provenance. These proof fixtures use symbolic signatures, independently
of the OpenSSL byte-level integration tests.
-/

namespace NetworkPQC.Examples.Rooted

open Authority BGP BGP.RPKI BGP.Routing BGP.Export BGP.Placement
  NetworkPQC.Control NetworkPQC.Examples.Thresholds

def leaf (serial : Nat) : Metadata := ⟨.pq, serial, 0, 9⟩

def grant (serial : Nat) (f : Product Nat) : Publication Nat Nat Bool :=
  ⟨1, resources, .via (stamp .pq) 2 resources true (.leaf (leaf serial) f true)⟩

def issued : Repository Nat Nat Bool :=
  {repo [grant 11 (.roa root), grant 12 (.router .pq key1), grant 13 (.router .pq key2)] with
    anchored := fun l i a => decide (l = .pq ∧ i = 1 ∧ a = resources)}

def journal : Journal Nat Resources (Product Nat) := fun i m claim =>
  match claim with
  | .delegate j a => i = 1 ∧ m = stamp .pq ∧ j = 2 ∧ a = resources
  | .assertFact f => i = 2 ∧ ((m = leaf 11 ∧ f = .roa root) ∨
      (m = leaf 12 ∧ f = .router .pq key1) ∨ (m = leaf 13 ∧ f = .router .pq key2))

def trusted (i : Nat) (a : Resources) : Prop :=
  (i = 1 ∨ i = 2) ∧ a = resources

theorem governance :
    Governance issued.validator .pq journal trusted (Repository.authorized history) := by
  constructor
  · intro i a anchor
    have h : Lane.pq = Lane.pq ∧ i = 1 ∧ a = resources := of_decide_eq_true anchor
    exact ⟨.inl h.2.1, h.2.2⟩
  · intro i a m j sub _ _ _ known
    exact ⟨.inr known.2.2.1, known.2.2.2⟩
  · intro i a m f _ _ _ known
    rcases known with ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
    · exact trust_witness.resources root (by decide)
    · exact trust_witness.bindings key1 (by decide)
    · exact trust_witness.bindings key2 (by decide)

theorem issuance : issued.Accounted .pq journal := by
  intro b mem _
  simp only [issued, repo, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl <;> simp [grant, Recorded, journal]

theorem exact_views :
    issued.view .pq = good ∧ (issued.view .classical).keys = [] ∧
    (issued.view .classical).vrps = [] := ⟨rfl, by decide⟩

/-- The actual service only endorses these two precise, PQ export requests. -/
def exporting : Signer Nat := fun l h m =>
  if l = .pq ∧ h.asn = 64496 ∧ m = ⟨64497, [{asn := 64496}], [], .pq, v4⟩ then
    some (inner .pq)
  else if l = .pq ∧ h.asn = 64497 ∧ m = ⟨64498, path, [inner .pq], .pq, v4⟩ then
    some (outer .pq)
  else none

theorem records : Records history exporting := by
  intro h m seg _ hs
  unfold exporting at hs
  split at hs
  next yes =>
    cases hs
    exact ⟨11, .inl ⟨yes.2.1, rfl, rfl⟩, .inl ⟨rfl, yes.2.2⟩⟩
  next =>
    split at hs
    next yes =>
      cases hs
      exact ⟨12, .inr ⟨yes.2.1, rfl, rfl⟩, .inr ⟨rfl, yes.2.2⟩⟩
    next => contradiction

def links : Deployment.Links Nat := fun _ _ => ⟨issued.view, .pqOnly, true, true, 0⟩

theorem service_boundary :
    SafeService history toy links exporting .pqOnly v4 64498 ∅ [path] onPath ∧
    ¬SafeService history toy links exporting .pqOnly v4 64498 ∅ [path] offPath := by
  have trust : ∀ src, Faithful history .pq ((links src 64498).db .pq) :=
    fun _ => issued.faithful governance issuance
  simp only [safe_service_iff discipline_witness records trust]
  decide

def startAt : ASN → Phase := fun _ => .legacy
def config : ASN → Config Nat := fun _ => cfg issued.view

def prior : Traffic Nat Nat := [(64498, .advance .dual), (64497, .announce oldRoute)]
def later : Traffic Nat Nat :=
  [(64498, .advance .pqOnly), (64498, .announce oldRoute), (64498, .announce newRoute),
   (64497, .advance .dual), (64498, .advance .legacy)]

def atEnd := execute (gate toy) (boot startAt config) (prior ++ later) 64498

/-- The end-to-end theorem is instantiated on a nonempty protected table
after an attempted downgrade, with actual issuer and signer histories. -/
theorem selected_from_root :
    atEnd.phase = .pqOnly ∧
    select atEnd v4 [64497] (fun _ => 0) = some newRoute ∧
    Checked toy issued.view edge both .pq ∧ Safe history edge both := by
  have cut :
      (execute (gate toy) (boot startAt config) prior 64498).phase.requires .pq = true :=
    by decide
  have selected : select atEnd v4 [64497] (fun _ => 0) = some newRoute := by decide
  have fresh : ¬FreshAt history toy issued.view edge both .pq := by
    unfold FreshAt
    rw [exact_views.1]
    exact no_fresh_witness
  have after := migration_safe history toy startAt config prior later 64498 cut
    selected (issued.faithful governance issuance) discipline_witness fresh
  exact ⟨by decide, selected, after.2.2.2⟩

end NetworkPQC.Examples.Rooted
