import NetworkPQC.BGP.MLDSA
import NetworkPQC.BGP.RPKI
import NetworkPQC.BGP.Ingress
import NetworkPQC.BGP.Profiles

/-!
# Safety of a selected route after the local PQ threshold

This file connects independent mechanisms. The hypotheses concern trusted
data, actual issuance and signing history, not the desired path property.
-/

namespace NetworkPQC.BGP

open Octets NetworkPQC.Control Routing RPKI Authority Wire

variable {I Sig : Type}

structure AfterCut (w : World Bytes Bytes) (c : Crypto Bytes Bytes)
    (s : Session) (r : Route Bytes) (net : Prefix) (peers : List ASN) (width : Nat) : Prop where
  route : r.update.nlri = net
  source : r.peer ∈ peers
  size : r.update.bytes c ≤ limit s.extended
  capacity : r.update.path.length ≤ BGP.capacity s.extended 44 [width]
  pq : ∃ ss, r.update.pq = some ss ∧ ss.length = r.update.path.length
  safe : Safe w s r.update

/-- Main deterministic theorem. There is no classical authenticity
hypothesis. 'snapshot' relates the selected router's *current* config to
the supplied publication set. 'events' can include delayed announcements,
withdrawals, failed phase changes and arbitrary interleavings at other ASes. -/
theorem migration_from_roots (a : MLDSA.ParameterSet)
    (classical : Bytes → Bytes → Bytes → Bool)
    (w : World Bytes Bytes) (repo : Repository I Bytes Sig)
    (phases : ASN → Phase) (cfg : ASN → Config Bytes)
    (past events : Traffic Bytes Bytes) (node : ASN) (net : Prefix) (peers : List ASN)
    (score : Route Bytes → Nat) (r : Route Bytes)
    {log : Journal I Resources (Product Bytes)} {trusted : I → Resources → Prop}
    (gov : Governance repo.validator .pq log trusted (Repository.authorized w))
    (recorded : repo.Accounted .pq log) (discipline : Disciplined w .pq) :
    let c := ML.crypto a classical
    let start := boot (S := Bytes) phases cfg
    let t := execute (gate c) start (past ++ events) node
    let s := session node t.data r
    (execute (gate c) start past node).phase.requires .pq = true →
    t.data.db = repo.view →
    select t net peers score = some r →
    LoggedBytes a.params.signatureBytes w c repo.view s r.update .pq →
    AfterCut w c s r net peers a.params.signatureBytes := by
  intro c start t s cut snapshot selected signed
  have hneed : t.phase.requires .pq = true := pq_persists (gate c) start past events node cut
  have hp : t.phase ≠ .legacy := by
    intro he
    rw [he] at hneed
    contradiction
  have hv : Valid (gate c node) t :=
    execute_valid (boot_valid c phases cfg) (past ++ events) node
  obtain ⟨hn, hm, _, ha⟩ := selection_spec hv selected
  change admit c t.phase t.data.db s r.update = true at ha
  rw [snapshot] at ha
  exact ⟨hn, hm, (admit_iff.mp ha).1,
    pq_length_bound ha hp _ (ML.width_floor a classical), (admit_pq hp ha).block,
    safe_from_octets ha hp (ML.fixed a classical)
      (repo.faithful gov recorded) discipline signed⟩

/-- Raw-input version of 'migration_from_roots'. The ingress slot is
external metadata. The selected update must have occurred at this router
with an exact wire representation that passed at reception and passes
again with the current phase and view. A retained pre-cutover dual-signed
packet is permitted. No freshness or next-hop authenticity is asserted. -/
theorem migration_from_packets (a : MLDSA.ParameterSet)
    (classical : Bytes → Bytes → Bytes → Bool)
    (w : World Bytes Bytes) (repo : Repository I Bytes Sig)
    (phases : ASN → Phase) (cfg : ASN → Config Bytes)
    (past events : Ingress.Inputs Bytes) (node : ASN) (net : Prefix) (peers : List ASN)
    (score : Route Bytes → Nat) (r : Route Bytes)
    {log : Journal I Resources (Product Bytes)} {trusted : I → Resources → Prop}
    (gov : Governance repo.validator .pq log trusted (Repository.authorized w))
    (recorded : repo.Accounted .pq log) (discipline : Disciplined w .pq) :
    let c := ML.crypto a classical
    let start := boot (S := Bytes) phases cfg
    let t := Ingress.replay c start (past ++ events) node
    let s := session node t.data r
    (Ingress.replay c start past node).phase.requires .pq = true →
    t.data.db = repo.view →
    select t net peers score = some r →
    LoggedBytes a.params.signatureBytes w c repo.view s r.update .pq →
    AfterCut w c s r net peers a.params.signatureBytes ∧
      Ingress.Witness c start (past ++ events) node r := by
  intro c start t s cut snapshot selected signed
  refine ⟨?_, Ingress.selected_bytes (c := c) (phases := phases) (cfg := cfg)
    (es := past ++ events) (node := node) (fun _ => rfl) selected⟩
  have theoremAt := migration_from_roots a classical w repo phases cfg
    (Ingress.compile c start past)
    (Ingress.compile c (Ingress.replay c start past) events)
    node net peers score r gov recorded discipline
  change (Ingress.replay c start past node).phase.requires .pq = true →
    (execute (gate c) start (Ingress.compile c start past ++
      Ingress.compile c (Ingress.replay c start past) events) node).data.db = _ → _ at theoremAt
  rw [← Ingress.compile_append] at theoremAt
  exact theoremAt cut snapshot selected signed

end NetworkPQC.BGP
