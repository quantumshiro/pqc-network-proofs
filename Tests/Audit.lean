import Lean
import NetworkPQC

/-! Fail if any project declaration depends on an axiom outside the usual
Lean foundations. Include private and generated declarations by module. -/

open Lean in
run_elab do
  let env ← getEnv
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut checked := 0
  let mut proofs := 0
  let mut modules : NameSet := {}
  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`NetworkPQC).isPrefixOf mod do continue
    modules := modules.insert mod
    checked := checked + 1
    if info.isTheorem then proofs := proofs + 1
    let deps ← collectAxioms name
    for dep in deps do
      unless allowed.contains dep do
        throwError "Unexpected axiom {dep} in {name} ({mod})"
  if proofs == 0 then throwError "No project theorems to check"
  for mod in modules.toArray.qsort Name.lt do
    IO.println s!"audited {mod}"
  IO.println s!"Audit passed. {checked} declarations including {proofs} theorem declarations."

#print axioms NetworkPQC.BGP.migration_from_roots
#print axioms NetworkPQC.BGP.migration_from_packets
#print axioms NetworkPQC.BGP.Ingress.selected_bytes
#print axioms NetworkPQC.BGP.Ingress.accepted_installs
#print axioms NetworkPQC.BGP.Ingress.rejected_clears
#print axioms NetworkPQC.Examples.Frames.Trace.actual_bytes
#print axioms NetworkPQC.BGP.Routing.migration_safe
#print axioms NetworkPQC.BGP.ML.Sender.issue_spec
#print axioms NetworkPQC.BGP.ML.Sender.transmit_iff
#print axioms NetworkPQC.BGP.Export.produced_iff
#print axioms NetworkPQC.BGP.ML.primitive_laws
#print axioms NetworkPQC.BGP.ML.verify_generated
#print axioms NetworkPQC.BGP.ML.valid_key_round_trip
#print axioms NetworkPQC.BGP.ML.verify_success
#print axioms NetworkPQC.BGP.ML.concrete_bound
#print axioms NetworkPQC.BGP.ManyKeys.multi_key_bound
#print axioms NetworkPQC.BGP.Deployment.all_links_iff
#print axioms NetworkPQC.BGP.Wire.encode_inj
#print axioms NetworkPQC.BGP.Packet.accepted_fits
#print axioms NetworkPQC.BGP.Work.accepted_work
#print axioms NetworkPQC.Examples.nonvacuous
#print axioms NetworkPQC.Examples.baseline_not_pq_safe
#print axioms NetworkPQC.BGP.Placement.too_few_rejected
#print axioms NetworkPQC.BGP.Placement.safe_simultaneous_iff
#print axioms NetworkPQC.BGP.ManyKeys.population_bound
#print axioms NetworkPQC.Threshold.protected_iff
#print axioms NetworkPQC.Threshold.arbitrary_handover_iff
#print axioms NetworkPQC.Threshold.Topology.count_containing
#print axioms NetworkPQC.Threshold.Topology.fastSearch_eq
#print axioms NetworkPQC.BGP.TraceRisk.network_bound
#print axioms NetworkPQC.BGP.TraceRisk.charged_network
#print axioms NetworkPQC.BGP.Placement.Demand.budget_window
#print axioms NetworkPQC.Threshold.Budget.maximum_iff
#print axioms NetworkPQC.Threshold.Topology.window_iff
#print axioms NetworkPQC.Threshold.Topology.recommended_cost
#print axioms NetworkPQC.BGP.Packet.receive_iff
#print axioms NetworkPQC.BGP.Packet.receive_safe
#print axioms NetworkPQC.Threshold.Ballots.protected_iff
#print axioms NetworkPQC.Threshold.Ballots.overlap_iff
#print axioms NetworkPQC.BGP.Placement.Demand.robust_safe_iff
#print axioms NetworkPQC.BGP.Placement.Demand.planned_iff
#print axioms NetworkPQC.BGP.Placement.Demand.reserve_spec
#print axioms NetworkPQC.BGP.Placement.Demand.reserve_none
#print axioms NetworkPQC.Threshold.Topology.joint_recommend
#print axioms NetworkPQC.Threshold.Topology.optimal_iff
#print axioms NetworkPQC.Examples.Rooted.selected_from_root
#print axioms NetworkPQC.Examples.Rooted.service_boundary
#print axioms NetworkPQC.Threshold.Topology.uniform_reserve_iff
#print axioms NetworkPQC.Threshold.Topology.separate_worst_iff
#print axioms NetworkPQC.Examples.Thresholds.large_routes
