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

#print axioms NetworkPQC.Adoption.Survey.partial_log_iff
#print axioms NetworkPQC.Adoption.secured_iff
#print axioms NetworkPQC.Adoption.targeted_security_iff
#print axioms NetworkPQC.Adoption.arbitrary_security_iff
#print axioms NetworkPQC.Adoption.three_planned_iff
#print axioms NetworkPQC.Adoption.three_arbitrary_iff
#print axioms NetworkPQC.Adoption.ready_mono
#print axioms NetworkPQC.Adoption.regression_iff
#print axioms NetworkPQC.Adoption.tightening_iff
#print axioms NetworkPQC.Adoption.assess_iff
#print axioms NetworkPQC.Adoption.undetermined_iff
#print axioms NetworkPQC.Adoption.KnownSigners.guaranteed_iff
#print axioms NetworkPQC.Adoption.KnownSigners.minimumExtra_spec
#print axioms NetworkPQC.Adoption.KnownSigners.minimumChosen_iff
#print axioms NetworkPQC.Adoption.KnownSigners.six
#print axioms NetworkPQC.Adoption.KnownSigners.countPassing_eq
#print axioms NetworkPQC.Adoption.KnownSigners.positive_iff
#print axioms NetworkPQC.Adoption.KnownSigners.full_iff
#print axioms NetworkPQC.Adoption.KnownSigners.figure_counts
#print axioms NetworkPQC.Adoption.KnownSigners.share_mono
#print axioms NetworkPQC.Adoption.KnownSigners.minimumForShare_iff
#print axioms NetworkPQC.Adoption.KnownSigners.minimumForShare_spec
#print axioms NetworkPQC.Adoption.KnownSigners.minimumForShare_none_iff
#print axioms NetworkPQC.Adoption.KnownSigners.whole_share_iff
#print axioms NetworkPQC.Adoption.KnownSigners.figure_share
#print axioms NetworkPQC.Adoption.Sampling.tally_eq
#print axioms NetworkPQC.Adoption.Sampling.users_cancel
#print axioms NetworkPQC.Threshold.Participation.both_iff
#print axioms NetworkPQC.Threshold.Participation.arbitrary_iff
#print axioms NetworkPQC.BGP.Rollout.inbound
#print axioms NetworkPQC.BGP.Rollout.planned_iff
#print axioms NetworkPQC.BGP.Rollout.arbitrary_iff
#print axioms NetworkPQC.BGP.Measurement.signer_iff
#print axioms NetworkPQC.BGP.Measurement.checker_iff
#print axioms NetworkPQC.Examples.Adoption.secure_imports_iff
#print axioms NetworkPQC.Examples.Adoption.same_rates_different_results
#print axioms NetworkPQC.Examples.Regression.coexistence
#print axioms NetworkPQC.Examples.Regression.all_three_grow
#print axioms NetworkPQC.Examples.Observation.three_perfect_rates
#print axioms NetworkPQC.Adoption.Coverage.all_served
#print axioms NetworkPQC.Adoption.Coverage.attainable_iff
#print axioms NetworkPQC.Adoption.Coverage.observed_bounds
#print axioms NetworkPQC.Adoption.Survey.waits_for_dual
#print axioms NetworkPQC.BGP.Transition.coordinated_iff
#print axioms NetworkPQC.Examples.Regression.early_retirement
#print axioms NetworkPQC.BGP.Measurement.matched_safe
#print axioms NetworkPQC.BGP.Measurement.witnessed_users
#print axioms NetworkPQC.Examples.Observation.wrong_prefix_history
#print axioms NetworkPQC.Adoption.with_verifiers_iff
#print axioms NetworkPQC.BGP.Rollout.with_verifiers_iff
#print axioms NetworkPQC.DNSSEC.Sound.pq_accept
#print axioms NetworkPQC.DNSSEC.Deployment.service_sound
#print axioms NetworkPQC.DNSSEC.Deployment.planned_iff
#print axioms NetworkPQC.DNSSEC.Deployment.arbitrary_iff
#print axioms NetworkPQC.DNSSEC.Cache.drained_iff
#print axioms NetworkPQC.DNSSEC.Transport.regression_iff
#print axioms NetworkPQC.DNSSEC.Examples.placement_matters
#print axioms NetworkPQC.DNSSEC.migration
#print axioms NetworkPQC.TLS.Profile.authenticated_path_iff
#print axioms NetworkPQC.TLS.Client.strict_run_iff
#print axioms NetworkPQC.TLS.Deployment.guaranteed_iff
#print axioms NetworkPQC.TLS.Deployment.attainable_iff
#print axioms NetworkPQC.TLS.Deployment.loss_range_iff
#print axioms NetworkPQC.TLS.Examples.all_active_none_covered
#print axioms NetworkPQC.TLS.Examples.hundred_clients
#print axioms NetworkPQC.TLS.preserve_and_protect_iff
#print axioms NetworkPQC.TLS.strict_availability_iff
#print axioms NetworkPQC.QUIC.check_iff
#print axioms NetworkPQC.QUIC.minimum_input_iff
#print axioms NetworkPQC.QUIC.flight_iff
#print axioms NetworkPQC.QUIC.regression_iff
#print axioms NetworkPQC.QUIC.offer_iff
#print axioms NetworkPQC.QUIC.all_orders_iff
#print axioms NetworkPQC.QUIC.Examples.protected_but_limited
#print axioms NetworkPQC.QUIC.Examples.new_path
#print axioms NetworkPQC.IKEv2.run_iff
#print axioms NetworkPQC.IKEv2.authorize_iff
#print axioms NetworkPQC.IKEv2.bound_agreement
#print axioms NetworkPQC.IKEv2.strict_safe
#print axioms NetworkPQC.IKEv2.within_budget_iff
#print axioms NetworkPQC.IKEv2.missing_support
#print axioms NetworkPQC.IKEv2.mem_plans_iff
#print axioms NetworkPQC.IKEv2.plans_empty_iff
#print axioms NetworkPQC.IKEv2.tightening_iff
#print axioms NetworkPQC.IKEv2.Examples.fail_closed
#print axioms NetworkPQC.Migration.forced_iff
#print axioms NetworkPQC.Migration.atomic_minimum
#print axioms NetworkPQC.Migration.interleaved_minimum
#print axioms NetworkPQC.Migration.checkpoint_iff
#print axioms NetworkPQC.Migration.interleaved_checkpoint_iff
#print axioms NetworkPQC.Migration.Certificate.verified
#print axioms NetworkPQC.Migration.Certificate.fits_iff
#print axioms NetworkPQC.Migration.Certificate.fits_interleaved_iff
#print axioms NetworkPQC.BGP.Waves.contract_sized
#print axioms NetworkPQC.BGP.Waves.window_minimum
#print axioms NetworkPQC.BGP.Waves.Feed.after_safe
#print axioms NetworkPQC.BGP.Waves.Feed.moved_import
#print axioms NetworkPQC.Examples.Waves.window_exact
#print axioms NetworkPQC.Examples.Waves.interleaving_possible
#print axioms NetworkPQC.BGP.Sessions.Book.release_protected_iff
#print axioms NetworkPQC.BGP.Sessions.Book.planned_protection_iff
#print axioms NetworkPQC.BGP.Sessions.Book.arbitrary_protection_iff
#print axioms NetworkPQC.BGP.Sessions.Book.suggest_protected
#print axioms NetworkPQC.BGP.Sessions.Examples.certified_backups
#print axioms NetworkPQC.TLS.Resumption.migration_iff
#print axioms NetworkPQC.TLS.Resumption.horizon_iff
#print axioms NetworkPQC.TLS.Resumption.cleared_iff
#print axioms NetworkPQC.TLS.Resumption.Early.once_iff
#print axioms NetworkPQC.TLS.Resumption.Cohort.attainable_iff
#print axioms NetworkPQC.TLS.Resumption.Cohort.guaranteed_iff
#print axioms NetworkPQC.SSH.Offer.all_client_orders_iff
#print axioms NetworkPQC.SSH.safe_of_hardened
#print axioms NetworkPQC.SSH.throughout_iff
#print axioms NetworkPQC.SSH.Fleet.minimum_service_iff
#print axioms NetworkPQC.SSH.Fleet.arbitrary_service_iff
#print axioms NetworkPQC.SSH.Links.reserve_spec
#print axioms NetworkPQC.BGP.Sessions.Book.rechecked_inbound
#print axioms NetworkPQC.TLS.Resumption.joint_iff
#print axioms NetworkPQC.TLS.Resumption.Early.worst_case_iff
#print axioms NetworkPQC.SSH.cutover_iff
#print axioms NetworkPQC.Migration.inFlight_iff
#print axioms NetworkPQC.Migration.inFlight_minimum
#print axioms NetworkPQC.Migration.transitFeasible_schedule
#print axioms NetworkPQC.Migration.Timing.robust_iff
#print axioms NetworkPQC.Migration.Timing.width_exact
#print axioms NetworkPQC.BGP.Waves.continuous_minimum
#print axioms NetworkPQC.BGP.Waves.Feed.continuous_iff
#print axioms NetworkPQC.BGP.Waves.Feed.received_after
#print axioms NetworkPQC.BGP.Waves.Feed.hold_budget_iff
#print axioms NetworkPQC.Examples.Transit.continuous_delivery
#print axioms NetworkPQC.Examples.Transit.hold_exact
#print axioms NetworkPQC.SSH.Links.checked_sound
#print axioms NetworkPQC.SSH.Links.checked_complete_iff
#print axioms NetworkPQC.SSH.Links.checked_budget_iff
#print axioms NetworkPQC.Examples.Waves.all_switched
#print axioms NetworkPQC.Examples.Waves.safe_window_exact
#print axioms NetworkPQC.Examples.Waves.moved_import
#print axioms NetworkPQC.BGP.Waves.checked_rollout
#print axioms NetworkPQC.BGP.Waves.checked_rollout_iff
#print axioms NetworkPQC.BGP.Waves.Rollout.target_service
#print axioms NetworkPQC.Examples.Certified.valid
#print axioms NetworkPQC.Examples.Certified.future
#print axioms NetworkPQC.Examples.Certified.no_partial
#print axioms NetworkPQC.PQC.Sig.parse_iff
#print axioms NetworkPQC.PQC.slh_reference
#print axioms NetworkPQC.PQC.falcon_reference
#print axioms NetworkPQC.PQC.SLH.canonical_iff
#print axioms NetworkPQC.PQC.SLH.honest_round_trip
#print axioms NetworkPQC.PQC.Common.attainable_iff
#print axioms NetworkPQC.PQC.Common.guaranteed_groups_iff
#print axioms NetworkPQC.PQC.Common.planned_groups_iff
#print axioms NetworkPQC.PQC.family_quota
#print axioms NetworkPQC.BGP.SLH.safe_import
#print axioms NetworkPQC.BGP.SLH.Sender.all_links_iff
#print axioms NetworkPQC.BGP.Algorithms.receive_safe
#print axioms NetworkPQC.BGP.Algorithms.classical_entry
#print axioms NetworkPQC.BGP.Algorithms.Scenario.Shrinks.optima
#print axioms NetworkPQC.BGP.Algorithms.Campaign.planned_iff
#print axioms NetworkPQC.BGP.Algorithms.Campaign.guaranteed_iff
#print axioms NetworkPQC.Examples.Algorithms.family_threshold
#print axioms NetworkPQC.Examples.Algorithms.same_size_switch
#print axioms NetworkPQC.DNSSEC.Algorithms.Scenario.service_iff
#print axioms NetworkPQC.TLS.Algorithms.Scenario.flight
#print axioms NetworkPQC.QUIC.Algorithms.Framing.all_choices_iff
#print axioms NetworkPQC.IKEv2.Algorithms.Examples.completion
#print axioms NetworkPQC.IKEv2.Algorithms.Comparison.budgets_iff
#print axioms NetworkPQC.IKEv2.Algorithms.Comparison.within_iff
#print axioms NetworkPQC.SSH.Algorithms.Examples.exact_reserve
#print axioms NetworkPQC.IKEv2.Algorithms.plansWithin_enable
#print axioms NetworkPQC.IKEv2.Algorithms.strictUDP_safe
#print axioms NetworkPQC.TLS.Algorithms.Bridge.omitted_overhead_iff
#print axioms NetworkPQC.TLS.Algorithms.Chain.authenticated_iff
#print axioms NetworkPQC.DNSSEC.Algorithms.Layout.service_loss_iff
#print axioms NetworkPQC.BGP.Algorithms.Line.work_iff
#print axioms NetworkPQC.BGP.Algorithms.Line.partial_iff
