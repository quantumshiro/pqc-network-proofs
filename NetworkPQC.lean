import NetworkPQC.BGP.MainResult
import NetworkPQC.BGP.TraceRisk
import NetworkPQC.BGP.Budget
import NetworkPQC.BGP.Sender
import NetworkPQC.BGP.Reader
import NetworkPQC.BGP.Demands
import NetworkPQC.BGP.Transition
import NetworkPQC.BGP.Work
import NetworkPQC.Examples.Frames
import NetworkPQC.Examples.Rooted

/-!
# NetworkPQC

Start at 'NetworkPQC.BGP.migration_from_packets' for the raw-input theorem,
'NetworkPQC.BGP.migration_from_roots' for the selected-route theorem,
'NetworkPQC.BGP.ManyKeys.multi_key_bound' for quantitative security, and
'NetworkPQC.BGP.Deployment.all_links_iff' for conditional availability.
'NetworkPQC.BGP.ML.Sender.transmit_iff' connects successful signing to reception.
'NetworkPQC.BGP.Placement.safe_simultaneous_iff' covers partial deployments.
'NetworkPQC.BGP.Placement.Demand.reserve_spec' gives a minimum shared deployment.
'NetworkPQC.Threshold.protected_iff' covers fixed-electorate certificates.
-/
