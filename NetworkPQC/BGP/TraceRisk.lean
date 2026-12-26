import NetworkPQC.BGP.ManyKeys
import NetworkPQC.BGP.Routing

/-!
# Quantitative safety for finitely many observations of migrating routers

Each index designates a receiver and a point of observation. Selection,
other nodes' actions, link capabilities, trust data and the time of
observation can all depend on the same randomness. No sample independence
or uniform distribution on deployed ASes is assumed.
-/

namespace NetworkPQC.BGP.TraceRisk

open Octets NetworkPQC.Control Routing ManyKeys OracleComp OracleSpec MeasureTheory ENNReal
open scoped Classical

noncomputable section

variable {K I Ω : Type}

structure Observation (K : Type) where
  world : World Bytes Bytes
  phases : ASN → Phase
  cfg : ASN → Config Bytes
  past : Traffic Bytes Bytes
  events : Traffic Bytes Bytes
  net : Prefix
  peers : List ASN
  score : Route Bytes → Nat
  key : K → Bytes
  log : K → QueryLog (Bytes →ₒ Bytes)

abbrev Verifier := Crypto Bytes Bytes

namespace Observation

variable (o : Observation K) (c : Verifier) (node : ASN)

def state : RIB Bytes Bytes :=
  execute (gate c) (boot o.phases o.cfg) (o.past ++ o.events) node

def winner : Option (Route Bytes) :=
  select (o.state c node) o.net o.peers o.score

def Cut : Prop :=
  (execute (gate c) (boot o.phases o.cfg) o.past node).phase.requires .pq = true

def Bad : Prop :=
  o.Cut c node ∧ ∃ r, o.winner c node = some r ∧
    ¬Safe o.world (session node (o.state c node).data r) r.update

/-- An empty update is used only to make the marginal law total. An
observation with no selection cannot witness a failure. -/
def trial : Trial K where
  world := o.world
  db := (o.state c node).data.db
  update := ((o.winner c node).map Route.update).getD ⟨o.net, [], none, none, false, 0⟩
  key := o.key
  log := o.log

end Observation

/-- A uniform position budget for both link sizes. In the reduction,
only the receiver and the upper bound on the length are used. -/
def ceiling (node : ASN) : Session := ⟨node, 0, true, true⟩

theorem expose_selected (a : MLDSA.ParameterSet) (old : Bytes → Bytes → Bytes → Bool)
    (node : ASN) (o : Observation K) (bad : o.Bad (ML.crypto a old) node)
    (ok : Accounted a.params.signatureBytes (o.trial (ML.crypto a old) node)) :
    ∃ i, witness a (ceiling node) (sample i (o.trial (ML.crypto a old) node)) := by
  let c := ML.crypto a old
  let t := o.state c node
  obtain ⟨cut, r, selected, notSafe⟩ := bad
  have need : t.phase.requires .pq = true :=
    pq_persists (gate c) (boot o.phases o.cfg) o.past o.events node cut
  have hp : t.phase ≠ .legacy := by
    rintro he
    rw [he] at need
    contradiction
  have valid : Valid (gate c node) t :=
    execute_valid (boot_valid c o.phases o.cfg) (o.past ++ o.events) node
  have ha := (selection_spec valid selected).2.2.2
  let s := session node t.data r
  have hb : Unsafe c t.phase s (o.trial c node) := by
    have eq : (o.trial c node).update = r.update := by
      change ((o.winner (ML.crypto a old) node).map Route.update).getD _ = _
      rw [selected]
      rfl
    unfold Unsafe
    rw [eq]
    exact ⟨ha, notSafe⟩
  obtain ⟨i, bound, fresh⟩ := exposes a old hp hb ok
  refine ⟨i, bound.trans ?_, fresh⟩
  unfold capacity
  exact Nat.div_le_div_right (Nat.sub_le_sub_right (limit_le s.extended) _)

/-- A union bound over arbitrary correlated traces. The first term
charges failure of the trust and accountability assumptions once per
experiment. For each observation and key the marginal law is explicit.
The adversary is the VCVio classical signing-oracle client. -/
theorem network_bound [Fintype I] [Fintype K] [MeasurableSpace Ω]
    (a : MLDSA.ParameterSet) (fuel : Nat) (old : Bytes → Bytes → Bytes → Bool)
    (μ : Measure Ω) (nodes : I → ASN) (inspect : I → Ω → Observation K)
    (clients : I → K → Attacker)
    (sim : ∀ i, Marginals a fuel μ
      (fun ω => (inspect i ω).trial (ML.crypto a old) (nodes i)) (clients i)) :
    μ {ω | ∃ i, (inspect i ω).Bad (ML.crypto a old) (nodes i)} ≤
      μ {ω | ∃ i, ¬Accounted a.params.signatureBytes
        ((inspect i ω).trial (ML.crypto a old) (nodes i))} +
      ∑ i, ∑ k, advantages a fuel (ceiling (nodes i)) (clients i k) := by
  let observe := fun i ω => (inspect i ω).trial (ML.crypto a old) (nodes i)
  let outside := {ω | ∃ i, ¬Accounted a.params.signatureBytes (observe i ω)}
  let casesAt := fun i k =>
    (fun ω => sample k (observe i ω)) ⁻¹' {o | witness a (ceiling (nodes i)) o}
  have cover : {ω | ∃ i, (inspect i ω).Bad (ML.crypto a old) (nodes i)} ⊆
      outside ∪ ⋃ i, ⋃ k, casesAt i k := by
    rintro ω ⟨i, bad⟩
    by_cases ok : Accounted a.params.signatureBytes (observe i ω)
    · exact .inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr (expose_selected a old _ _ bad ok)⟩)
    · exact .inl ⟨i, ok⟩
  refine (measure_mono cover).trans ((measure_union_le _ _).trans (add_le_add le_rfl ?_))
  refine (measure_iUnion_fintype_le μ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (measure_iUnion_fintype_le μ _).trans (Finset.sum_le_sum fun k _ => ?_)
  dsimp only [casesAt, observe]
  rw [sim i k _]
  exact single_key a fuel _ _

end

end NetworkPQC.BGP.TraceRisk
