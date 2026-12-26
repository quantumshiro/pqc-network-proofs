import NetworkPQC.BGP.TraceRisk
import NetworkPQC.BGP.Demands
import NetworkPQC.Threshold.Window

/-!
# A sufficient risk budget and an exact planning interval

Per-position and residual upper bounds are inputs in multiples of the
same probability unit. There is no estimate of the strength of ML-DSA.
The number of keys must be justified separately for a proposed rollout.
-/

namespace NetworkPQC.BGP

open Octets Threshold Threshold.Topology

namespace TraceRisk

open ManyKeys OracleComp OracleSpec MeasureTheory ENNReal
open scoped Classical

def positions (a : MLDSA.ParameterSet) := capacity true 44 [a.params.signatureBytes]

theorem position_counts :
    positions .MLDSA_44 = 26 ∧ positions .MLDSA_65 = 19 ∧ positions .MLDSA_87 = 14 := by
  decide

variable {K I Ω : Type}

noncomputable section

/-- The fixed key population can include permanently deployed signers,
historical keys and rollover overlap. The bound is valid without assuming
independence between observation times, routers, positions or keys. -/
theorem charged_network [Fintype I] [Fintype K] [MeasurableSpace Ω]
    (a : MLDSA.ParameterSet) (fuel : Nat) (old : Bytes → Bytes → Bytes → Bool)
    (μ : Measure Ω) (nodes : I → ASN) (inspect : I → Ω → Observation K)
    (clients : I → K → Attacker) (b : Budget) (unit : ℝ≥0∞) (m : Nat)
    (sim : ∀ i, Marginals a fuel μ
      (fun ω => (inspect i ω).trial (ML.crypto a old) (nodes i)) (clients i))
    (keys : Fintype.card K ≤ b.fixed + m * b.perNode)
    (outside : μ {ω | ∃ i, ¬Accounted a.params.signatureBytes
      ((inspect i ω).trial (ML.crypto a old) (nodes i))} ≤ b.residual * unit)
    (each : ∀ i k, ∀ j : Fin (positions a),
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
        (Batch.reduce (ML.alg a fuel) (clients i k)
          (Risk.pairs Wire.encode (ceiling (nodes i))) ([], []) j.val) ≤ b.perPosition * unit)
    (fits : b.charge (Fintype.card I) (positions a) m ≤ b.ceiling) :
    μ {ω | ∃ i, (inspect i ω).Bad (ML.crypto a old) (nodes i)} ≤ b.ceiling * unit := by
  refine (network_bound a fuel old μ nodes inspect clients sim).trans ?_
  calc
    _ ≤ b.residual * unit +
        ∑ _ : I, ∑ _ : K, ∑ _ : Fin (positions a), (b.perPosition : ℝ≥0∞) * unit :=
      add_le_add outside (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
        Finset.sum_le_sum fun j _ => each i k j)
    _ = ((b.residual + Fintype.card K *
        (Fintype.card I * (positions a * b.perPosition)) : Nat) : ℝ≥0∞) * unit := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_mul, add_mul, mul_assoc]
      rw [mul_left_comm (Fintype.card I : ℝ≥0∞) (Fintype.card K : ℝ≥0∞)]
    _ ≤ (b.charge (Fintype.card I) (positions a) m : ℝ≥0∞) * unit := by
      rw [Budget.expansion]
      gcongr
    _ ≤ _ := by gcongr

end

end TraceRisk

namespace Placement.Demand

variable {PK S : Type} {ds : List (Demand PK S)} {U : Finset ASN}
  {w : World PK S} {m t : Nat}

/-- Necessary and sufficient for the *planning conditions*: a particular
number of deployments can provide resilient protected service and stay
under the charge ceiling. Failing that ceiling does not imply insecurity. -/
theorem budget_window (a : MLDSA.ParameterSet) (b : Budget) (H : Nat)
    (sub : ∀ d ∈ ds, ∀ p ∈ d.options, p ⊆ U) (disc : Disciplined w .pq)
    (record : ∀ d ∈ ds, Records w d.sign)
    (trust : ∀ d ∈ ds, ∀ src, Faithful w .pq ((d.links src d.receiver).db .pq)) :
    (∃ D ⊆ U, D.card = m ∧ Robust D t (fun live => ∀ d ∈ ds, d.safe w live) ∧
      b.charge H (TraceRisk.positions a) m ≤ b.ceiling) ↔
    least U.card (joint t (ds.map options)) ≤ m ∧
      ∃ cap, b.maximum U.card H (TraceRisk.positions a) = some cap ∧ m ≤ cap := by
  simp only [Robust, safe_all_iff disc record trust]
  apply window_iff
  simpa only [List.forall_mem_map] using sub

end Placement.Demand

end NetworkPQC.BGP
