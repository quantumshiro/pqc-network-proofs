import NetworkPQC.Examples.Waves
import NetworkPQC.BGP.Guard
import NetworkPQC.BGP.Transit

/-! The same example under delayed delivery. The concrete timings
illustrate interval endpoints. They are not measurements. -/

namespace NetworkPQC.Examples.Transit

open BGP BGP.Waves BGP.Waves.Feed Migration Examples.Waves

/-- Even a delay of zero or one tick changes the answer. -/
theorem continuous_delivery (first second : Bool) (k : ℕ) :
    (∃ t, Continuous (workloads first second) t (fun _ => 1) ∧ AtMost nodes t k) ↔
      first = true ∧ second = true ∧ 1 ≤ k := by
  have h : Scoped ((workloads first second).map Feed.contract) nodes := by
    rw [contracts]
    exact scope first second
  have constraints : (∀ f ∈ workloads first second, f.bridge = false → (1:ℕ) = 0) ↔
      first = true ∧ second = true := by
    cases first <;> cases second <;> decide +kernel
  rw [continuous_minimum h,contracts,and_iff_right (ends first second),constraints]
  change width first second ≤ k ∧ _ ↔ _
  rw [width_eq]
  cases first <;> cases second <;> simp

def timing : Timing := ⟨10,13,1,4⟩

def trace (useDual : Bool) :=
  [5,6,11,12].map (dispatch useDual timing)

theorem slots : timing.start = 6 ∧ timing.stop = 12 ∧ timing.width = 6 ∧
    trace false = [some .legacy,none,none,some .pqOnly] ∧
    trace true = [some .legacy,some .dual,some .dual,some .pqOnly] := by decide

/-- Six sends out of the 17 requested slots must wait on the unextended
link. Enabling the bridge permits a compliant choice for every slot. -/
theorem hold_exact (extended : Bool) (k : ℕ) :
    (∃ send, (oneHop 64496 1550 extended).Compliant timing send ∧
      (held send (Finset.range 17)).card ≤ k) ↔ (if extended then 0 else 6) ≤ k := by
  have ok : timing.Valid := by unfold Timing.Valid; decide
  have old : (oneHop 64496 1550 extended).passes .legacy = true := by cases extended <;> decide
  have new : (oneHop 64496 1550 extended).passes .pqOnly = true := by cases extended <;> decide
  have count : (unavoidable (oneHop 64496 1550 extended).bridge timing (Finset.range 17)).card =
      (if extended then 0 else 6) := by cases extended <;> decide +kernel
  rw [hold_budget_iff ok old new,count]

end NetworkPQC.Examples.Transit
