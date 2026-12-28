import Coupling
import ProbabilityExample

/-!
# From a joint event table to the availability of a BGPsec candidate

Keep both complete marginals fixed: a law of rollout orders, and a law
of outages. Only the dependence between them is varied. The general range concerns
a fixed prefix. For each of the two example order laws, one coupling
attains the lower endpoint at all five stages and another attains the
upper endpoint at all five stages.
-/

namespace Paper.Probability

open Finset NetworkPQC.Adoption
open Paper.ProbabilityExample hiding Law
set_option autoImplicit false

abbrev Order := List ℕ
abbrev Outage := Finset ℕ

def passes (m : ℕ) (o : Order) : Bool := Comparisons.works base 1 demand (extra m o)
def loseFour (Z : Outage) : Bool := decide (4 ∈ Z)
def onlyFour (Z : Outage) : Bool := decide (4 ∈ Z ∧ 1 ∉ Z)
def loseBoth (Z : Outage) : Bool := decide (4 ∈ Z ∧ 1 ∈ Z)
def live (m : ℕ) (z : Order × Outage) : Bool :=
  meetsAll ((base ∪ extra m z.1) \ z.2) 0 demand

variable (μ : Law Order) (ν : Law Outage)
    (scope : ∀ Z ∈ ν.states, Z ⊆ base) (m : ℕ)

theorem split_loss : ν.prob loseFour = ν.prob onlyFour + ν.prob loseBoth := by
  rw [Law.prob, Law.prob, Law.prob, ← sum_add_distrib]
  apply sum_congr rfl
  intro Z _
  by_cases a : 1 ∈ Z <;> by_cases b : 4 ∈ Z <;> simp [loseFour, onlyFour, loseBoth, a, b]

section AnyLaw
include scope

/-- The fallback works while 4 is up. If only 4 is down, the prefix
must contain 2 or 3. The two success events are disjoint. -/
theorem availability_identity {π : Law (Order × Outage)} (joint : μ.Couples ν π) :
    π.prob (live m) = 1 - ν.prob loseFour +
      π.prob (fun z => passes m z.1 && onlyFour z.2) := by
  rw [← joint.right loseFour, ← π.complement]
  unfold Law.prob
  rw [← sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨o,Z⟩ hz
  rw [joint.states] at hz
  have sub := scope Z (mem_product.mp hz).2
  have iff := actual_iff (extra m o) sub
  by_cases h : 4 ∈ Z
  · simp only [live, passes, iff, oneLoss_iff, onlyFour, loseFour,
      decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      h, true_and, not_true_eq_false, false_or, ↓reduceIte, zero_add]
    simp only [and_comm]
  · simp [live, iff, loseFour, onlyFour, h]

/-- The exact attainable interval for the sampled availability. No
independence between order and outage is assumed. -/
theorem availability_range (a : ℚ) :
    (∃ π, μ.Couples ν π ∧ π.prob (live m) = a) ↔
      1 - ν.prob loseFour + max 0 (μ.prob (passes m) + ν.prob onlyFour - 1) ≤ a ∧
      a ≤ 1 - ν.prob loseFour + min (μ.prob (passes m)) (ν.prob onlyFour) := by
  have eq := Law.joint_range μ ν (passes m) onlyFour (a - (1 - ν.prob loseFour))
  constructor
  · rintro ⟨π, j, h⟩
    rw [availability_identity μ ν scope m j] at h
    obtain ⟨lo,hi⟩ := eq.mp ⟨π,j,by linarith⟩
    constructor <;> linarith
  · rintro ⟨lo,hi⟩
    obtain ⟨π,j,out⟩ := eq.mpr ⟨by linarith,by linarith⟩
    exact ⟨π,j,by rw [availability_identity μ ν scope m j, out]; ring⟩

/-- A target holds for all dependencies exactly when it is at most
the lower endpoint of the attainable interval. -/
theorem guarantee_iff (goal : ℚ) :
    (∀ π, μ.Couples ν π → goal ≤ π.prob (live m)) ↔
      goal ≤ 1 - ν.prob loseFour + max 0 (μ.prob (passes m) + ν.prob onlyFour - 1) := by
  let lo := 1 - ν.prob loseFour + max 0 (μ.prob (passes m) + ν.prob onlyFour - 1)
  have bounds : max 0 (μ.prob (passes m) + ν.prob onlyFour - 1) ≤
      min (μ.prob (passes m)) (ν.prob onlyFour) := by
    obtain ⟨r0,r1⟩ := μ.bounds (passes m)
    obtain ⟨s0,s1⟩ := ν.bounds onlyFour
    apply max_le <;> apply le_min <;> linarith
  constructor
  · intro all
    obtain ⟨π,j,h⟩ := (availability_range μ ν scope m lo).mpr
      ⟨le_rfl, add_le_add_right bounds _⟩
    exact (all π j).trans_eq h
  · intro h π j
    exact h.trans ((availability_range μ ν scope m _).mp ⟨π,j,rfl⟩).1

/-- A joint outage sets an absolute ceiling. Every candidate requires
either 1 or 4. A fully robust prefix reaches the ceiling for every coupling. -/
theorem availability_limits {π : Law (Order × Outage)} (joint : μ.Couples ν π) :
    1 - ν.prob loseFour ≤ π.prob (live m) ∧
    π.prob (live m) ≤ 1 - ν.prob loseBoth ∧
    (μ.prob (passes m) = 1 → π.prob (live m) = 1 - ν.prob loseBoth) := by
  obtain ⟨lo,hi⟩ := (availability_range μ ν scope m _).mp ⟨π,joint,rfl⟩
  have nonneg := le_max_left (0 : ℚ) (μ.prob (passes m) + ν.prob onlyFour - 1)
  have positive := le_max_right (0 : ℚ) (μ.prob (passes m) + ν.prob onlyFour - 1)
  have upper := min_le_right (μ.prob (passes m)) (ν.prob onlyFour)
  have mass := split_loss ν
  refine ⟨by linarith, by linarith, fun ready => ?_⟩
  linarith

/-- Invert the product formula when the event "only 4 stops" can occur. -/
theorem product_threshold (g : ℚ) (pos : 0 < ν.prob onlyFour) :
    g ≤ (μ.product ν).prob (live m) ↔
      (g + ν.prob loseFour - 1) / ν.prob onlyFour ≤ μ.prob (passes m) := by
  rw [availability_identity μ ν scope m (Law.product_couples μ ν),
      Law.product_prob, div_le_iff₀ pos]
  constructor <;> intro hyp <;> linarith

/-- Above the no-backup baseline, the robust-placement probability must
cover the target plus the joint outage probability. This criterion is
necessary and sufficient when the coupling is unknown. -/
theorem worst_threshold (g : ℚ) (above : 1 - ν.prob loseFour < g) :
    (∀ π, μ.Couples ν π → g ≤ π.prob (live m)) ↔
      g + ν.prob loseBoth ≤ μ.prob (passes m) := by
  rw [guarantee_iff μ ν scope]
  have mass := split_loss ν
  rcases le_total (μ.prob (passes m) + ν.prob onlyFour - 1) 0 with h|h
  · rw [max_eq_left h]
    constructor <;> intro hyp <;> linarith
  · rw [max_eq_right h]
    constructor <;> intro hyp <;> linarith

end AnyLaw

/-- View the counts of the example as an exact law on the 24 orders. -/
def orderLaw (w : ProbabilityExample.Law) : Law Order where
  states := orders.toFinset
  mass o := (weight w o : ℚ) / allWeight w
  nonneg _ _ := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  total := by
    rw [← sum_div, ← Nat.cast_sum, List.sum_toFinset _ orders_exact.1]
    exact div_self (by cases w <;> decide +kernel : (allWeight w : ℚ) ≠ 0)

private theorem list_prob {I : Type} [DecidableEq I] (l : List I) (nd : l.Nodup)
    (f : I → Bool) (weight : I → ℕ) (total : ℕ) :
    (∑ i ∈ l.toFinset, if f i then (weight i : ℚ) / total else 0) =
      (((l.map fun i => if f i then weight i else 0).sum : ℕ) : ℚ) / total := by
  rw [← List.sum_toFinset _ nd, Nat.cast_sum, sum_div]
  exact sum_congr rfl fun i _ => by split <;> simp

theorem passes_eq (w : ProbabilityExample.Law) :
    (orderLaw w).prob (passes m) = R w m :=
  list_prob orders orders_exact.1 (passes m) (weight w) (allWeight w)

/-- Each of ASes 1 and 4 is unavailable in one window out of 100.
Their joint outage probability is 1/10,000. -/
def exampleLoss : Law Outage where
  states := {∅, {1}, {4}, {1,4}}
  mass Z := (if Z = ∅ then 9801 else if Z = base then 1 else 99 : ℚ) / 10000
  nonneg := by decide +kernel
  total := by decide +kernel

theorem example_scope : ∀ Z ∈ exampleLoss.states, Z ⊆ base := by decide +kernel
theorem example_rates : exampleLoss.prob loseFour = 1/100 ∧
    exampleLoss.prob onlyFour = 99/10000 ∧
    exampleLoss.prob (fun Z => decide (1 ∈ Z)) = 1/100 := by decide +kernel

/-- For any rollout law and the example outage law, invert the 99.75%
target both with and without order/outage independence. -/
theorem required_readiness :
    (9975/10000 ≤ (μ.product exampleLoss).prob (live m) ↔
        25/33 ≤ μ.prob (passes m)) ∧
    ((∀ π, μ.Couples exampleLoss π → 9975/10000 ≤ π.prob (live m)) ↔
        9976/10000 ≤ μ.prob (passes m)) := by
  have pos : 0 < exampleLoss.prob onlyFour := by rw [example_rates.2.1]; decide +kernel
  have above : 1 - exampleLoss.prob loseFour < 9975/10000 := by rw [example_rates.1]; decide +kernel
  have both : exampleLoss.prob loseBoth = 1/10000 := by decide +kernel
  rw [product_threshold μ _ example_scope m _ pos, worst_threshold μ _ example_scope m _ above,
      example_rates.1, example_rates.2.1, both,
      show ((9975/10000 + 1/100 - 1) / (99/10000) : ℚ) = 25/33 by decide +kernel,
      show (9975/10000 + 1/10000 : ℚ) = 9976/10000 by decide +kernel]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- The independent experiment in the CSV is the product coupling of
the two marginals used for the sharp interval below. -/
theorem product_value (w : ProbabilityExample.Law) :
    ((orderLaw w).product exampleLoss).prob (live m) = A w independent m := by
  rw [availability_identity _ _ example_scope _ (Law.product_couples _ _),
    Law.product_prob, passes_eq, example_rates.1, example_rates.2.1,
    availability_formula w (by decide : independent ≤ 100)]
  simp only [independent, Nat.cast_one]
  ring

/-- With the example's AS outage law, the endpoints are the same for
the two rollout laws. The formulas are defined on prefixes 0 through 4. -/
def lower (k : ℕ) : ℚ := if k ≤ 2 then 99/100 else 9999/10000
def upper (k : ℕ) : ℚ := if k = 0 then 99/100 else 9999/10000

theorem stage_range (w : ProbabilityExample.Law) (hm : m ≤ 4) (v : ℚ) :
    (∃ π, (orderLaw w).Couples exampleLoss π ∧ π.prob (live m) = v) ↔
      lower m ≤ v ∧ v ≤ upper m := by
  rw [availability_range _ _ example_scope, passes_eq, example_rates.1, example_rates.2.1]
  have ends :
      1 - 1/100 + max 0 (R w m + 99/10000 - 1) = lower m ∧
      1 - 1/100 + min (R w m) (99/10000) = upper m := by
    have point : R w m = (((List.range 5).map (R w))[m]?).getD 0 := by
      have inside : m < (List.range 5).length := by rw [List.length_range]; omega
      rw [List.getElem?_map, List.getElem?_eq_getElem inside, List.getElem_range]
      rfl
    rw [point]
    have cases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
    cases w
    · rw [robust_probabilities.1]
      rcases cases with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
    · rw [robust_probabilities.2]
      rcases cases with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  rw [ends.1, ends.2]

theorem one_addition_range (a : ℚ) :
    (∃ π, (orderLaw .weighted).Couples exampleLoss π ∧ π.prob (live 1) = a) ↔
      99/100 ≤ a ∧ a ≤ 9999/10000 :=
  stage_range 1 .weighted (by decide) a

theorem prefix_mono (π : Law (Order × Outage)) {i j : ℕ} (h : i ≤ j) :
    π.prob (live i) ≤ π.prob (live j) := by
  apply realized_mono (S := base) (ds := demand) π Prod.snd
      (X := fun z => extra i z.1) (Y := fun z => extra j z.1)
  intro z _ v hv
  exact List.mem_toFinset.mpr (List.take_subset_take_left z.1 h (List.mem_toFinset.mp hv))

/-- A single coupling for each entire curve suffices. The lower witness
is worst at m=2 and therefore worst at m=1. The upper witness is best
at m=1 and therefore best at m=2. Outside these stages the interval is
a singleton. These comparisons reuse one potential outage at all stages. -/
theorem common_extrema (w : ProbabilityExample.Law) :
    (∃ π, (orderLaw w).Couples exampleLoss π ∧
      ∀ k ≤ 4, π.prob (live k) = lower k) ∧
    (∃ π, (orderLaw w).Couples exampleLoss π ∧
      ∀ k ≤ 4, π.prob (live k) = upper k) := by
  constructor
  · obtain ⟨π, law, atTwo⟩ := (stage_range 2 w (by decide) (lower 2)).mpr (by decide +kernel)
    refine ⟨π,law,fun k hk => ?_⟩
    have bounds := (stage_range k w hk _).mp ⟨π,law,rfl⟩
    apply le_antisymm _ bounds.1
    by_cases le : k ≤ 2
    · have step := (prefix_mono π le).trans_eq atTwo
      simpa [lower,le] using step
    · have same : upper k = lower k := by simp [upper,lower,le,show k ≠ 0 by omega]
      exact bounds.2.trans_eq same
  · obtain ⟨π, law, atOne⟩ := (stage_range 1 w (by decide) (upper 1)).mpr (by decide +kernel)
    refine ⟨π,law,fun k hk => ?_⟩
    have bounds := (stage_range k w hk _).mp ⟨π,law,rfl⟩
    apply le_antisymm bounds.2
    by_cases zero : k = 0
    · subst k
      exact bounds.1
    · have step := atOne.symm.trans_le (prefix_mono π (show 1 ≤ k by omega))
      simpa [upper,zero] using step

/-- Keeping both marginals, three additions are necessary and sufficient
for a 99.75% target robust to the choice of coupling, for either order law. -/
theorem robust_target_iff (w : ProbabilityExample.Law) (hm : m ≤ 4) :
    (∀ π, (orderLaw w).Couples exampleLoss π → 9975/10000 ≤ π.prob (live m)) ↔
      3 ≤ m := by
  constructor
  · obtain ⟨π,law,worst⟩ := (common_extrema w).1
    intro all
    have h := (all π law).trans_eq (worst m hm)
    by_contra small
    rw [lower, ite_eq_left (show m ≤ 2 by omega)] at h
    exact (by decide +kernel : ¬(9975/10000 : ℚ) ≤ 99/100) h
  · intro large π law
    apply le_trans _ ((stage_range m w hm _).mp ⟨π,law,rfl⟩).1
    rw [lower, ite_eq_right (show ¬m ≤ 2 by omega)]
    decide +kernel

end Paper.Probability
