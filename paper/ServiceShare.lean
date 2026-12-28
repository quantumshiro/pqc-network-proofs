import ParallelServices

/-!
# Fraction of services passing and the tail of the failure count

The expectation uses only the full one-service marginals. Markov's
inequality bounds the chance that at least k experiments fail together.
For equal local success probabilities we construct a joint law attaining
that upper bound for each 1 ≤ k ≤ d. Complementation and interpolation
give the exact range of rational probabilities for a fixed count or
share threshold. Different services may have different outcome types,
support sizes and internal probabilities.
-/

namespace Paper.ServiceShare

open Finset Paper.Probability Paper.ParallelServices

set_option autoImplicit false

variable {d : ℕ} {Ω : Fin d → Type}

section Statistics

variable (μ : ∀ i, Law (Ω i)) (E : ∀ i, Ω i → Bool) (π : Law (∀ i, Ω i))

/-- Failure is local to one service. Its internal test may involve
several demands. Each service contributes at most one failure. -/
def failed (z : ∀ i, Ω i) : Finset (Fin d) :=
  univ.filter fun i => E i (z i) = false

def tail (k : ℕ) (z : ∀ i, Ω i) : Bool :=
  decide (k ≤ (failed E z).card)

/-- Fraction of services passing in one outcome. Interpret for d > 0. -/
def share (z : ∀ i, Ω i) : ℚ := 1 - (failed E z).card / (d : ℚ)

def expectedFailures : ℚ :=
  ∑ z ∈ π.states, π.mass z * (failed E z).card

def meanShare : ℚ :=
  ∑ z ∈ π.states, π.mass z * share E z

theorem failed_iff (z : ∀ i, Ω i) (i : Fin d) :
    i ∈ failed E z ↔ E i (z i) = false := by
  simp [failed]

theorem all_iff (z : ∀ i, Ω i) :
    every E z = true ↔ (failed E z).card = 0 := by
  rw [every_iff, card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  simp [failed_iff]

/-- The count expectation is invariant under changes to dependence. -/
theorem expected_eq (marg : Marginals μ π) :
    expectedFailures E π = ∑ i, (1 - (μ i).prob (E i)) := by
  calc
    _ = ∑ z ∈ π.states, ∑ i, if E i (z i) = false then π.mass z else 0 := by
      apply sum_congr rfl
      intro z _
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      rfl
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      have h := (marg i (fun x => !E i x)).trans ((μ i).complement (E i))
      simpa only [Law.prob, Bool.not_eq_true'] using h

theorem mean_failures : meanShare E π = 1 - expectedFailures E π / d := by
  simp only [meanShare, share, expectedFailures, mul_sub, mul_one, ← mul_div_assoc,
    sum_sub_distrib, ← sum_div, π.total]

theorem mean_eq (pos : 0 < d) (marg : Marginals μ π) :
    meanShare E π = (∑ i, (μ i).prob (E i)) / d := by
  have nz : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr pos.ne'
  rw [mean_failures, expected_eq μ E π marg, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, sub_div, div_self nz]
  ring

theorem mean_common (pos : 0 < d) (marg : Marginals μ π) {r : ℚ}
    (rate : ∀ i, (μ i).prob (E i) = r) : meanShare E π = r := by
  have nz : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr pos.ne'
  rw [mean_eq μ E π pos marg]
  simp only [rate, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel_left₀ _ nz]

theorem tail_above {k : ℕ} (above : d < k) : π.prob (tail E k) = 0 := by
  apply sum_eq_zero
  intro z _
  have cap : (failed E z).card ≤ d := by simpa using card_le_univ (failed E z)
  exact ite_eq_right (by simp [tail, not_le.mpr (cap.trans_lt above)])

/-- No independence or identical local rates are required. -/
theorem markov (marg : Marginals μ π) {k : ℕ} (pos : 0 < k) :
    π.prob (tail E k) ≤ min 1 ((∑ i, (1 - (μ i).prob (E i))) / k) := by
  refine le_min (π.bounds _).2 ?_
  rw [← expected_eq μ E π marg, le_div_iff₀ (Nat.cast_pos.mpr pos), Law.prob, sum_mul]
  apply sum_le_sum
  intro z hz
  split
  · rename_i pass
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (of_decide_eq_true pass)) (π.nonneg z hz)
  · rw [zero_mul]
    exact mul_nonneg (π.nonneg z hz) (Nat.cast_nonneg _)

theorem markov_common (marg : Marginals μ π) {k : ℕ} (pos : 0 < k) {r : ℚ}
    (rate : ∀ i, (μ i).prob (E i) = r) :
    π.prob (tail E k) ≤ min 1 (d * (1-r) / k) := by
  simpa only [rate, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    using markov μ E π marg pos

end Statistics

section Conditioning

variable {W : Type} (P : Law W) (A D : W → Bool)

/-- Keep the original state set to simplify mixture sums. A null event
can use the original law as a placeholder, since its weight is zero. -/
private def condition : Law W where
  states := P.states
  mass z := if 0 < P.prob A then (if A z then P.mass z else 0) / P.prob A else P.mass z
  nonneg z hz := by
    split
    · exact div_nonneg (by split; exact P.nonneg _ hz; exact le_rfl) (P.bounds A).1
    · exact P.nonneg _ hz
  total := by
    by_cases pos : 0 < P.prob A
    · simp only [ite_eq_left pos, ← sum_div]
      exact div_self pos.ne'
    · simp only [ite_eq_right pos, P.total]

private theorem condition_mass (pos : 0 < P.prob A) {z : W}
    (hz : 0 < (condition P A).mass z) : A z = true := by
  by_contra no
  simp [condition, pos, no] at hz

private theorem condition_prob :
    P.prob A * (condition P A).prob D = P.prob (fun z => A z && D z) := by
  by_cases pos : 0 < P.prob A
  · change P.prob A * (∑ z ∈ P.states, if D z then (condition P A).mass z else 0) = _
    rw [mul_sum]
    apply sum_congr rfl
    intro z _
    by_cases a : A z <;> by_cases b : D z <;> simp [condition, pos, a, b]
    exact mul_div_cancel₀ _ pos.ne'
  · have zero := le_antisymm (le_of_not_gt pos) (P.bounds A).1
    rw [zero, zero_mul]
    exact le_antisymm (P.bounds _).1
      (((P.frechet A D).2.trans (min_le_left _ _)).trans_eq zero)

private theorem condition_restore :
    (1 - P.prob A) * (condition P (fun z => !A z)).prob D +
      P.prob A * (condition P A).prob D = P.prob D := by
  rw [← P.complement, condition_prob, condition_prob]
  simp only [Law.prob, ← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  by_cases a : A z <;> simp [a]

private theorem witness_mass {z : W} (hz : z ∈ P.states) (pos : 0 < P.mass z)
    (ok : A z = true) : 0 < P.prob A := by
  have nonneg (w : W) (hw : w ∈ P.states) : 0 ≤ if A w then P.mass w else 0 := by
    split
    · exact P.nonneg w hw
    · exact le_rfl
  exact lt_of_lt_of_le (by simpa only [ok, ite_true] using pos)
    (single_le_sum nonneg hz)

private theorem weighted_cases (a b : ℚ) :
    ∑ z ∈ P.states, P.mass z * (if A z then a else b) =
      P.prob A * a + (1-P.prob A) * b := by
  rw [← P.complement, Law.prob, Law.prob, sum_mul, sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun z _ => by by_cases ok : A z <;> simp [ok]

end Conditioning

section Lift

variable {W : Type} (μ : ∀ i, Law (Ω i)) (E : ∀ i, Ω i → Bool)
  (P : Law W) (mask : W → Finset (Fin d))

/-- Once M has been chosen, draw each local outcome from the requested
class using its own original probabilities within that class. -/
private def restricted (M : Finset (Fin d)) (i : Fin d) : Law (Ω i) :=
  condition (μ i) (fun x => if i ∈ M then !E i x else E i x)

private def lift : Law (∀ i, Ω i) where
  states := (independent μ).states
  mass z := ∑ w ∈ P.states, P.mass w * (independent (restricted μ E (mask w))).mass z
  nonneg z hz := sum_nonneg fun w hw => mul_nonneg (P.nonneg _ hw)
    ((independent (restricted μ E (mask w))).nonneg z hz)
  total := by
    rw [sum_comm]
    refine Eq.trans ?_ P.total
    apply sum_congr rfl
    intro w _
    rw [← mul_sum]
    exact (congrArg (P.mass w * ·) (independent (restricted μ E (mask w))).total).trans (mul_one _)

private theorem lift_prob (D : (∀ i, Ω i) → Bool) :
    (lift μ E P mask).prob D =
      ∑ w ∈ P.states, P.mass w * (independent (restricted μ E (mask w))).prob D := by
  change _ = ∑ w ∈ P.states, P.mass w * ∑ z ∈ (independent μ).states,
    if D z then (independent (restricted μ E (mask w))).mass z else 0
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  by_cases ok : D z <;> simp [ok, lift]

variable (rates : ∀ i, P.prob (fun w => decide (i ∈ mask w)) = 1 - (μ i).prob (E i))
include rates

private theorem lift_marginals : Marginals μ (lift μ E P mask) := by
  intro i D
  rw [lift_prob]
  let A := fun w => decide (i ∈ mask w)
  let a := (condition (μ i) (fun x => !E i x)).prob D
  let b := (condition (μ i) (E i)).prob D
  trans ∑ w ∈ P.states, P.mass w * (if A w then a else b)
  · apply sum_congr rfl
    intro w _
    rw [independent_marginals (restricted μ E (mask w)) i D]
    by_cases h : i ∈ mask w <;> simp [A,a,b,restricted,h]
  rw [weighted_cases P A, show P.prob A = _ from rates i,
    show 1 - (1 - (μ i).prob (E i)) = (μ i).prob (E i) by ring]
  exact condition_restore _ _ _

/-- Positive weight of a mask implies positive local class probabilities.
Consequently the arbitrary placeholder for a null class is never used. -/
private theorem class_positive {w : W} (hw : w ∈ P.states) (pw : 0 < P.mass w)
    (i : Fin d) :
    0 < (μ i).prob (fun x => if i ∈ mask w then !E i x else E i x) := by
  let A := fun v => decide (i ∈ mask v)
  have marginal : P.prob A = _ := rates i
  by_cases mem : i ∈ mask w
  · simp only [mem, ite_true, Law.complement, ← marginal]
    exact witness_mass P A hw pw (by simp [A,mem])
  · have valid := witness_mass P (fun v => !A v) hw pw (by simp [A,mem])
    rw [P.complement,marginal] at valid
    simp only [ite_eq_right mem]
    linarith

private theorem lift_masks (D : Finset (Fin d) → Bool) :
    (lift μ E P mask).prob (fun z => D (failed E z)) = P.prob (fun w => D (mask w)) := by
  rw [lift_prob]
  apply sum_congr rfl
  intro w hw
  rcases (P.nonneg w hw).eq_or_lt with zero | pos
  · simp [← zero]
  let ν := independent (restricted μ E (mask w))
  have agree (z) (hz : z ∈ ν.states) (p : 0 < ν.mass z) : failed E z = mask w := by
    ext i
    rw [failed_iff]
    have nz : 0 < (restricted μ E (mask w) i).mass (z i) := by
      have ne : (restricted μ E (mask w) i).mass (z i) ≠ 0 :=
        fun h => p.ne' (prod_eq_zero (mem_univ i) h)
      exact lt_of_le_of_ne ((restricted μ E (mask w) i).nonneg _ (Fintype.mem_piFinset.mp hz i))
        ne.symm
    have ok := condition_mass _ _ (class_positive μ E P mask rates hw pos i) nz
    by_cases h : i ∈ mask w <;> simp [h] at ok ⊢ <;> exact ok
  have point : ν.prob (fun z => D (failed E z)) = if D (mask w) then 1 else 0 := by
    trans ∑ z ∈ ν.states, if D (mask w) then ν.mass z else 0
    · apply sum_congr rfl
      intro z hz
      rcases (ν.nonneg z hz).eq_or_lt with zero | p
      · simp [← zero]
      · simp only [agree z hz p]
    · rw [sum_ite_irrel, ν.total, sum_const_zero]
  change P.mass w * ν.prob _ = _
  rw [point]
  split <;> simp

/-- Any distribution of failure sets with the right inclusion rates
can be realized while preserving every event of each original law. -/
theorem realize_mask :
    ∃ π, Marginals μ π ∧ ∀ D : Finset (Fin d) → Bool,
      π.prob (fun z => D (failed E z)) = P.prob (fun w => D (mask w)) :=
  ⟨lift μ E P mask, lift_marginals μ E P mask rates, lift_masks μ E P mask rates⟩

end Lift

section Mixtures

variable {W : Type} [DecidableEq W] (P Q : Law W) (p : ℚ) (hp : 0 ≤ p ∧ p ≤ 1)

private theorem zero_extend {s : Finset W} (sub : P.states ⊆ s) (f : W → ℚ) :
    (∑ w ∈ s, if w ∈ P.states then f w else 0) = ∑ w ∈ P.states, f w := by
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr sub]

/-- Outside its state set a law need not assign mass zero. Explicitly
extend both laws by zero before taking the convex combination. -/
private def mix : Law W where
  states := P.states ∪ Q.states
  mass w := (if w ∈ P.states then P.mass w else 0) * p +
    (if w ∈ Q.states then Q.mass w else 0) * (1-p)
  nonneg w _ := add_nonneg
    (mul_nonneg (by split; exact P.nonneg _ ‹_›; exact le_rfl) hp.1)
    (mul_nonneg (by split; exact Q.nonneg _ ‹_›; exact le_rfl) (sub_nonneg.mpr hp.2))
  total := by
    rw [sum_add_distrib, ← sum_mul, ← sum_mul, zero_extend P subset_union_left,
      zero_extend Q subset_union_right, P.total, Q.total]
    ring

private theorem mix_prob (D : W → Bool) :
    (mix P Q p hp).prob D = P.prob D * p + Q.prob D * (1-p) := by
  have left : P.states ⊆ P.states ∪ Q.states := subset_union_left
  have right : Q.states ⊆ P.states ∪ Q.states := subset_union_right
  rw [Law.prob, Law.prob, Law.prob, ← zero_extend P left, ← zero_extend Q right,
    sum_mul, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro w _
  by_cases ok : D w <;> simp [mix,ok]

end Mixtures

section Masks

open Paper.Strata (draw draw_prob)

/-- Pick a uniform set of k or l failures with respective probabilities
p and 1-p. The probabilities inside each class of local outcomes are
restored exactly. This witnesses an entire distribution of the count. -/
theorem two_counts (μ : ∀ i, Law (Ω i)) (E : ∀ i, Ω i → Bool)
    {k l : ℕ} (hk : k ≤ d) (hl : l ≤ d) {p : ℚ} (hp : 0 ≤ p ∧ p ≤ 1)
    (rates : ∀ i, 1 - (μ i).prob (E i) = (k : ℚ)/d * p + (l : ℚ)/d * (1-p)) :
    ∃ π, Marginals μ π ∧ ∀ D : ℕ → Bool,
      π.prob (fun z => D (failed E z).card) =
        (if D k then 1 else 0) * p + (if D l then 1 else 0) * (1-p) := by
  have capk : k ≤ (univ : Finset (Fin d)).card := by simpa using hk
  have capl : l ≤ (univ : Finset (Fin d)).card := by simpa using hl
  let L := draw univ k capk
  let R := draw univ l capl
  let P := mix L R p hp
  have marg (i : Fin d) :
      P.prob (fun z => decide (i ∈ z)) = 1 - (μ i).prob (E i) := by
    unfold P
    rw [rates i, mix_prob,
        show L.prob (fun s => decide (i ∈ s)) = (k : ℚ)/d by
          simpa using draw_prob (mem_univ i) capk,
        show R.prob (fun s => decide (i ∈ s)) = (l : ℚ)/d by
          simpa using draw_prob (mem_univ i) capl]
  obtain ⟨π, hπ, real⟩ := realize_mask μ E P id marg
  refine ⟨π, hπ, ?_⟩
  intro D
  have fixed {a : ℕ} (cap : a ≤ (univ : Finset (Fin d)).card) :
      (draw univ a cap).prob (fun s => D s.card) = if D a then 1 else 0 := by
    trans (draw univ a cap).prob (fun _ => D a)
    · apply Law.prob_congr
      intro s hs
      exact congrArg D (mem_powersetCard.mp hs).2
    · by_cases ok : D a <;> simp [Law.prob,ok,Law.total]
  refine (real (fun s => D s.card)).trans ?_
  change P.prob (fun s => D s.card) = _
  unfold P L R
  rw [mix_prob, fixed capk, fixed capl]

end Masks

/-- Sharp for every fixed threshold k in 1..d, with equal success rates
but otherwise arbitrary local laws. The witnessing dependence can vary
with k. Outside this range see tail_above. -/
theorem sharp (μ : ∀ i, Law (Ω i)) (E : ∀ i, Ω i → Bool)
    {k : ℕ} (pos : 0 < k) (kd : k ≤ d)
    {r : ℚ} (rate : ∀ i, (μ i).prob (E i) = r) :
    ∃ π, Marginals μ π ∧ π.prob (tail E k) = min 1 (d * (1-r) / k) := by
  let i : Fin d := ⟨0,pos.trans_le kd⟩
  have h := (μ i).bounds (E i)
  rw [rate] at h
  let q := 1-r
  have hq : 0 ≤ q ∧ q ≤ 1 := ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩
  let b : ℚ := (k : ℚ)/d
  have good : 0 < b := div_pos (Nat.cast_pos.mpr pos) (Nat.cast_pos.mpr (pos.trans_le kd))
  have ratio : (d : ℚ)*q/k = q/b := by
    unfold b
    rw [div_div_eq_mul_div, mul_comm q]
  change ∃ π, Marginals μ π ∧ π.prob (tail E k) = min 1 (d*q/k)
  rw [ratio]
  rcases le_or_gt q b with low | high
  · -- With probability q/b exactly k fail. Otherwise all pass.
    have hp : 0 ≤ q/b ∧ q/b ≤ 1 :=
      ⟨div_nonneg hq.1 good.le, (div_le_one good).mpr low⟩
    have localRate (j : Fin d) :
        1 - (μ j).prob (E j) = (k : ℚ)/d * (q/b) + (↑(0 : ℕ) : ℚ)/d * (1-q/b) := by
      rw [rate, Nat.cast_zero, zero_div, zero_mul, add_zero]
      exact (mul_div_cancel₀ q good.ne').symm
    obtain ⟨π,marg,hit⟩ := two_counts μ E kd (Nat.zero_le _) hp localRate
    refine ⟨π,marg,(hit (fun n => decide (k ≤ n))).trans ?_⟩
    simp [min_eq_right hp.2, not_le.mpr pos]
  · -- The mean exceeds k. Use k and d failures, never fewer than k.
    have denom : 0 < 1-b := sub_pos.mpr (high.trans_le hq.2)
    let p := (1-q)/(1-b)
    have hp : 0 ≤ p ∧ p ≤ 1 := ⟨div_nonneg (sub_nonneg.mpr hq.2) denom.le,
      (div_le_one denom).mpr (sub_le_sub_left high.le _)⟩
    have localRate (j : Fin d) :
        1 - (μ j).prob (E j) = (k : ℚ)/d * p + (d : ℚ)/d * (1-p) := by
      rw [rate, div_self (Nat.cast_ne_zero.mpr (pos.trans_le kd).ne'), one_mul]
      have eq : (1-b)*p = 1-q := mul_div_cancel₀ _ denom.ne'
      change q = b*p + (1-p)
      linarith
    obtain ⟨π,marg,hit⟩ := two_counts μ E kd (le_refl d) hp localRate
    refine ⟨π,marg,(hit (fun n => decide (k ≤ n))).trans ?_⟩
    simp [kd,min_eq_left ((one_le_div good).mpr high.le)]

section Range

variable (μ : ∀ i, Law (Ω i)) (E : ∀ i, Ω i → Bool)

/-- The attainable probabilities of any event form an interval over
the rationals when the complete marginal laws are held fixed. -/
theorem interpolate (D : (∀ i, Ω i) → Bool) {a x b : ℚ}
    (left : ∃ π, Marginals μ π ∧ π.prob D = a)
    (right : ∃ π, Marginals μ π ∧ π.prob D = b) (between : a ≤ x ∧ x ≤ b) :
    ∃ π, Marginals μ π ∧ π.prob D = x := by
  classical
  rcases (between.1.trans between.2).eq_or_lt with eq | lt
  · rwa [show x = a from le_antisymm (between.2.trans_eq eq.symm) between.1]
  obtain ⟨L,hL,eL⟩ := left
  obtain ⟨R,hR,eR⟩ := right
  let p := (x-a)/(b-a)
  have pos := sub_pos.mpr lt
  have hp : 0 ≤ p ∧ p ≤ 1 := ⟨div_nonneg (sub_nonneg.mpr between.1) pos.le,
    (div_le_one pos).mpr (sub_le_sub_right between.2 a)⟩
  refine ⟨mix R L p hp, ?_, ?_⟩
  · intro i F
    rw [mix_prob,hR,hL]
    ring
  · rw [mix_prob,eR,eL]
    have eq : (b-a)*p = x-a := mul_div_cancel₀ _ pos.ne'
    linarith only [eq]

theorem count_partition (z : ∀ i, Ω i) :
    (failed E z).card + (failed (fun i w => !E i w) z).card = d := by
  simpa [failed] using card_filter_add_card_filter_not (s := univ) (fun i => E i (z i) = false)

theorem dual_tail {k : ℕ} (kd : k ≤ d) :
    tail (fun i w => !E i w) (d-k+1) = fun z => !(tail E k z) := by
  funext z
  have count := count_partition E z
  rw [Bool.eq_iff_iff]
  simp only [tail, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

/-- Exact interval for a fixed count threshold. Apply Markov twice,
counting failures and successes respectively. The two endpoint laws
may differ. Every rational value between them is feasible. -/
theorem tail_range {k : ℕ} (pos : 0 < k) (kd : k ≤ d)
    {r : ℚ} (rate : ∀ i, (μ i).prob (E i) = r) (x : ℚ) :
    (∃ π, Marginals μ π ∧ π.prob (tail E k) = x) ↔
      1 - min 1 ((d : ℚ) * r / (d-k+1 : ℕ)) ≤ x ∧ x ≤ min 1 (d * (1-r) / k) := by
  have dual (i : Fin d) : (μ i).prob (fun w => !E i w) = 1-r := by
    rw [Law.complement, rate]
  have pos' : 0 < d-k+1 := by omega
  constructor
  · rintro ⟨π,marg,rfl⟩
    refine ⟨?_,markov_common μ E π marg pos rate⟩
    have bound := markov_common μ (fun i w => !E i w) π marg pos' dual
    rw [dual_tail E kd, π.complement, sub_sub_cancel] at bound
    linarith only [bound]
  · intro between
    refine interpolate μ (tail E k) ?_ (sharp μ E pos kd rate) between
    obtain ⟨π,marg,hit⟩ := sharp μ (fun i w => !E i w) pos' (by omega) dual
    rw [dual_tail E kd, π.complement, sub_sub_cancel] at hit
    exact ⟨π, marg, by linarith only [hit]⟩

/-- At least q of the services pass in the same outcome. -/
def attains (q : ℚ) (z : ∀ i, Ω i) : Bool := decide (q ≤ share E z)

/-- Maximum number of failures compatible with a target in [0,1]. -/
def allowance (d : ℕ) (q : ℚ) : ℕ := ⌊(1-q) * d⌋₊

theorem attains_iff (pos : 0 < d) {q : ℚ} (hq : q ≤ 1) (z : ∀ i, Ω i) :
    attains E q z = true ↔ (failed E z).card ≤ allowance d q := by
  have nz : 0 < (d : ℚ) := Nat.cast_pos.mpr pos
  rw [attains, decide_eq_true_eq, share, le_sub_comm, div_le_iff₀ nz, allowance,
    Nat.le_floor_iff (mul_nonneg (sub_nonneg.mpr hq) nz.le)]

theorem attains_complement (pos : 0 < d) {q : ℚ} (hq : q ≤ 1) :
    attains E q = fun z => !(tail E (allowance d q + 1) z) := by
  funext z
  rw [Bool.eq_iff_iff, attains_iff E pos hq]
  simp only [Bool.not_eq_true', tail, decide_eq_false_iff_not]
  omega

/-- Exact range for the chance of reaching a positive service target q.
With q = 1 the event is full coverage. Smaller q allows a finite number
of misses, rounding down the failure allowance. -/
theorem attains_range (pos : 0 < d) {q : ℚ} (hq : 0 < q ∧ q ≤ 1)
    {r : ℚ} (rate : ∀ i, (μ i).prob (E i) = r) (x : ℚ) :
    (∃ π, Marginals μ π ∧ π.prob (attains E q) = x) ↔
      1 - min 1 ((d : ℚ) * (1-r) / (allowance d q + 1 : ℕ)) ≤ x ∧
        x ≤ min 1 ((d : ℚ) * r / (d - allowance d q : ℕ)) := by
  have nz : 0 < (d : ℚ) := Nat.cast_pos.mpr pos
  have cap : allowance d q < d := by
    rw [allowance, Nat.floor_lt (mul_nonneg (sub_nonneg.mpr hq.2) nz.le)]
    exact mul_lt_of_lt_one_left nz (sub_lt_self _ hq.1)
  have eq : attains E q = tail (fun i w => !E i w) (d - allowance d q) := by
    funext z
    rw [Bool.eq_iff_iff, attains_iff E pos hq.2, tail, decide_eq_true_eq]
    have count := count_partition E z
    omega
  have dual (i : Fin d) : (μ i).prob (fun w => !E i w) = 1-r := by
    rw [Law.complement, rate]
  rw [eq, tail_range μ _ (Nat.sub_pos_of_lt cap) (Nat.sub_le ..) dual,
    sub_sub_cancel, Nat.sub_sub_self cap.le]

end Range

namespace Example

open Paper.ParallelServices.Example (laws event probability success)
open Paper.Scale (Loss)

/-- Each service must satisfy both demands in the original outage model.
Counting services therefore differs from counting demands or ASes. -/
def checks (d : ℕ) (_ : Fin d) := success

theorem local_rate (d : ℕ) (i : Fin d) :
    (laws d i).prob (checks d i) = 9999/10000 := probability

theorem event_iff {d : ℕ} (z : Fin d → Loss) :
    event d z = true ↔ (failed (checks d) z).card = 0 := by
  rw [event, covered_eq]
  exact all_iff (checks d) z

/-- At least 99.9% of services pass in the same window. -/
def target := attains (checks 111111) (999/1000)

theorem target_allowance : allowance 111111 (999/1000) = 111 := by
  rw [allowance, Nat.floor_eq_iff' (by decide : (111 : ℕ) ≠ 0)]
  decide +kernel

theorem target_iff (z : Fin 111111 → Loss) :
    target z = true ↔ (failed (checks 111111) z).card ≤ 111 := by
  rw [target, attains_iff _ (by decide) (by decide +kernel), target_allowance]

theorem target_complement :
    target = fun z => !(tail (checks 111111) 112 z) := by
  rw [target, attains_complement _ (by decide) (by decide +kernel), target_allowance]

theorem large_mean (π : Law (Fin 111111 → Loss)) (marg : Marginals (laws 111111) π) :
    expectedFailures (checks 111111) π = 111111/10000 ∧
      meanShare (checks 111111) π = 9999/10000 := by
  refine ⟨?_, mean_common _ _ _ (by decide) marg (local_rate _)⟩
  rw [expected_eq _ _ _ marg]
  simp only [local_rate, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  decide +kernel

theorem large_bound (π : Law (Fin 111111 → Loss)) (marg : Marginals (laws 111111) π) :
    π.prob (tail (checks 111111) 112) ≤ 111111/1120000 :=
  (markov_common _ _ _ marg (by decide) (local_rate _)).trans_eq (by decide +kernel)

theorem large_sharp :
    ∃ π, Marginals (laws 111111) π ∧ π.prob (tail (checks 111111) 112) = 111111/1120000 := by
  obtain ⟨π, marg, hit⟩ := sharp (laws 111111) (checks 111111) (k := 112)
    (by decide) (by decide) (local_rate _)
  exact ⟨π, marg, hit.trans (by decide +kernel)⟩

/-- The exact minimum is about 90.08%. This is a probability of meeting
a fraction in one window. The mean fraction across windows is 99.99%. -/
theorem large_target :
    (∀ π, Marginals (laws 111111) π → 1008889/1120000 ≤ π.prob target) ∧
      ∃ π, Marginals (laws 111111) π ∧ π.prob target = 1008889/1120000 := by
  rw [target_complement]
  constructor
  · intro π marg
    rw [π.complement]
    linarith only [large_bound π marg]
  · obtain ⟨π,marg,hit⟩ := large_sharp
    refine ⟨π,marg,?_⟩
    rw [π.complement, hit]
    decide +kernel

/-- Every rational probability in this interval can occur under the
same fifteen-state local outage distributions. -/
theorem large_target_range (x : ℚ) :
    (∃ π, Marginals (laws 111111) π ∧ π.prob target = x) ↔
      1008889/1120000 ≤ x ∧ x ≤ 1 := by
  rw [target, attains_range _ _ (by decide) (by decide +kernel) (local_rate _) x,
    target_allowance]
  rw [show 1 - min 1 ((↑(111111 : ℕ) : ℚ) * (1 - 9999/10000) / (111 + 1 : ℕ)) =
        1008889/1120000 by decide +kernel,
      show min 1 ((↑(111111 : ℕ) : ℚ) * (9999/10000) / (111111 - 111 : ℕ)) =
        1 by decide +kernel]

/-- Choose 11 or 12 failures uniformly conditional on their count. Every positive-probability
window misses full coverage but meets the 99.9% target. Each service
retains its entire original fifteen-state law. -/
theorem balanced :
    ∃ π, Marginals (laws 111111) π ∧ π.prob (event 111111) = 0 ∧
      π.prob target = 1 ∧ meanShare (checks 111111) π = 9999/10000 := by
  obtain ⟨π, marg, hit⟩ := two_counts (laws 111111) (checks 111111)
    (k := 12) (l := 11) (p := 1111/10000) (by decide) (by decide) (by decide +kernel)
    (fun i => by rw [local_rate]; decide +kernel)
  refine ⟨π, marg, ?_, ?_, (large_mean π marg).2⟩
  · have eq : event 111111 = fun z => decide ((failed (checks 111111) z).card = 0) := by
      funext z
      rw [Bool.eq_iff_iff, event_iff, decide_eq_true_eq]
    rw [eq]
    exact (hit (fun n => decide (n = 0))).trans (by decide +kernel)
  · have eq : target = fun z => decide ((failed (checks 111111) z).card ≤ 111) := by
      funext z
      rw [Bool.eq_iff_iff, target_iff, decide_eq_true_eq]
    rw [eq]
    exact (hit (fun n => decide (n ≤ 111))).trans (by decide +kernel)

end Example

end Paper.ServiceShare
