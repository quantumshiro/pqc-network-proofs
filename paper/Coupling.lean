import Probability

/-!
# Sharp two-event bounds with fixed finite marginals

First choose the four masses of the Boolean event table. Within each
cell, use the conditional laws of the two inputs. This preserves the
entire given marginals, not just the two success probabilities. The
construction also handles events of probability zero and one.
-/

namespace Paper.Probability.Law

open Finset
set_option autoImplicit false

variable {I J : Type} (μ : Law I) (ν : Law J) (E : I → Bool) (F : J → Bool)

/-- A joint law of two outcomes whose marginals are specified in full. -/
structure Couples (π : Law (I × J)) : Prop where
  states : π.states = μ.states ×ˢ ν.states
  left : ∀ e, π.prob (fun z => e z.1) = μ.prob e
  right : ∀ f, π.prob (fun z => f z.2) = ν.prob f

/-- Conditional mass within the event class of i. Rational division
by zero gives zero. Such classes carry no mass in the four-cell table. -/
private def withinClass (i : I) : ℚ :=
  μ.mass i / (if E i then μ.prob E else 1 - μ.prob E)

private theorem within_nonneg (i) (hi : i ∈ μ.states) : 0 ≤ withinClass μ E i := by
  apply div_nonneg (μ.nonneg i hi)
  split
  · exact (μ.bounds E).1
  · exact sub_nonneg.mpr (μ.bounds E).2

private theorem restore (i) (hi : i ∈ μ.states) :
    withinClass μ E i * (if E i then μ.prob E else 1 - μ.prob E) = μ.mass i := by
  rcases (μ.nonneg i hi).eq_or_lt with h | h
  · simp [withinClass, ← h]
  apply div_mul_cancel₀
  split
  · next e =>
      intro zero
      have one : μ.prob (fun j => !E j) = 1 := by rw [complement, zero, sub_zero]
      have neg := (μ.prob_one_iff _).mp one i hi h
      simp [e] at neg
  · next e =>
      exact fun zero => e ((μ.prob_one_iff E).mp (sub_eq_zero.mp zero).symm i hi h)

private theorem distribute (g : Bool → ℚ)
    (empty : μ.prob E = 0 → g true = 0) (full : μ.prob E = 1 → g false = 0) :
    ∑ i ∈ μ.states, withinClass μ E i * g (E i) = g true + g false := by
  calc
    _ = μ.prob E * (g true / μ.prob E) +
        μ.prob (fun i => !E i) * (g false / (1 - μ.prob E)) := by
      rw [prob, prob, sum_mul, sum_mul, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      cases h : E i <;> simp [withinClass, h, prob, div_mul_eq_mul_div, ← mul_div_assoc]
    _ = g true + g false := by
      rw [complement]
      congr 1
      · by_cases h : μ.prob E = 0
        · simp [h, empty h]
        · exact mul_div_cancel₀ _ h
      · by_cases h : 1 - μ.prob E = 0
        · simp [h, full (sub_eq_zero.mp h).symm]
        · exact mul_div_cancel₀ _ h

/-- The unique two-by-two table with row probability r, column
probability s and joint success probability u. -/
private def cell (r s u : ℚ) (a b : Bool) : ℚ :=
  if a then (if b then u else r - u)
  else (if b then s - u else 1 - r - s + u)

private theorem cell_swap (r s u : ℚ) (a b : Bool) :
    cell r s u a b = cell s r u b a := by
  cases a <;> cases b <;> simp [cell]
  ring

private theorem row {u : ℚ}
    (lo : max 0 (μ.prob E + ν.prob F - 1) ≤ u)
    (hi : u ≤ min (μ.prob E) (ν.prob F)) (a : Bool) :
    (∑ j ∈ ν.states, withinClass ν F j * cell (μ.prob E) (ν.prob F) u a (F j)) =
      if a then μ.prob E else 1 - μ.prob E := by
  obtain ⟨l0, l1⟩ := max_le_iff.mp lo
  obtain ⟨h0, h1⟩ := le_min_iff.mp hi
  rw [distribute ν F (cell (μ.prob E) (ν.prob F) u a)]
  · cases a <;> simp [cell]
  · intro h
    cases a <;> simp only [cell, Bool.false_eq_true, ↓reduceIte] <;> linarith
  · intro h
    cases a <;> simp only [cell, Bool.false_eq_true, ↓reduceIte] <;> linarith


private def jointMass (u : ℚ) (z : I × J) : ℚ :=
  withinClass μ E z.1 * (withinClass ν F z.2 *
    cell (μ.prob E) (ν.prob F) u (E z.1) (F z.2))

section Construct
variable {u : ℚ}
    (lo : max 0 (μ.prob E + ν.prob F - 1) ≤ u)
    (hi : u ≤ min (μ.prob E) (ν.prob F))
include lo hi

private theorem marginal (i : I) (hi' : i ∈ μ.states) :
    ∑ j ∈ ν.states, jointMass μ ν E F u (i,j) = μ.mass i := by
  simp only [jointMass]
  rw [← mul_sum, row μ ν E F lo hi, restore μ E i hi']

private theorem marginal' (j : J) (hj : j ∈ ν.states) :
    ∑ i ∈ μ.states, jointMass μ ν E F u (i,j) = ν.mass j := by
  rw [← marginal ν μ F E (u := u) (by rwa [add_comm (ν.prob F)]) (by rwa [min_comm]) j hj]
  exact sum_congr rfl fun i _ => by
    unfold jointMass
    rw [cell_swap, mul_left_comm]

private theorem nonnegative (z : I × J) (h : z ∈ μ.states ×ˢ ν.states) :
    0 ≤ jointMass μ ν E F u z := by
  obtain ⟨hx,hy⟩ := mem_product.mp h
  refine mul_nonneg (within_nonneg μ E _ hx) (mul_nonneg (within_nonneg ν F _ hy) ?_)
  obtain ⟨l0, l1⟩ := max_le_iff.mp lo
  obtain ⟨h0, h1⟩ := le_min_iff.mp hi
  unfold cell
  split <;> split <;> linarith

private theorem joint_event :
    (∑ z ∈ μ.states ×ˢ ν.states, if E z.1 && F z.2 then jointMass μ ν E F u z else 0) = u := by
  have col : (∑ j ∈ ν.states, withinClass ν F j * (if F j then u else 0)) = u := by
    have h := distribute ν F (fun b => if b then u else 0)
      (fun eq => (le_antisymm ((le_min_iff.mp hi).2.trans_eq eq) (max_le_iff.mp lo).1)) (fun _ => rfl)
    simpa using h
  have r := distribute μ E (fun b => if b then u else 0)
    (fun eq => (le_antisymm ((le_min_iff.mp hi).1.trans_eq eq) (max_le_iff.mp lo).1)) (fun _ => rfl)
  rw [sum_product]
  refine Eq.trans ?_ (show (∑ i ∈ μ.states, withinClass μ E i * (if E i then u else 0)) = u by
    simpa using r)
  apply sum_congr rfl
  intro i _
  by_cases h : E i
  · simp only [h, Bool.true_and, ↓reduceIte]
    conv => rhs; rw [← col, mul_sum]
    apply sum_congr rfl
    intro j _
    cases k : F j <;> simp [jointMass, h, k, cell]
  · simp [h]

private def coupled : Law (I × J) where
  states := μ.states ×ˢ ν.states
  mass := jointMass μ ν E F u
  nonneg := nonnegative μ ν E F lo hi
  total := by
    rw [sum_product]
    exact (sum_congr rfl (marginal μ ν E F lo hi)).trans μ.total

private theorem preserves : Couples μ ν (coupled μ ν E F lo hi) := by
  constructor
  · rfl
  · intro e
    change (∑ z ∈ μ.states ×ˢ ν.states, if e z.1 then jointMass μ ν E F u z else 0) = _
    rw [sum_product, prob]
    apply sum_congr rfl
    intro i hi'
    by_cases h : e i
    · simpa [h] using marginal μ ν E F lo hi i hi'
    · simp [h]
  · intro f
    change (∑ z ∈ μ.states ×ˢ ν.states, if f z.2 then jointMass μ ν E F u z else 0) = _
    rw [sum_product, sum_comm, prob]
    apply sum_congr rfl
    intro j hj
    by_cases h : f j
    · simpa [h] using marginal' μ ν E F lo hi j hj
    · simp [h]

end Construct

/-- Every rational value in the Fréchet interval is attainable without
altering either marginal distribution, including within event classes. -/
theorem joint_range (u : ℚ) :
    (∃ π : Law (I × J), Couples μ ν π ∧ π.prob (fun z => E z.1 && F z.2) = u) ↔
    max 0 (μ.prob E + ν.prob F - 1) ≤ u ∧ u ≤ min (μ.prob E) (ν.prob F) := by
  constructor
  · rintro ⟨π, marg, rfl⟩
    have h := π.frechet (fun z => E z.1) (fun z => F z.2)
    rwa [marg.left E, marg.right F] at h
  · rintro ⟨lo, hi⟩
    exact ⟨coupled μ ν E F lo hi, preserves μ ν E F lo hi, joint_event μ ν E F lo hi⟩

/-- The product is one possible coupling, modelling a rollout order
drawn independently of the outage. It need not attain either bound. -/
def product : Law (I × J) where
  states := μ.states ×ˢ ν.states
  mass z := μ.mass z.1 * ν.mass z.2
  nonneg z hz := mul_nonneg (μ.nonneg _ (mem_product.mp hz).1) (ν.nonneg _ (mem_product.mp hz).2)
  total := by
    rw [sum_product]
    simp only [← mul_sum, ν.total, mul_one, μ.total]

theorem product_prob :
    (product μ ν).prob (fun z => E z.1 && F z.2) = μ.prob E * ν.prob F := by
  unfold prob product
  simp only
  rw [sum_product, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by cases E i <;> cases F j <;> simp

theorem product_couples : Couples μ ν (product μ ν) := by
  constructor
  · rfl
  · intro e
    have h := product_prob μ ν e (fun _ => true)
    have total : ν.prob (fun _ => true) = 1 := by simpa [prob] using ν.total
    simpa [total] using h
  · intro f
    have h := product_prob μ ν (fun _ => true) f
    have total : μ.prob (fun _ => true) = 1 := by simpa [prob] using μ.total
    simpa [total] using h

end Paper.Probability.Law
