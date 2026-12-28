import Response

/-!
# Simultaneously sharp couplings for a nested sequence

A single coupling of the original laws attains the upper bound at every
stage. Insert an auxiliary event at the desired probability between
two consecutive stages. A binary coordinate splits the intervening
layer even if it consists of just one atom. Couple this event perfectly
with the event on the right, then sum out the auxiliary coordinate.
Apply the construction to the complement to attain all lower bounds.
-/

namespace Paper.Response

open Paper.Probability Finset

set_option autoImplicit false

variable {I J : Type}

private def Inside (μ : Law I) (A B : I → Bool) : Prop :=
  ∀ w ∈ μ.states, A w → B w

/-- Find a layer containing s, padding the list with the empty event on
the left and the certain event on the right. Only states of μ matter. -/
private theorem bracket (μ : Law I) (E : ℕ → I → Bool) (N : ℕ)
    (step : ∀ i j, i ≤ j → j ≤ N → ∀ w ∈ μ.states, E i w → E j w)
    (s : ℚ) (hs : 0 ≤ s ∧ s ≤ 1) :
    ∃ A B, μ.prob A ≤ s ∧ s ≤ μ.prob B ∧ Inside μ A B ∧
      ∀ i ≤ N, Inside μ (E i) A ∨ Inside μ B (E i) := by
  classical
  by_cases hit : ∃ k, k ≤ N ∧ s ≤ μ.prob (E k)
  · have atK := Nat.find_spec hit
    cases eq : Nat.find hit with
    | zero =>
      rw [eq] at atK
      refine ⟨fun _ => false, E 0, ?_, atK.2, ?_, ?_⟩
      · simpa [Law.prob] using hs.1
      · intro w _ h
        contradiction
      · exact fun i hi => .inr (step 0 i (Nat.zero_le _) hi)
    | succ k =>
      rw [eq] at atK
      have before : μ.prob (E k) ≤ s := le_of_not_ge fun h =>
        Nat.find_min hit (show k < Nat.find hit by omega) ⟨by omega, h⟩
      refine ⟨E k, E (k+1), before, atK.2, step k (k+1) (by omega) atK.1, ?_⟩
      intro i hi
      rcases le_or_gt i k with lt | gt
      · exact .inl (step i k lt (by omega))
      · exact .inr (step (k+1) i gt hi)
  · have small : μ.prob (E N) ≤ s := le_of_not_ge fun h => hit ⟨N, le_rfl, h⟩
    refine ⟨E N, fun _ => true, small, ?_, fun _ _ _ => rfl, ?_⟩
    · simpa [Law.prob, μ.total] using hs.2
    · exact fun i hi => .inl (step i N hi le_rfl)

/-- The mixing weight exists even when both events have equal mass. -/
private theorem interpolate {a s b : ℚ} (ha : a ≤ s) (hb : s ≤ b) :
    ∃ t : ℚ, (0 ≤ t ∧ t ≤ 1) ∧ a * (1-t) + b * t = s := by
  rcases (ha.trans hb).eq_or_lt with eq | lt
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    simp only [sub_zero, mul_one, mul_zero, add_zero]
    exact le_antisymm ha (hb.trans_eq eq.symm)
  · have pos := sub_pos.mpr lt
    refine ⟨(s-a)/(b-a), ⟨div_nonneg (sub_nonneg.mpr ha) pos.le,
      (div_le_one pos).mpr (sub_le_sub_right hb a)⟩, ?_⟩
    have h := mul_div_cancel₀ (s-a) pos.ne'
    linarith

private def coin (t : ℚ) (ht : 0 ≤ t ∧ t ≤ 1) : Law Bool where
  states := {false,true}
  mass b := if b then t else 1-t
  nonneg _ _ := by split <;> first | exact ht.1 | exact sub_nonneg.mpr ht.2
  total := by simp

private def middle (A B : I → Bool) (z : I × Bool) := if z.2 then B z.1 else A z.1

private theorem middle_prob (μ : Law I) (A B : I → Bool) (t : ℚ) (ht : 0 ≤ t ∧ t ≤ 1) :
    (μ.product (coin t ht)).prob (middle A B) = μ.prob A * (1-t) + μ.prob B * t := by
  simp only [Law.prob, Law.product, sum_product, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  cases h : A i <;> cases k : B i <;> simp [coin, middle, h, k]

section Projection

variable {K : Type} {μ : Law I} {ν : Law J} {ρ : Law K}
  {π : Law ((I × K) × J)} (coupled : (μ.product ρ).Couples ν π)

include coupled

private theorem forget_sum (w : (I × K) × J → ℚ) :
    (∑ z ∈ μ.states ×ˢ ν.states, ∑ k ∈ ρ.states, w ((z.1,k),z.2)) =
      ∑ z ∈ π.states, w z := by
  rw [coupled.states]
  simp only [Law.product, sum_product]
  exact sum_congr rfl fun _ _ => sum_comm

/-- Marginalize over a latent coordinate and retain both complete input
laws, including the prescribed zero-mass states. -/
private theorem project :
    ∃ q : Law (I × J), μ.Couples ν q ∧
      ∀ D, q.prob D = π.prob (fun z => D (z.1.1,z.2)) := by
  let q : Law (I × J) := {
    states := μ.states ×ˢ ν.states
    mass z := ∑ k ∈ ρ.states, π.mass ((z.1,k),z.2)
    nonneg := by
      intro z hz
      obtain ⟨left,right⟩ := mem_product.mp hz
      apply sum_nonneg
      intro k hk
      apply π.nonneg
      rw [coupled.states]
      exact mem_product.mpr ⟨mem_product.mpr ⟨left,hk⟩,right⟩
    total := (forget_sum coupled π.mass).trans π.total }
  have proj (D : I × J → Bool) : q.prob D = π.prob (fun z => D (z.1.1,z.2)) := by
    rw [Law.prob, Law.prob, ← forget_sum coupled]
    apply sum_congr rfl
    intro z _
    cases h : D z <;> simp [h, q]
  refine ⟨q, ⟨rfl, ?_, ?_⟩, proj⟩
  · intro e
    exact (proj _).trans ((coupled.left (fun z => e z.1)).trans
      ((μ.product_couples ρ).left e))
  · intro f
    exact (proj _).trans (coupled.right f)

end Projection


/-- If G and H agree up to null outcomes, every D comparable with G
already attains its upper intersection bound with H. -/
private theorem aligned {Ω : Type} (π : Law Ω) (D G H : Ω → Bool)
    (same : π.prob G = π.prob H)
    (hit : π.prob (fun z => G z && H z) = π.prob H)
    (nested : Inside π D G ∨ Inside π G D) :
    π.prob (fun z => D z && H z) = min (π.prob D) (π.prob H) := by
  apply le_antisymm (π.frechet D H).2
  rcases nested with small | large
  · apply le_trans (min_le_left _ _)
    have unions : π.prob (fun z => D z || H z) ≤ π.prob (fun z => G z || H z) := by
      apply π.mono
      intro z hz ok
      exact Bool.or_eq_true _ _ |>.mpr (((Bool.or_eq_true _ _).mp ok).imp_left (small z hz))
    linarith [π.inclusion_exclusion D H, π.inclusion_exclusion G H]
  · apply le_trans (min_le_right _ _)
    rw [← hit]
    apply π.mono
    intro z hz ok
    obtain ⟨g,h⟩ := (Bool.and_eq_true _ _).mp ok
    exact (Bool.and_eq_true _ _).mpr ⟨large z hz g,h⟩

/-- A single coupling attains all upper endpoints, preserving the full
input laws. Monotonicity is needed only on the stated finite horizon
and only over the given left state space. -/
theorem nested_upper (μ : Law I) (ν : Law J) (E : ℕ → I → Bool) (F : J → Bool) (N : ℕ)
    (step : ∀ i j, i ≤ j → j ≤ N → ∀ w ∈ μ.states, E i w → E j w) :
    ∃ π : Law (I × J), μ.Couples ν π ∧ ∀ i ≤ N,
      π.prob (fun z => E i z.1 && F z.2) = upper (μ.prob (E i)) (ν.prob F) := by
  obtain ⟨A,B,lo,hi,sub,around⟩ := bracket μ E N step (ν.prob F) (ν.bounds F)
  obtain ⟨t,ht,split⟩ := interpolate lo hi
  let ρ := coin t ht
  have cut : (μ.product ρ).prob (middle A B) = ν.prob F :=
    (middle_prob μ A B t ht).trans split
  obtain ⟨π,joint,hit⟩ :=
    ((μ.product ρ).joint_range ν (middle A B) F (ν.prob F)).mpr (by
      rw [cut, min_self]
      exact ⟨max_le (ν.bounds F).1 (by linarith [(ν.bounds F).2]), le_rfl⟩)
  obtain ⟨q,preserve,proj⟩ := project joint
  refine ⟨q,preserve,?_⟩
  intro i hi
  let D : (I × Bool) × J → Bool := fun z => E i z.1.1
  let G : (I × Bool) × J → Bool := fun z => middle A B z.1
  let H : (I × Bool) × J → Bool := fun z => F z.2
  have left : π.prob D = μ.prob (E i) :=
    (joint.left (fun w => E i w.1)).trans ((μ.product_couples ρ).left (E i))
  have right : π.prob H = ν.prob F := joint.right F
  have state (z : (I × Bool) × J) (hz : z ∈ π.states) : z.1.1 ∈ μ.states := by
    rw [joint.states] at hz
    exact (mem_product.mp (mem_product.mp hz).1).1
  have nested : Inside π D G ∨ Inside π G D := by
    rcases around i hi with before | after
    · left
      intro z hz d
      have a := before _ (state z hz) d
      exact show middle A B z.1 from by
        unfold middle
        split
        · exact sub _ (state z hz) a
        · exact a
    · right
      intro z hz g
      apply after _ (state z hz)
      change middle A B z.1 = true at g
      unfold middle at g
      split at g
      · exact g
      · exact sub _ (state z hz) g
  rw [proj, upper, ← left, ← right]
  exact aligned π D G H (((joint.left (middle A B)).trans cut).trans right.symm)
    (hit.trans right.symm) nested

/-- Maximal simultaneous overlap with the complementary right event
minimizes overlap with F at every stage using the very same coupling. -/
theorem nested_lower (μ : Law I) (ν : Law J) (E : ℕ → I → Bool) (F : J → Bool) (N : ℕ)
    (step : ∀ i j, i ≤ j → j ≤ N → ∀ w ∈ μ.states, E i w → E j w) :
    ∃ π : Law (I × J), μ.Couples ν π ∧ ∀ i ≤ N,
      π.prob (fun z => E i z.1 && F z.2) = lower (μ.prob (E i)) (ν.prob F) := by
  obtain ⟨π,joint,all⟩ := nested_upper μ ν E (fun y => !F y) N step
  refine ⟨π,joint,?_⟩
  intro i hi
  have partition : π.prob (fun z => E i z.1 && F z.2) +
      π.prob (fun z => E i z.1 && !F z.2) = μ.prob (E i) := by
    rw [← joint.left (E i)]
    simp only [Law.prob, ← sum_add_distrib]
    apply sum_congr rfl
    intro z _
    by_cases e : E i z.1 = true <;> by_cases f : F z.2 = true <;> simp [e, f]
  rw [all i hi, upper, ν.complement] at partition
  unfold lower
  rcases le_total (μ.prob (E i)) (1 - ν.prob F) with h | h
  · rw [min_eq_left h] at partition
    rw [max_eq_left (by linarith)]
    linarith
  · rw [min_eq_right h] at partition
    rw [max_eq_right (by linarith)]
    linarith

end Paper.Response
