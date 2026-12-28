import ParallelServices

/-!
# Finite laws with a shared input

An arbitrary joint law fixes each pair consisting of the shared input
and one local outcome. Its conditional laws may correlate the local
outcomes in any way consistent with the prescribed local marginals.
-/

namespace Paper.Shared

open Finset Paper.Probability Paper.ParallelServices

set_option autoImplicit false

variable {Z W : Type} {d : ℕ} {Ω : Fin d → Type}

/-- Draw the common input once, then draw from its conditional law. -/
def attach (ρ : Law Z) (π : Z → Law W) : Law (Z × W) where
  states := (ρ.states.sigma (fun z => (π z).states)).map (Equiv.sigmaEquivProd Z W).toEmbedding
  mass u := ρ.mass u.1 * (π u.1).mass u.2
  nonneg u hu := by
    obtain ⟨⟨z,w⟩,hz,rfl⟩ := mem_map.mp hu
    exact mul_nonneg (ρ.nonneg z (mem_sigma.mp hz).1) ((π z).nonneg w (mem_sigma.mp hz).2)
  total := by
    rw [sum_map, sum_sigma]
    refine Eq.trans ?_ ρ.total
    apply sum_congr rfl
    intro z _
    change (∑ w ∈ (π z).states, ρ.mass z * (π z).mass w) = ρ.mass z
    rw [← mul_sum, (π z).total, mul_one]

theorem attach_prob (ρ : Law Z) (π : Z → Law W) (D : Z × W → Bool) :
    (attach ρ π).prob D = ∑ z ∈ ρ.states, ρ.mass z * (π z).prob (fun w => D (z,w)) := by
  unfold Law.prob attach
  rw [sum_map, sum_sigma]
  apply sum_congr rfl
  intro z _
  rw [mul_sum]
  apply sum_congr rfl
  intro w _
  change (if D (z,w) then ρ.mass z * (π z).mass w else 0) = _
  by_cases ok : D (z,w) <;> simp [ok]

/-- Retain the joint law of the common input and every local input,
including events unrelated to the service predicate. -/
def Paired (ρ : Law Z) (μ : Z → ∀ i, Law (Ω i)) (P : Law (Z × (∀ i, Ω i))) : Prop :=
  ∀ i (F : Z × Ω i → Bool), P.prob (fun u => F (u.1, u.2 i)) =
    (attach ρ (fun z => μ z i)).prob F

theorem attach_paired (ρ : Law Z) (μ : Z → ∀ i, Law (Ω i)) (π : Z → Law (∀ i, Ω i))
    (marg : ∀ z, Marginals (μ z) (π z)) : Paired ρ μ (attach ρ π) := by
  intro i F
  rw [attach_prob, attach_prob]
  apply sum_congr rfl
  intro z _
  rw [marg z i (fun w => F (z,w))]

/-- One local coordinate suffices to recover the common marginal.
For an empty family, the pair constraints would be vacuous. -/
theorem Paired.shared {ρ : Law Z} {μ : Z → ∀ i, Law (Ω i)} {P : Law (Z × (∀ i, Ω i))}
    (hp : Paired ρ μ P) (pos : 0 < d) (G : Z → Bool) :
    P.prob (fun u => G u.1) = ρ.prob G := by
  refine (hp ⟨0,pos⟩ (fun u => G u.1)).trans ?_
  rw [attach_prob]
  apply sum_congr rfl
  intro z _
  by_cases ok : G z <;> simp [ok, Law.prob, Law.total]

section Slices

variable [DecidableEq Z] (P : Law (Z × W)) (z : Z)

/-- Joint probability on one fiber before normalization. -/
private def slice (F : W → Bool) : ℚ :=
  P.prob (fun u => decide (u.1 = z) && F u.2)

private theorem attach_slice (ρ : Law Z) (π : Z → Law W) (hz : z ∈ ρ.states)
    (F : W → Bool) : slice (attach ρ π) z F = ρ.mass z * (π z).prob F := by
  rw [slice, attach_prob, sum_eq_single_of_mem z hz]
  · simp
  · intro y _ ne
    simp [ne, Law.prob]

/-- The support of P can contain zero-mass states whose first coordinate
does not belong to S. They contribute zero to both expressions. -/
private theorem split_over (S : Finset Z)
    (within : ∀ u ∈ P.states, 0 < P.mass u → u.1 ∈ S) (D : Z × W → Bool) :
    P.prob D = ∑ a ∈ S, slice P a (fun w => D (a,w)) := by
  unfold slice Law.prob
  rw [sum_comm]
  apply sum_congr rfl
  intro u hu
  rcases (P.nonneg u hu).eq_or_lt with zero | pos
  · simp [← zero]
  rw [sum_eq_single_of_mem u.1 (within u hu pos)]
  · simp
  · intro a _ ne
    simp [ne.symm]

private def fiber := P.states.filter fun u => u.1 = z

variable [DecidableEq W]

private theorem slice_eq (F : W → Bool) :
    slice P z F = ∑ w ∈ (fiber P z).image Prod.snd, if F w then P.mass (z,w) else 0 := by
  have inj : Set.InjOn Prod.snd (↑(fiber P z) : Set (Z × W)) := by
    intro a ha b hb eq
    exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) eq
  rw [sum_image inj]
  trans ∑ u ∈ fiber P z, if F u.2 then P.mass u else 0
  · rw [fiber, sum_filter]
    apply sum_congr rfl
    intro u _
    by_cases eq : u.1 = z <;> simp [eq]
  · apply sum_congr rfl
    intro u hu
    rw [← (mem_filter.mp hu).2, Prod.eta]

variable {m : ℚ} (pos : 0 < m) (total : slice P z (fun _ => true) = m)

private def conditional : Law W where
  states := (fiber P z).image Prod.snd
  mass w := P.mass (z,w) / m
  nonneg w hw := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
    rw [← (mem_filter.mp hu).2, Prod.eta]
    exact div_nonneg (P.nonneg u (mem_filter.mp hu).1) pos.le
  total := by
    rw [← sum_div]
    have eq := total
    rw [slice_eq] at eq
    simp only [ite_true] at eq
    rw [eq, div_self pos.ne']

private theorem conditional_prob (F : W → Bool) :
    slice P z F = m * (conditional P z pos total).prob F := by
  rw [slice_eq, Law.prob, mul_sum]
  apply sum_congr rfl
  intro w _
  by_cases ok : F w <;> simp [conditional, ok, mul_div_cancel₀ _ pos.ne']

end Slices

/-- Normalize each positive fiber. A null or absent fiber has no
effect on the joint probabilities, so an independent product serves
as a witness with the requested marginals on just those fibers. -/
private theorem given_shared [DecidableEq Z] (ρ : Law Z) (μ : Z → ∀ i, Law (Ω i))
    (P : Law (Z × (∀ i, Ω i))) (pos : 0 < d) (hp : Paired ρ μ P) (z : Z) :
    ∃ Q, Marginals (μ z) Q ∧
      (z ∈ ρ.states → ∀ F, slice P z F = ρ.mass z * Q.prob F) := by
  classical
  by_cases hz : z ∈ ρ.states
  case neg =>
    exact ⟨independent (μ z), independent_marginals _, fun h => (hz h).elim⟩
  have at_pair (i : Fin d) (F : Ω i → Bool) :
      slice P z (fun w => F (w i)) = ρ.mass z * (μ z i).prob F :=
    (hp i (fun u => decide (u.1 = z) && F u.2)).trans
      (attach_slice z ρ (fun a => μ a i) hz F)
  have total : slice P z (fun _ => true) = ρ.mass z := by
    simpa [Law.prob, Law.total] using at_pair ⟨0,pos⟩ (fun _ => true)
  rcases (ρ.nonneg z hz).eq_or_lt with zero | nz
  · refine ⟨independent (μ z), independent_marginals _, ?_⟩
    intro _ F
    rw [← zero, zero_mul]
    refine le_antisymm (le_trans ?_ (total.trans zero.symm).le) (P.bounds _).1
    apply P.mono
    intro _ _ ok
    simp only [Bool.and_eq_true] at ok ⊢
    exact ⟨ok.1, trivial⟩
  · refine ⟨conditional P z nz total, ?_, fun _ => conditional_prob P z nz total⟩
    intro i F
    exact mul_left_cancel₀ nz.ne'
      ((conditional_prob P z nz total (fun w => F (w i))).symm.trans (at_pair i F))

/-- Every paired law admits a decomposition over the common input,
preserving all joint event probabilities. The conditional laws need
only have the specified marginals. No independence is assumed. -/
theorem disintegrate (ρ : Law Z) (μ : Z → ∀ i, Law (Ω i)) (P : Law (Z × (∀ i, Ω i)))
    (pos : 0 < d) (hp : Paired ρ μ P) :
    ∃ π : Z → Law (∀ i, Ω i), (∀ z, Marginals (μ z) (π z)) ∧
      ∀ D, P.prob D = (attach ρ π).prob D := by
  classical
  have within : ∀ u ∈ P.states, 0 < P.mass u → u.1 ∈ ρ.states := by
    have h := hp.shared pos (fun z => decide (z ∈ ρ.states))
    have eq : ρ.prob (fun z => decide (z ∈ ρ.states)) = 1 :=
      (ρ.prob_one_iff _).mpr fun _ hz _ => decide_eq_true hz
    exact fun u hu p => of_decide_eq_true ((P.prob_one_iff _).mp (h.trans eq) u hu p)
  choose π marg valid using given_shared ρ μ P pos hp
  refine ⟨π, marg, ?_⟩
  intro D
  rw [split_over P ρ.states within, attach_prob]
  exact sum_congr rfl fun z hz => valid z hz (fun w => D (z,w))

end Paper.Shared
