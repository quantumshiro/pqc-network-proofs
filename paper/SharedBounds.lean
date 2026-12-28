import SharedLaw
import ServiceShare

/-!
# Coverage when all local checks see the same input

The full law of the common input and each local state is held fixed.
Conditional independence is one allowed choice. At the other extreme
we can optimize each conditional law separately and realize any rational
value between the weighted endpoints.
-/

namespace Paper.Shared

open Finset Paper.Probability Paper.ParallelServices
open Paper.ServiceShare (attains attains_range allowance)

set_option autoImplicit false

variable {Z : Type} {d : ℕ} {Ω : Fin d → Type}

def mean (ρ : Law Z) (f : Z → ℚ) : ℚ :=
  ∑ z ∈ ρ.states, ρ.mass z * f z

section Mean

variable (ρ : Law Z)

theorem mean_mono {f g : Z → ℚ} (h : ∀ z, f z ≤ g z) :
    mean ρ f ≤ mean ρ g :=
  sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (h z) (ρ.nonneg z hz)

theorem mean_const (a : ℚ) : mean ρ (fun _ => a) = a := by
  rw [mean, ← sum_mul, ρ.total, one_mul]

theorem mean_add (f g : Z → ℚ) :
    mean ρ (fun z => f z + g z) = mean ρ f + mean ρ g := by
  simp only [mean, mul_add, sum_add_distrib]

theorem mean_scale (f : Z → ℚ) (a : ℚ) :
    mean ρ (fun z => f z * a) = mean ρ f * a := by
  simp only [mean, ← mul_assoc, sum_mul]

/-- Positive covariance for functions ordered in the same way.
This form works directly with the finite rational laws of the paper. -/
theorem associated (f g : Z → ℚ) (h : ∀ x y, 0 ≤ (f x - f y) * (g x - g y)) :
    mean ρ f * mean ρ g ≤ mean ρ (fun z => f z * g z) := by
  have row (x : Z) :
      mean ρ g * f x + mean ρ f * g x ≤ f x * g x + mean ρ (fun y => f y * g y) := by
    have step := mean_mono ρ (f := fun y => g y * f x + f y * g x)
      (g := fun y => f x * g x + f y * g y) (fun y => by linarith only [h x y])
    rw [mean_add, mean_scale, mean_scale, mean_add, mean_const] at step
    exact step
  have step := mean_mono ρ (f := fun x => f x * mean ρ g + g x * mean ρ f)
      (g := fun x => f x * g x + mean ρ (fun y => f y * g y))
      (fun x => by linarith only [row x])
  rw [mean_add, mean_scale, mean_scale, mean_add, mean_const] at step
  linarith only [step]

/-- The gain from sharing a single environment for equal conditional
rates is Jensen's inequality for a natural power. -/
theorem power (f : Z → ℚ) (h : ∀ z, 0 ≤ f z) (n : ℕ) :
    (mean ρ f)^n ≤ mean ρ (fun z => (f z)^n) := by
  induction n with
  | zero => simp [mean_const]
  | succ n ih =>
    have pos : 0 ≤ mean ρ f := (mean_const ρ 0).symm.le.trans (mean_mono ρ h)
    simp only [pow_succ]
    refine (mul_le_mul_of_nonneg_right ih pos).trans
      (associated ρ (fun z => (f z)^n) f (fun x y => ?_))
    rcases le_total (f y) (f x) with le | le
    · exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (h y) le n)) (sub_nonneg.mpr le)
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (pow_le_pow_left₀ (h x) le n)) (sub_nonpos.mpr le)

/-- Interpolate both endpoints with the same mixing weight in every
conditional experiment. Degenerate intervals need no division. -/
theorem between_means (L U : Z → ℚ) (valid : ∀ z, L z ≤ U z) (x : ℚ)
    (hx : mean ρ L ≤ x ∧ x ≤ mean ρ U) :
    ∃ f, (∀ z, L z ≤ f z ∧ f z ≤ U z) ∧ mean ρ f = x := by
  rcases (hx.1.trans hx.2).eq_or_lt with eq | lt
  · exact ⟨L,fun z => ⟨le_rfl,valid z⟩,le_antisymm hx.1 (hx.2.trans_eq eq.symm)⟩
  let t := (x - mean ρ L) / (mean ρ U - mean ρ L)
  have den := sub_pos.mpr lt
  have lo : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) den.le
  have hi : t ≤ 1 := (div_le_one den).mpr (sub_le_sub_right hx.2 _)
  refine ⟨fun z => L z * (1-t) + U z * t,fun z => ?_,?_⟩
  · constructor
    · linarith only [mul_nonneg (sub_nonneg.mpr (valid z)) lo]
    · linarith only [mul_nonneg (sub_nonneg.mpr (valid z)) (sub_nonneg.mpr hi)]
  · rw [mean_add, mean_scale, mean_scale]
    have hit : (mean ρ U - mean ρ L) * t = x - mean ρ L := mul_div_cancel₀ _ den.ne'
    linarith only [hit]

end Mean

section Operations

variable (ρ : Law Z) (μ : Z → ∀ i, Law (Ω i)) (E : Z → ∀ i, Ω i → Bool)

def conditional := attach ρ (fun z => independent (μ z))
def copies := independent (fun i => attach ρ (fun z => μ z i))

def allPass (u : Z × (∀ i, Ω i)) := every (E u.1) u.2
def copiesPass (u : ∀ i, Z × Ω i) :=
  every (fun i (p : Z × Ω i) => E p.1 i p.2) u

theorem conditional_paired : Paired ρ μ (conditional ρ μ) :=
  attach_paired ρ μ _ (fun z => independent_marginals (μ z))

theorem conditional_prob :
    (conditional ρ μ).prob (allPass E) = mean ρ (fun z => ∏ i, (μ z i).prob (E z i)) := by
  rw [conditional, attach_prob]
  simp only [mean, allPass, independent_prob]

theorem copies_prob :
    (copies ρ μ).prob (copiesPass E) = ∏ i, mean ρ (fun z => (μ z i).prob (E z i)) := by
  rw [copies, show copiesPass E = every (fun i (p : Z × Ω i) => E p.1 i p.2) from rfl,
      independent_prob]
  exact prod_congr rfl fun _ _ => attach_prob ..

theorem equal_rates (r : Z → ℚ) (h : ∀ z i, (μ z i).prob (E z i) = r z) :
    (conditional ρ μ).prob (allPass E) = mean ρ (fun z => r z ^ d) ∧
    (copies ρ μ).prob (copiesPass E) = (mean ρ r)^d := by
  rw [conditional_prob, copies_prob]
  simp only [h, prod_const, card_univ, Fintype.card_fin, and_self]

theorem copies_le (pos : 0 < d) (r : Z → ℚ)
    (h : ∀ z i, (μ z i).prob (E z i) = r z) :
    (copies ρ μ).prob (copiesPass E) ≤ (conditional ρ μ).prob (allPass E) := by
  obtain ⟨one,many⟩ := equal_rates ρ μ E r h
  rw [one,many]
  exact power ρ r (fun z => (h z ⟨0,pos⟩) ▸ ((μ z ⟨0,pos⟩).bounds _).1) d

/-- The exact range for any joint event specified by a conditional
range in each state. Necessity uses disintegration of an arbitrary
joint law. Sufficiency constructs one law with all prescribed pairs. -/
theorem range (pos : 0 < d) (D : Z × (∀ i, Ω i) → Bool)
    (L U : Z → ℚ) (bounds : ∀ z a,
      (∃ π, Marginals (μ z) π ∧ π.prob (fun w => D (z,w)) = a) ↔ L z ≤ a ∧ a ≤ U z)
    (x : ℚ) :
    (∃ P, Paired ρ μ P ∧ P.prob D = x) ↔ mean ρ L ≤ x ∧ x ≤ mean ρ U := by
  constructor
  · rintro ⟨P,hP,rfl⟩
    obtain ⟨π,marg,recover⟩ := disintegrate ρ μ P pos hP
    have conditional_bounds (z : Z) :=
      (bounds z _).mp ⟨π z,marg z,rfl⟩
    rw [recover,attach_prob]
    exact ⟨mean_mono ρ fun z => (conditional_bounds z).1,
      mean_mono ρ fun z => (conditional_bounds z).2⟩
  · intro hx
    have valid (z : Z) : L z ≤ U z := by
      have eq := (bounds z _).mp ⟨_,independent_marginals _,rfl⟩
      exact eq.1.trans eq.2
    obtain ⟨f,hf,sum⟩ := between_means ρ L U valid x hx
    choose π marg hit using fun z => (bounds z _).mpr (hf z)
    refine ⟨attach ρ π,attach_paired ρ μ π marg,?_⟩
    rw [attach_prob,← sum]
    exact sum_congr rfl fun z _ => congrArg (ρ.mass z * ·) (hit z)

/-- Heterogeneous responses. The smallest conditional rate may occur
at different indices for different common inputs. -/
theorem all_range (pos : 0 < d) (x : ℚ) :
    (∃ P, Paired ρ μ P ∧ P.prob (allPass E) = x) ↔
      mean ρ (fun z => max 0 (1 - ∑ i, (1 - (μ z i).prob (E z i)))) ≤ x ∧
      x ≤ mean ρ (fun z =>
        univ.inf' (univ_nonempty_iff.mpr (show Nonempty (Fin d) from ⟨⟨0,pos⟩⟩)) (fun i => (μ z i).prob (E z i))) := by
  apply range ρ μ pos
  intro z a
  dsimp only [allPass]
  rw [joint_range]
  simp only [le_inf'_iff,mem_univ,forall_const]
  exact and_congr_right fun _ => ⟨fun h => h.2,fun h =>
    ⟨(h ⟨0,pos⟩).trans ((μ z ⟨0,pos⟩).bounds _).2,h⟩⟩

/-- Equal local rates for each common input, with no constraint on
the remaining dependence of the local states. -/
theorem equal_range (pos : 0 < d) (r : Z → ℚ)
    (h : ∀ z i, (μ z i).prob (E z i) = r z) (x : ℚ) :
    (∃ P, Paired ρ μ P ∧ P.prob (allPass E) = x) ↔
      mean ρ (fun z => max 0 (1 - (d : ℚ)*(1-r z))) ≤ x ∧ x ≤ mean ρ r := by
  rw [all_range ρ μ E pos]
  simp only [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, inf'_const]

theorem share_range (pos : 0 < d) (r : Z → ℚ)
    (h : ∀ z i, (μ z i).prob (E z i) = r z)
    {q : ℚ} (hq : 0 < q ∧ q ≤ 1) (x : ℚ) :
    (∃ P, Paired ρ μ P ∧ P.prob (fun u => attains (E u.1) q u.2) = x) ↔
      mean ρ (fun z =>
        1 - min 1 ((d : ℚ) * (1-r z) / (allowance d q + 1 : ℕ))) ≤ x ∧
      x ≤ mean ρ (fun z => min 1 ((d : ℚ) * r z / (d - allowance d q : ℕ))) :=
  range ρ μ pos _ _ _ (fun z => attains_range (μ z) (E z) pos hq (h z)) x

end Operations

end Paper.Shared
