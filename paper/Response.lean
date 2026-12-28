import Coupling

/-!
# Protocol decisions under dependence

Fix two complete marginal laws and keep both intact. For a response whose
mean has the form c + d u, where u is the joint mass of two events, the
attainable interval is exact even for a negative or zero slope. Every
two-input Boolean table has this form. A primary service with a conditional
fallback also has it, even when the second margin has many states.
-/

namespace Paper.Response

open Finset Paper.Probability

set_option autoImplicit false

/-- Image of a rational interval. The inverse construction handles either
sign of the slope. Constant responses need only one feasible input. -/
private theorem image_iff (c d l h a : ℚ) (nonempty : l ≤ h) :
    (∃ u, (l ≤ u ∧ u ≤ h) ∧ c + d * u = a) ↔
      min (c + d*l) (c + d*h) ≤ a ∧ a ≤ max (c + d*l) (c + d*h) := by
  rcases lt_trichotomy d 0 with neg | zero | pos
  · have rev : c + d*h ≤ c + d*l := add_le_add_right (mul_le_mul_of_nonpos_left nonempty neg.le) _
    rw [min_eq_right rev,max_eq_left rev]
    constructor
    · rintro ⟨u,⟨lo,hi⟩,rfl⟩
      exact ⟨add_le_add_right (mul_le_mul_of_nonpos_left hi neg.le) _,
        add_le_add_right (mul_le_mul_of_nonpos_left lo neg.le) _⟩
    · rintro ⟨lo,hi⟩
      refine ⟨(a-c)/d, ⟨(le_div_iff_of_neg neg).mpr ?_,(div_le_iff_of_neg neg).mpr ?_⟩,?_⟩
      · linarith
      · linarith
      · rw [mul_div_cancel₀ _ neg.ne]; ring
  · subst d
    simp only [zero_mul,add_zero,min_self,max_self]
    constructor
    · rintro ⟨_,_,rfl⟩
      exact ⟨le_rfl,le_rfl⟩
    · rintro ⟨lo,hi⟩
      exact ⟨l,⟨le_rfl,nonempty⟩,le_antisymm lo hi⟩
  · have dir : c + d*l ≤ c + d*h := add_le_add_right (mul_le_mul_of_nonneg_left nonempty pos.le) _
    rw [min_eq_left dir,max_eq_right dir]
    constructor
    · rintro ⟨u,⟨lo,hi⟩,rfl⟩
      exact ⟨add_le_add_right (mul_le_mul_of_nonneg_left lo pos.le) _,
        add_le_add_right (mul_le_mul_of_nonneg_left hi pos.le) _⟩
    · rintro ⟨lo,hi⟩
      refine ⟨(a-c)/d, ⟨(le_div_iff₀ pos).mpr ?_,(div_le_iff₀ pos).mpr ?_⟩,?_⟩
      · linarith
      · linarith
      · rw [mul_div_cancel₀ _ pos.ne']; ring

def lower (r s : ℚ) := max 0 (r+s-1)
def upper (r s : ℚ) := min r s

variable {I J : Type} (μ : Law I) (ν : Law J) (E : I → Bool) (F : J → Bool)

def Affine (success : I × J → Bool) (c d : ℚ) : Prop :=
  ∀ π, μ.Couples ν π → π.prob success = c + d * π.prob (fun z => E z.1 && F z.2)

variable {μ ν E F} {success : I × J → Bool} {c d : ℚ}

theorem Affine.independent (h : Affine μ ν E F success c d) :
    (μ.product ν).prob success = c + d * (μ.prob E * ν.prob F) := by
  rw [h _ (Law.product_couples μ ν), Law.product_prob]

theorem Affine.range (h : Affine μ ν E F success c d) (a : ℚ) :
    let l := c + d * lower (μ.prob E) (ν.prob F)
    let u := c + d * upper (μ.prob E) (ν.prob F)
    (∃ π, μ.Couples ν π ∧ π.prob success = a) ↔ min l u ≤ a ∧ a ≤ max l u := by
  have someJoint := (Law.joint_range μ ν E F _).mp
    ⟨μ.product ν, Law.product_couples μ ν, rfl⟩
  have valid : lower (μ.prob E) (ν.prob F) ≤ upper (μ.prob E) (ν.prob F) :=
    someJoint.1.trans someJoint.2
  dsimp only
  rw [← image_iff _ _ _ _ _ valid]
  constructor
  · rintro ⟨π,joint,rfl⟩
    exact ⟨_,(Law.joint_range μ ν E F _).mp ⟨π,joint,rfl⟩,(h _ joint).symm⟩
  · rintro ⟨u,within,rfl⟩
    obtain ⟨π,joint,hit⟩ := (Law.joint_range μ ν E F u).mpr within
    exact ⟨π,joint,by rw [h _ joint,hit]⟩

/-- A target is safe under every coupling iff it is below both endpoints. -/
theorem Affine.guarantee (h : Affine μ ν E F success c d) (g : ℚ) :
    (∀ π, μ.Couples ν π → g ≤ π.prob success) ↔
      g ≤ min (c + d * lower (μ.prob E) (ν.prob F))
              (c + d * upper (μ.prob E) (ν.prob F)) := by
  constructor
  · intro all
    obtain ⟨π,joint,hit⟩ := (h.range _).mpr ⟨le_rfl,min_le_max⟩
    exact (all _ joint).trans_eq hit
  · intro low π joint
    exact low.trans ((h.range _).mp ⟨π,joint,rfl⟩).1

def bit (b : Bool) : ℚ := if b then 1 else 0
abbrev Table := Bool → Bool → Bool
def offset (T : Table) (r s : ℚ) : ℚ :=
  bit (T false false) + (bit (T true false) - bit (T false false)) * r +
    (bit (T false true) - bit (T false false)) * s
def slope (T : Table) : ℚ :=
  bit (T true true) - bit (T true false) - bit (T false true) + bit (T false false)

variable (μ ν E F)

private theorem binary_cell (T : Table) (x y : Bool) (w : ℚ) :
    (if T x y then w else 0) =
      bit (T false false) * w +
      (bit (T true false) - bit (T false false)) * (if x then w else 0) +
      (bit (T false true) - bit (T false false)) * (if y then w else 0) +
      slope T * (if x && y then w else 0) := by
  have indicator (z : Bool) : (if z then w else 0) = bit z * w := by cases z <;> simp [bit]
  simp only [indicator]
  cases x <;> cases y <;>
    simp only [slope, Bool.false_and, Bool.true_and, show bit true = 1 by rfl,
      show bit false = 0 by rfl] <;> ring

/-- Verify all sixteen truth tables at once, including those that are
not monotone. Inputs can be features of much larger populations. -/
theorem binary (T : Table) :
    Affine μ ν E F (fun z => T (E z.1) (F z.2))
      (offset T (μ.prob E) (ν.prob F)) (slope T) := by
  intro π joint
  rw [← joint.left E,← joint.right F]
  have constant : bit (T false false) = ∑ z ∈ π.states, bit (T false false) * π.mass z := by
    rw [← mul_sum, π.total,mul_one]
  unfold offset
  conv_rhs => lhs; lhs; lhs; rw [constant]
  simp only [Law.prob, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  exact binary_cell T (E z.1) (F z.2) (π.mass z)

/-- An outage may disable the fallback too. Here F is the part of
the primary failure event D in which an enabled backup still works. -/
theorem fallback (D : J → Bool) (sub : ∀ j ∈ ν.states, F j → D j)
    (live : I × J → Bool)
    (test : ∀ i ∈ μ.states, ∀ j ∈ ν.states,
      live (i,j) = true ↔ D j = false ∨ E i = true ∧ F j = true) :
    Affine μ ν E F live (1 - ν.prob D) 1 := by
  intro π joint
  rw [one_mul, ← joint.right D, ← π.complement]
  unfold Law.prob
  rw [← sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨i,j⟩ h
  rw [joint.states] at h
  obtain ⟨hi,hj⟩ := mem_product.mp h
  cases hd : D j
  · have no : F j = false := Bool.eq_false_iff.mpr fun eq => by simpa [hd] using sub j hj eq
    simp [test i hi j hj,no,hd]
  · simp [test i hi j hj,hd]

end Paper.Response
