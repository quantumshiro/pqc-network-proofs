import ScaleAvailability

/-!
# What is left of the rollout guarantee if the group orders are dependent?

Each group still has a uniform draw of the required size. A coupling of
the two draws is one source of uncertainty. Coupling the resulting draw
to a service window is a separate choice.
-/

namespace Paper.Scale

open Finset Paper.Strata Paper.Probability Paper.Response
set_option autoImplicit false

variable {n k l m : ℕ} (P : Population n) (c : Menu)

def Population.left (hk : k ≤ n) := draw P.G k (hk.trans_eq P.leftSize.symm)
def Population.right (hl : l ≤ n) := draw P.H l (hl.trans_eq P.rightSize.symm)

def hasOne (X : Finset ℕ) : Bool := decide (1 ∈ X)
def hasSix (Y : Finset ℕ) : Bool := decide (600 ∈ Y)

theorem marked (hk : k ≤ n) (hl : l ≤ n) :
    (P.left hk).prob hasOne = (k : ℚ) / n ∧
    (P.right hl).prob hasSix = (l : ℚ) / n := by
  unfold Population.left Population.right hasOne hasSix
  rw [draw_prob P.one, draw_prob P.six, P.leftSize, P.rightSize]
  exact ⟨rfl, rfl⟩

theorem groups_law (hk : k ≤ n) (hl : l ≤ n) :
    Affine (P.left hk) (P.right hl) hasOne hasSix (ready P c)
      (offset c.test ((k : ℚ)/n) ((l : ℚ)/n)) (slope c.test) := by
  have h := binary (P.left hk) (P.right hl) hasOne hasSix c.test
  rw [(marked P hk hl).1,(marked P hk hl).2] at h
  intro π joint
  rw [← h _ joint]
  apply Law.prob_congr
  intro z hz
  rw [joint.states] at hz
  change z ∈ P.G.powersetCard k ×ˢ P.H.powersetCard l at hz
  obtain ⟨left, right⟩ := mem_product.mp hz
  have one : 1 ∉ z.2 := fun h => disjoint_left.mp P.apart P.one ((mem_powersetCard.mp right).1 h)
  have six : 600 ∉ z.1 := fun h => disjoint_right.mp P.apart P.six ((mem_powersetCard.mp left).1 h)
  apply Bool.eq_iff_iff.mpr
  rw [ready,works_iff c P.fixed]
  simp [one, six, hasOne, hasSix]

def least : Menu → ℚ → ℚ → ℚ
  | .either, x, y => max x y
  | .first, x, _ => x
  | .both, x, y => max 0 (x+y-1)

def most : Menu → ℚ → ℚ → ℚ
  | .either, x, y => min 1 (x+y)
  | .first, x, _ => x
  | .both, x, y => min x y

theorem endpoints {x y : ℚ} (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    let f := fun u => offset c.test x y + slope c.test * u
    min (f (lower x y)) (f (upper x y)) = least c x y ∧
    max (f (lower x y)) (f (upper x y)) = most c x y := by
  have valid : lower x y ≤ upper x y := by
    simp only [lower,upper,max_le_iff,le_min_iff]
    constructor <;> constructor <;> linarith
  cases c
  · have diff : x + y - upper x y = max x y := by
      rcases le_total x y with le|le
      · rw [upper,min_eq_left le,max_eq_right le]; ring
      · rw [upper,min_eq_right le,max_eq_left le]; ring
    have inv : x + y - lower x y = min 1 (x+y) := by
      rcases le_total (x+y) 1 with le|le
      · rw [lower,max_eq_left (by linarith),min_eq_right le]; ring
      · rw [lower,max_eq_right (by linarith),min_eq_left le]; ring
    have ev : ∀ u, offset Menu.either.test x y + slope Menu.either.test * u = x+y-u := by
      intro u
      simp [offset,Response.slope,Menu.test,bit]
      ring
    dsimp only
    rw [ev,ev,min_eq_right (by linarith),max_eq_left (by linarith)]
    exact ⟨diff,inv⟩
  · simp [offset,Response.slope,Menu.test,bit,least,most]
  · simp [offset,Response.slope,Menu.test,bit,min_eq_left valid,max_eq_right valid]
    exact ⟨rfl, rfl⟩

theorem group_range (hk : k ≤ n) (hl : l ≤ n) (a : ℚ) :
    (∃ π, (P.left hk).Couples (P.right hl) π ∧ π.prob (ready P c) = a) ↔
      least c ((k : ℚ)/n) ((l : ℚ)/n) ≤ a ∧ a ≤ most c ((k : ℚ)/n) ((l : ℚ)/n) := by
  have h := (groups_law P c hk hl).range a
  have bounds := endpoints c ((P.left hk).bounds hasOne) ((P.right hl).bounds hasSix)
  dsimp only at h bounds
  rw [(marked P hk hl).1,(marked P hk hl).2] at h bounds
  rw [h, bounds.1,bounds.2]

/-- Lowest attainable numerator, with denominator n. -/
def worst : Menu → ℕ → ℕ → ℕ → ℕ
  | .either, _, k, l => max k l
  | .first, _, k, _ => k
  | .both, n, k, l => k+l-n

theorem least_eq (pos : 0 < n) (k l : ℕ) :
    least c ((k : ℚ)/n) ((l : ℚ)/n) = (worst c n k l : ℚ)/n := by
  have np : 0 < (n : ℚ) := by exact_mod_cast pos
  cases c <;> simp only [least,worst]
  · rcases le_total k l with le|le
    · rw [max_eq_right le, max_eq_right (div_le_div_of_nonneg_right (by exact_mod_cast le) np.le)]
    · rw [max_eq_left le, max_eq_left (div_le_div_of_nonneg_right (by exact_mod_cast le) np.le)]
  · rw [← add_div, ← Nat.cast_add, ← div_self np.ne', ← sub_div]
    rcases le_total (k+l) n with le|le
    · rw [Nat.sub_eq_zero_of_le le,Nat.cast_zero,zero_div,max_eq_left]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast le)) np.le
    · rw [Nat.cast_sub le, max_eq_right]
      exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast le)) np.le

/-- Fixing the total makes the worst-case two-service guarantee
independent of the split. The single-service advantage survives. -/
theorem worst_extrema (hk : k ≤ n) (hl : l ≤ n) (sum : k+l = m) :
    (m+1)/2 ≤ worst .either n k l ∧ worst .either n k l ≤ min m n ∧
    m-n ≤ worst .first n k l ∧ worst .first n k l ≤ min m n ∧
    worst .both n k l = m-n := by
  simp only [worst]
  omega

theorem worst_test (hk : k ≤ n) (hl : l ≤ n) (b : Basis) :
    (∀ π, (P.left hk).Couples (P.right hl) π → achieves P c π b) ↔
      b.num * n ≤ b.den * worst c n k l := by
  have bp : 0 < (b.den : ℚ) := by cases b <;> decide +kernel
  have np : 0 < (n : ℚ) := by exact_mod_cast positive P
  have bounds := endpoints c ((P.left hk).bounds hasOne) ((P.right hl).bounds hasSix)
  dsimp only at bounds
  rw [(marked P hk hl).1,(marked P hk hl).2] at bounds
  simp only [threshold,(groups_law P c hk hl).guarantee,(marked P hk hl).1,
    (marked P hk hl).2,bounds.1,least_eq c (positive P),div_le_div_iff₀ bp np,
    mul_comm (worst c n k l : ℚ)]
  norm_cast

end Paper.Scale
