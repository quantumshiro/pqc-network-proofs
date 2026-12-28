import Strata

/-!
# Allocation of two groups of n prospective signers

Each group contains one signer on the backup paths. The operator
chooses the two group quotas, not the identities within each quota.
The scores below are scaled probabilities with common denominator n².
They count neither deployments nor failures.
-/

namespace Paper.Scale

open Paper.Strata
set_option autoImplicit false

inductive Plan where
  | lead | alternate | trail
  deriving DecidableEq, Repr

/-- The first group contains AS 1. An alternating rollout starts there. -/
def Plan.k : Plan → ℕ → ℕ → ℕ
  | .lead, n, m => min m n
  | .alternate, _, m => (m + 1) / 2
  | .trail, n, m => m - n

def Plan.l (p : Plan) (n m : ℕ) := m - p.k n m

variable {n m k l : ℕ}

theorem quotas (p : Plan) (cap : m ≤ 2*n) :
    p.k n m ≤ n ∧ p.l n m ≤ n ∧ p.k n m + p.l n m = m := by
  cases p <;> simp only [Plan.l,Plan.k] <;> omega

theorem nested (p : Plan) {i j : ℕ} (step : i ≤ j) (n : ℕ) :
    p.k n i ≤ p.k n j ∧ p.l n i ≤ p.l n j := by
  cases p <;> simp only [Plan.l,Plan.k] <;> omega

def score : Menu → ℕ → ℕ → ℕ → ℕ
  | .either, n, k, l => n*(k+l) - k*l
  | .first, n, k, _ => n*k
  | .both, _, k, l => k*l

def value (c : Menu) (n k l : ℕ) : ℚ := (score c n k l : ℚ) / (n * n : ℕ)

theorem score_bound (c : Menu) (hk : k ≤ n) (hl : l ≤ n) : score c n k l ≤ n*n := by
  cases c <;> simp only [score]
  · have w := Nat.mul_le_mul_right (n-l) hk
    rw [Nat.mul_sub, Nat.mul_sub] at w
    have t := Nat.mul_le_mul_left k hl
    have t' := Nat.mul_le_mul_left n hl
    rw [Nat.mul_add, Nat.mul_comm n k]
    omega
  · exact Nat.mul_le_mul_left _ hk
  · exact Nat.mul_le_mul hk hl

theorem value_eq (c : Menu) (pos : 0 < n) (hk : k ≤ n) (l : ℕ) :
    value c n k l = c.prob ((k : ℚ) / n) ((l : ℚ) / n) := by
  have nz : (n : ℚ) ≠ 0 := by exact_mod_cast pos.ne'
  have sub : k*l ≤ n*(k+l) :=
    (Nat.mul_le_mul_right l hk).trans (Nat.mul_le_mul_left n (Nat.le_add_left _ _))
  cases c <;> simp only [value,score,Menu.prob,Nat.cast_sub sub,Nat.cast_mul,Nat.cast_add] <;>
    field_simp

/-- Monotonicity within either group, with the same population and
candidate menu at both stages. -/
theorem score_mono (c : Menu) {a b : ℕ} (ha : k ≤ a) (hb : l ≤ b)
    (ka : a ≤ n) (lb : b ≤ n) :
    score c n k l ≤ score c n a b := by
  cases c <;> simp only [score]
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le ha
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hb
    have step : n*(k+l) + (k+i)*(l+j) ≤ n*(k+i+(l+j)) + k*l := by
      nlinarith [Nat.mul_le_mul_left i lb, Nat.mul_le_mul_left j (Nat.le_of_add_right_le ka)]
    omega
  · exact Nat.mul_le_mul_left _ ha
  · exact Nat.mul_le_mul ha hb

def points (c : Menu) (p : Plan) (n m : ℕ) := score c n (p.k n m) (p.l n m)

theorem points_mono (c : Menu) (p : Plan) {i j : ℕ} (step : i ≤ j) (cap : j ≤ 2*n) :
    points c p n i ≤ points c p n j :=
  score_mono c (nested p step n).1 (nested p step n).2 (quotas p cap).1 (quotas p cap).2.1

/-- At fixed sum, moving units away from the larger quota to the
smaller quota increases the product until they differ by at most one. -/
private theorem spread {a b : ℕ} (total : k+l = a+b) (order : b ≤ a) (larger : a ≤ k) :
    k*l ≤ a*b := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le larger
  have factor : l ≤ a := by omega
  have rest : b = l+d := by omega
  rw [rest, Nat.mul_add, Nat.add_mul]
  exact Nat.add_le_add_left ((Nat.mul_comm _ _).le.trans (Nat.mul_le_mul_right d factor)) _

theorem product_extrema (hk : k ≤ n) (hl : l ≤ n) (sum : k+l = m) :
    points .both .lead n m ≤ k*l ∧ k*l ≤ points .both .alternate n m := by
  simp only [points,score,Plan.l,Plan.k]
  constructor
  · rcases le_total k l with small|small
    · rw [Nat.mul_comm k l]
      apply spread _ small <;> omega
    · apply spread _ small <;> omega
  · by_cases high : (m+1)/2 ≤ k
    · apply spread _ _ high <;> omega
    · rw [Nat.mul_comm k l]
      apply spread <;> omega

/-- The best allocations for one menu are worst for the other. These
bounds hold for all feasible integer splits, not only three schedules. -/
theorem optimal (hk : k ≤ n) (hl : l ≤ n) (sum : k+l = m) :
    (points .either .alternate n m ≤ score .either n k l ∧
      score .either n k l ≤ points .either .lead n m) ∧
    (points .first .trail n m ≤ score .first n k l ∧
      score .first n k l ≤ points .first .lead n m) ∧
    (points .both .lead n m ≤ score .both n k l ∧
      score .both n k l ≤ points .both .alternate n m) := by
  have cap : m ≤ 2*n := by omega
  have sides := product_extrema hk hl sum
  refine ⟨?_,?_,sides⟩
  · simp only [points,score,(quotas .alternate cap).2.2,(quotas .lead cap).2.2,sum]
    exact ⟨Nat.sub_le_sub_left sides.2 _, Nat.sub_le_sub_left sides.1 _⟩
  · simp only [points,score,Plan.k]
    exact ⟨Nat.mul_le_mul_left _ (by omega),Nat.mul_le_mul_left _ (by omega)⟩

end Paper.Scale
