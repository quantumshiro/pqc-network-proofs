import Scale
import Response

/-!
# From the two-group BGPsec survey to a probability target

The group law concerns the new signers. Only ASes 2 and 3 can stop in
the sampled window. A single signing loss at any site, including a new
signer, is still allowed in the separate test of robust placement.
-/

namespace Paper.Scale

open Finset Paper.Strata Paper.Probability Paper.Response NetworkPQC.Adoption
set_option autoImplicit false

/-- Only the participating ASes have to be represented. -/
structure Population (n : ℕ) where
  S : Finset ℕ
  G : Finset ℕ
  H : Finset ℕ
  fixed : Fixed S
  leftSize : G.card = n
  rightSize : H.card = n
  one : 1 ∈ G
  six : 600 ∈ H
  apart : Disjoint G H
  freshG : Disjoint S G
  freshH : Disjoint S H

abbrev Draw := Finset ℕ × Finset ℕ
abbrev Loss := Finset ℕ

def down (Z : Loss) : Bool := decide (3 ∈ Z)
def rescue (Z : Loss) : Bool := decide (3 ∈ Z ∧ 2 ∉ Z)

variable {n k l : ℕ} (P : Population n) (c : Menu)

def ready (d : Draw) := Paper.Comparisons.works P.S 1 c.demands (d.1 ∪ d.2)
def served (z : Draw × Loss) := meetsAll ((P.S ∪ (z.1.1 ∪ z.1.2)) \ z.2) 0 c.demands

/-- This event is exactly the original service test, not an independent
surrogate for the route set. The two marginal laws can be arbitrary. -/
theorem service_law (μ : Law Draw) (ν : Law Loss) (scope : ∀ Z ∈ ν.states, Z ⊆ {2,3}) :
    Affine μ ν (ready P c) rescue (served P c) (1 - ν.prob down) 1 := by
  apply fallback μ ν (ready P c) rescue down
  · intro Z _ h
    exact decide_eq_true (of_decide_eq_true h).1
  · intro d _ Z hZ
    simp only [served, ready, actual_iff c P.fixed _ (scope Z hZ), down, rescue,
      decide_eq_false_iff_not, decide_eq_true_eq]
    tauto

def Population.stage (hk : k ≤ n) (hl : l ≤ n) : Law Draw :=
  pair P.G P.H k l (hk.trans_eq P.leftSize.symm) (hl.trans_eq P.rightSize.symm)

include P in
theorem positive : 0 < n := (card_pos.mpr ⟨1,P.one⟩).trans_eq P.leftSize

theorem robust_rate (hk : k ≤ n) (hl : l ≤ n) :
    (P.stage hk hl).prob (ready P c) = value c n k l := by
  unfold Population.stage ready
  rw [works_prob c P.fixed P.one P.six P.apart, P.leftSize, P.rightSize,
      value_eq c (positive P) hk l]

/-- No state is duplicated by the product of group draws. Every pair
contains k+l previously unconfirmed ASes. -/
theorem stage_size (hk : k ≤ n) (hl : l ≤ n) {d : Draw} (hd : d ∈ (P.stage hk hl).states) :
    (P.S ∪ (d.1 ∪ d.2)).card = P.S.card + (k+l) := by
  rw [Population.stage,pair_states] at hd
  have hx := mem_powersetCard.mp (mem_product.mp hd).1
  have hy := mem_powersetCard.mp (mem_product.mp hd).2
  have sep := P.apart.mono hx.1 hy.1
  have outside := disjoint_union_right.mpr ⟨P.freshG.mono_right hx.1,P.freshH.mono_right hy.1⟩
  rw [card_union_of_disjoint outside,card_union_of_disjoint sep,hx.2,hy.2]

theorem window_product (hk : k ≤ n) (hl : l ≤ n)
    (ν : Law Loss) (scope : ∀ Z ∈ ν.states, Z ⊆ {2,3}) :
    ((P.stage hk hl).product ν).prob (served P c) =
      1 - ν.prob down + value c n k l * ν.prob rescue := by
  rw [(service_law P c _ _ scope).independent, one_mul, robust_rate]

theorem window_range (hk : k ≤ n) (hl : l ≤ n)
    (ν : Law Loss) (scope : ∀ Z ∈ ν.states, Z ⊆ {2,3}) (a : ℚ) :
    (∃ π, (P.stage hk hl).Couples ν π ∧ π.prob (served P c) = a) ↔
    1 - ν.prob down + lower (value c n k l) (ν.prob rescue) ≤ a ∧
    a ≤ 1 - ν.prob down + upper (value c n k l) (ν.prob rescue) := by
  let μ := P.stage hk hl
  have h := (service_law P c μ ν scope).range a
  have valid := (Law.joint_range μ ν (ready P c) rescue _).mp ⟨_,Law.product_couples μ ν,rfl⟩
  have le : lower (μ.prob (ready P c)) (ν.prob rescue) ≤
      upper (μ.prob (ready P c)) (ν.prob rescue) := valid.1.trans valid.2
  dsimp only at h
  simp only [one_mul,min_eq_left (add_le_add_right le _),max_eq_right (add_le_add_right le _)] at h
  simpa only [μ,robust_rate] using h

/-- Independent one-percent losses, with no probability assigned to
outages outside the two ASes on the primary and backup paths. -/
def lossLaw : Law Loss where
  states := {∅,{2},{3},{2,3}}
  mass Z := (if Z = ∅ then 9801 else if Z = {2,3} then 1 else 99 : ℚ) / 10000
  nonneg := by decide +kernel
  total := by decide +kernel

theorem loss_scope : ∀ Z ∈ lossLaw.states, Z ⊆ {2,3} := by decide +kernel
theorem rates : lossLaw.prob down = 1/100 ∧ lossLaw.prob rescue = 99/10000 ∧
    lossLaw.prob (fun Z => decide (2 ∈ Z)) = 1/100 := by decide +kernel

inductive Basis where
  | product | all
  deriving DecidableEq, Repr

def Basis.num : Basis → ℕ | .product => 25 | .all => 1247
def Basis.den : Basis → ℕ | .product => 33 | .all => 1250

def sufficient {I J : Type} (μ : Law I) (ν : Law J)
    (live : I × J → Bool) (mode : Basis) (g : ℚ) : Prop :=
  match mode with
  | .product => g ≤ (μ.product ν).prob live
  | .all => ∀ π, μ.Couples ν π → g ≤ π.prob live

/-- The general inverse test works for the six-AS example and the larger
survey. Here p is the primary failure rate and q excludes the cases in
which a ready alternative can help. The product branch avoids division
even for perfectly simultaneous losses. -/
def required (b : Basis) (g p q r : ℚ) : Prop :=
  match b with
  | .product => g+p-1 ≤ r * (p-q)
  | .all => g ≤ 1-p ∨ g+q ≤ r

theorem required_iff {I J : Type} {μ : Law I} {ν : Law J} {E : I → Bool} {F : J → Bool}
    {live : I × J → Bool} {p q : ℚ} (h : Affine μ ν E F live (1-p) 1)
    (rate : ν.prob F = p-q) (b : Basis) (g : ℚ) :
    sufficient μ ν live b g ↔ required b g p q (μ.prob E) := by
  cases b
  · simp only [sufficient,required,h.independent,one_mul,rate]
    constructor <;> intro hyp <;> linarith
  · have v := (Law.joint_range μ ν E F _).mp ⟨_, Law.product_couples μ ν, rfl⟩
    have le : lower (μ.prob E) (ν.prob F) ≤ upper (μ.prob E) (ν.prob F) :=
      v.1.trans v.2
    simp only [sufficient,required,h.guarantee,one_mul,
      min_eq_left (add_le_add_right le _)]
    rw [lower,rate,← sub_le_iff_le_add', le_max_iff]
    constructor <;> rintro (small | large)
    · left; linarith
    · right; linarith
    · left; linarith
    · right; linarith

theorem required_default (b : Basis) (r : ℚ) :
    required b (9975/10000) (1/100) (1/10000) r ↔ (b.num : ℚ) / b.den ≤ r := by
  cases b
  · simp only [required,Basis.num,Basis.den,Nat.cast_ofNat]
    constructor <;> intro hyp <;> linarith
  · simp only [required,Basis.num,Basis.den,Nat.cast_ofNat]
    rw [or_iff_right (by decide +kernel)]
    constructor <;> intro hyp <;> linarith

theorem default_test {I : Type} {μ : Law I} {E : I → Bool} {live : I × Loss → Bool}
    (h : Affine μ lossLaw E rescue live (1 - lossLaw.prob down) 1) (b : Basis) :
    sufficient μ lossLaw live b (9975/10000) ↔ (b.num : ℚ) / b.den ≤ μ.prob E := by
  rw [rates.1] at h
  rw [required_iff (q := 1/10000) h (by rw [rates.2.1]; decide +kernel),required_default]

def achieves (μ : Law Draw) (mode : Basis) : Prop :=
  sufficient μ lossLaw (served P c) mode (9975/10000)

theorem threshold (μ : Law Draw) (b : Basis) :
    achieves P c μ b ↔ (b.num : ℚ) / b.den ≤ μ.prob (ready P c) :=
  default_test (service_law P c μ lossLaw loss_scope) b

/-- The same integer comparisons as in the offline checker are equivalent
to the statements about all signers and all joint distributions. -/
theorem test_iff (hk : k ≤ n) (hl : l ≤ n) (b : Basis) :
    achieves P c (P.stage hk hl) b ↔ b.num * (n*n) ≤ b.den * score c n k l := by
  have bp : 0 < (b.den : ℚ) := by cases b <;> decide +kernel
  have np : 0 < ((n*n : ℕ) : ℚ) := by exact_mod_cast Nat.mul_pos (positive P) (positive P)
  rw [threshold,robust_rate, value,div_le_div_iff₀ bp np,mul_comm (score c n k l : ℚ)]
  norm_cast

end Paper.Scale
