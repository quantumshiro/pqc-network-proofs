import ScaleTargets
import RankCoupling

/-!
# One fixed pair of orders for the entire rollout

The thresholds from the subset calculation apply to full random
permutations. In the dependent case the reverse or equal ranks of two
specified signers attain the minimum at every pair of quotas at once.
-/

namespace Paper.Scale

open Finset Paper.Probability Paper.Strata Paper.Response Paper.Prefixes Paper.RankCoupling

set_option autoImplicit false

abbrev Orders := List ℕ × List ℕ
variable {n k l m : ℕ} (P : Population n) (c : Menu) (p : Plan)

def passesAt (k l : ℕ) (z : Orders) := ready P c (picks k l z)
def passes (m : ℕ) := passesAt P c (p.k n m) (p.l n m)
def available (m : ℕ) (z : Orders × Loss) :=
  served P c (picks (p.k n m) (p.l n m) z.1,z.2)

theorem passes_mono {i j : ℕ} (le : i ≤ j) (z : Orders) :
    passes P c p i z → passes P c p j z :=
  stage_mono (nested p le n).1 (nested p le n).2 z

theorem order_service (μ : Law Orders) (ν : Law Loss) (scope : ∀ Z ∈ ν.states, Z ⊆ {2,3})
    (m : ℕ) :
    Affine μ ν (passes P c p m) rescue (available P c p m) (1 - ν.prob down) 1 := by
  apply fallback μ ν (passes P c p m) rescue down
  · intro Z _ h
    exact decide_eq_true (of_decide_eq_true h).1
  · intro z _ Z hZ
    simp only [available,served,passes,passesAt,ready,actual_iff c P.fixed _ (scope Z hZ),
      down,rescue,decide_eq_false_iff_not,decide_eq_true_eq]
    tauto

def Population.independent : Law Orders := (orderLaw P.G).product (orderLaw P.H)

theorem independent_rate (hk : k ≤ n) (hl : l ≤ n) :
    P.independent.prob (passesAt P c k l) = value c n k l := by
  rw [← robust_rate P c hk hl]
  exact pair_prob _ _ (ready P c)

def Population.linked (rev : Bool) : Law Orders :=
  link rev P.one P.six P.leftSize P.rightSize

theorem linked_ok (rev : Bool) :
    (orderLaw P.G).Couples (orderLaw P.H) (P.linked rev) :=
  couples rev P.one P.six P.leftSize P.rightSize

private theorem linked_rate (rev : Bool) (hk : k ≤ n) (hl : l ≤ n) :
    (P.linked rev).prob (passesAt P c k l) =
      offset c.test ((k : ℚ)/n) ((l : ℚ)/n) +
      Response.slope c.test * ((if rev then k+l-n else min k l : ℕ) / (n : ℚ)) := by
  have h := groups_law P c hk hl _ (atQuotas_couples (linked_ok P rev)
    (hk.trans_eq P.leftSize.symm) (hl.trans_eq P.rightSize.symm))
  rw [atQuotas_prob,atQuotas_prob] at h
  refine h.trans ?_
  cases rev <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [← same_prefixes P.one P.six P.leftSize P.rightSize hk hl]
    rfl
  · rw [← opposite_prefixes P.one P.six P.leftSize P.rightSize hk hl]
    rfl

/-- Equal ranks are worst for an OR. Opposite ranks are worst for an AND.
The one-signer requirement is unaffected by the coupling. -/
def unfavorable : Menu → Bool
  | .either | .first => false
  | .both => true

theorem linked_worst (hk : k ≤ n) (hl : l ≤ n) :
    (P.linked (unfavorable c)).prob (passesAt P c k l) = (worst c n k l : ℚ)/n := by
  rw [linked_rate P c _ hk hl]
  cases c <;> simp [offset,Response.slope,Menu.test,bit,worst,unfavorable]
  rcases le_total (k : ℚ) (l : ℚ) with ord|ord
  · rw [min_eq_left ord,max_eq_right ord]; ring
  · rw [min_eq_right ord,max_eq_left ord]; ring

theorem order_bound {μ : Law Orders} (joint : (orderLaw P.G).Couples (orderLaw P.H) μ)
    (hk : k ≤ n) (hl : l ≤ n) :
    (worst c n k l : ℚ)/n ≤ μ.prob (passesAt P c k l) := by
  have actual := atQuotas_couples joint (hk.trans_eq P.leftSize.symm) (hl.trans_eq P.rightSize.symm)
  have lower := ((group_range P c hk hl _).mp ⟨_, actual, rfl⟩).1
  rw [atQuotas_prob,least_eq c (positive P)] at lower
  exact lower

variable (g : Grouping)

def allowed (μ : Law Orders) : Prop :=
  match g with
  | .independent => μ = P.independent
  | .arbitrary => (orderLaw P.G).Couples (orderLaw P.H) μ

def limiting : Law Orders :=
  match g with
  | .independent => P.independent
  | .arbitrary => P.linked (unfavorable c)

theorem limiting_ok : allowed P g (limiting P c g) := by
  cases g
  · rfl
  · exact linked_ok P _

theorem limiting_rate (cap : m ≤ 2*n) :
    (limiting P c g).prob (passes P c p m) = (g.num c p n m : ℚ) / g.den n := by
  cases g
  · exact independent_rate P c (quotas p cap).1 (quotas p cap).2.1
  · exact linked_worst P c (quotas p cap).1 (quotas p cap).2.1

theorem limiting_le {μ : Law Orders} (ok : allowed P g μ) (cap : m ≤ 2*n) :
    (limiting P c g).prob (passes P c p m) ≤ μ.prob (passes P c p m) := by
  cases g
  · change μ = P.independent at ok
    subst μ
    exact le_rfl
  · rw [limiting_rate P c p _ cap]
    exact order_bound P c ok (quotas p cap).1 (quotas p cap).2.1

/-- This quantifies over laws on full orders and full outage sets.
The same minimum works for a rollout without any resampling. -/
def orderTarget (b : Basis) (m : ℕ) : Prop :=
  ∀ μ, allowed P g μ →
    sufficient μ lossLaw (available P c p m) b (9975/10000)

theorem order_iff (b : Basis) (cap : m ≤ 2*n) :
    orderTarget P c p g b m ↔ target g c p P b cap := by
  have bp : 0 < (b.den : ℚ) := by cases b <;> decide +kernel
  have gp : 0 < (g.den n : ℚ) := by
    have pos := positive P
    cases g <;> simp [Grouping.den,pos]
  have lhs : orderTarget P c p g b m ↔
      (b.num : ℚ) / b.den ≤ (limiting P c g).prob (passes P c p m) := by
    simp only [orderTarget, default_test (order_service P c p _ lossLaw loss_scope m)]
    exact ⟨fun h => h _ (limiting_ok P c g),
      fun h _ ok => h.trans (limiting_le P c p g ok cap)⟩
  rw [lhs,limiting_rate P c p g cap,target_iff,div_le_div_iff₀ bp gp,
    mul_comm (g.num c p n m : ℚ)]
  norm_cast

theorem minimum_orders (s : Size) (Q : Population s.width) (b : Basis)
    (cap : m ≤ 2*s.width) :
    orderTarget Q c p g b m ↔ minimum s g b c p ≤ m :=
  (order_iff Q c p g b cap).trans (minimum_iff _ _ _ s Q b cap)

end Paper.Scale
