import OrderGuarantee
import NestedCoupling

/-!
# Calendar consistency of the availability bounds

Each curve describes one law on pairs of complete orders and one
potential outage set. The law does not depend on the observed stage.
-/

namespace Paper.Scale

open Paper.Probability Paper.Strata Paper.Response

set_option autoImplicit false
variable {n : ℕ} (P : Population n) (c : Menu) (p : Plan)

/-- Any fixed distribution of orders, including nonuniform ones. -/
theorem same_windows (μ : Law Orders) (ν : Law Loss)
    (scope : ∀ Z ∈ ν.states, Z ⊆ {2,3}) :
    ∃ lo hi, μ.Couples ν lo ∧ μ.Couples ν hi ∧ ∀ m ≤ 2*n,
      lo.prob (available P c p m) =
        1 - ν.prob down + lower (μ.prob (passes P c p m)) (ν.prob rescue) ∧
      hi.prob (available P c p m) =
        1 - ν.prob down + upper (μ.prob (passes P c p m)) (ν.prob rescue) := by
  have step : ∀ i j, i ≤ j → j ≤ 2*n → ∀ w ∈ μ.states,
      passes P c p i w → passes P c p j w :=
    fun _ _ le _ w _ => passes_mono P c p le w
  obtain ⟨lo,cl,L⟩ := nested_lower μ ν (passes P c p) rescue (2*n) step
  obtain ⟨hi,ch,H⟩ := nested_upper μ ν (passes P c p) rescue (2*n) step
  refine ⟨lo,hi,cl,ch,?_⟩
  intro m cap
  have h := order_service P c p μ ν scope m
  rw [h _ cl,h _ ch,L m cap,H m cap,one_mul,one_mul]
  exact ⟨rfl,rfl⟩

def compatible (μ : Law Orders) (b : Basis) (π : Law (Orders × Loss)) : Prop :=
  μ.Couples lossLaw π ∧ (b = .product → π = μ.product lossLaw)

theorem same_minimum (μ : Law Orders) (b : Basis) :
    ∃ π, compatible μ b π ∧ ∀ m ≤ 2*n, ∀ g : ℚ,
      g ≤ π.prob (available P c p m) ↔ sufficient μ lossLaw (available P c p m) b g := by
  cases b
  · exact ⟨_,⟨Law.product_couples _ _,fun _ => rfl⟩,fun _ _ _ => Iff.rfl⟩
  · obtain ⟨lo,_,cl,_,pair⟩ := same_windows P c p μ lossLaw loss_scope
    refine ⟨lo,⟨cl,by simp⟩,?_⟩
    intro m cap g
    have h := order_service P c p μ lossLaw loss_scope m
    have v := (Law.joint_range μ lossLaw (passes P c p m) rescue _).mp ⟨_,cl,rfl⟩
    have le : lower (μ.prob (passes P c p m)) (lossLaw.prob rescue) ≤
        upper (μ.prob (passes P c p m)) (lossLaw.prob rescue) := v.1.trans v.2
    simp only [sufficient,h.guarantee,one_mul,min_eq_left (add_le_add_right le _),(pair m cap).1]

/-- In both dimensions of uncertainty the same laws witness all failures
before the first certified addition count, then meet the target forever
on the rest of this finite schedule. -/
theorem one_experiment (s : Size) (Q : Population s.width) (g : Grouping) (b : Basis) :
    ∃ μ π, allowed Q g μ ∧ compatible μ b π ∧ ∀ m ≤ 2*s.width,
      9975/10000 ≤ π.prob (available Q c p m) ↔ minimum s g b c p ≤ m := by
  obtain ⟨π,ok,attain⟩ := same_minimum Q c p (limiting Q c g) b
  refine ⟨_,π,limiting_ok Q c g,ok,?_⟩
  intro m cap
  rw [attain m cap,← minimum_orders c p g s Q b cap]
  constructor
  · intro low μ valid
    rw [default_test (order_service Q c p μ lossLaw loss_scope m)]
    rw [default_test (order_service Q c p _ lossLaw loss_scope m)] at low
    exact low.trans (limiting_le Q c p g valid cap)
  · intro ok
    exact ok _ (limiting_ok Q c g)

end Paper.Scale
