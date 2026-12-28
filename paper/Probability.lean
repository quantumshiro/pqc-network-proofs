import Comparisons
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Probabilities for a specified finite rollout law

Each outcome may carry a placement, an outage, or both. Outcomes need
not be equally likely. The same law must be used on both sides of a
comparison unless a coupling is given. The receiver coverage check is
separate from the availability of a prechecked candidate.
-/

namespace Paper.Probability

open Finset NetworkPQC.Adoption NetworkPQC.Adoption.KnownSigners
open Paper.Comparisons
set_option autoImplicit false

/-- Exact finite probabilities. A zero-weight state stays in the sample
space but plays no role in a probability-one statement. -/
structure Law (Ω : Type) where
  states : Finset Ω
  mass : Ω → ℚ
  nonneg : ∀ x ∈ states, 0 ≤ mass x
  total : ∑ x ∈ states, mass x = 1

namespace Law
variable {Ω : Type} (μ : Law Ω)

def prob (event : Ω → Bool) : ℚ :=
  ∑ x ∈ μ.states, if event x then μ.mass x else 0

theorem bounds (E : Ω → Bool) : 0 ≤ μ.prob E ∧ μ.prob E ≤ 1 := by
  constructor
  · exact sum_nonneg fun x hx => by split <;> first | exact μ.nonneg x hx | exact le_rfl
  · calc
      μ.prob E ≤ ∑ x ∈ μ.states, μ.mass x :=
        sum_le_sum fun x hx => by split <;> first | exact le_rfl | exact μ.nonneg x hx
      _ = 1 := μ.total

theorem mono {E F : Ω → Bool} (step : ∀ x ∈ μ.states, E x → F x) :
    μ.prob E ≤ μ.prob F := by
  apply sum_le_sum
  intro x hx
  by_cases e : E x
  · simp [e, step x hx e]
  · simp only [ite_eq_right e]
    split <;> first | exact μ.nonneg x hx | exact le_rfl

theorem prob_congr {E F : Ω → Bool} (h : ∀ x ∈ μ.states, E x = F x) :
    μ.prob E = μ.prob F :=
  sum_congr rfl fun x hx => by rw [h x hx]

theorem complement (E : Ω → Bool) :
    μ.prob (fun x => !E x) = 1 - μ.prob E := by
  apply eq_sub_iff_add_eq.mpr
  rw [prob, prob, ← sum_add_distrib, ← μ.total]
  exact sum_congr rfl fun x _ => by cases E x <;> simp

theorem prob_one_iff (E : Ω → Bool) :
    μ.prob E = 1 ↔ ∀ x ∈ μ.states, 0 < μ.mass x → E x := by
  have h : μ.prob (fun x => !E x) = 0 ↔
      ∀ x ∈ μ.states, 0 < μ.mass x → E x := by
    unfold prob
    rw [sum_eq_zero_iff_of_nonneg (fun x hx => by split <;> first | exact μ.nonneg x hx | exact le_rfl)]
    constructor
    · intro zero x hx pos
      by_contra fail
      exact pos.ne' (by simpa [fail] using zero x hx)
    · intro all x hx
      rcases (μ.nonneg x hx).eq_or_lt with zero | pos
      · simp [← zero]
      · simp [all x hx pos]
  rwa [complement, sub_eq_zero, eq_comm (a := (1 : ℚ))] at h

theorem inclusion_exclusion (E F : Ω → Bool) :
    μ.prob (fun x => E x || F x) + μ.prob (fun x => E x && F x) =
      μ.prob E + μ.prob F := by
  unfold prob
  rw [← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => by cases e : E x <;> cases f : F x <;> simp [e, f]

theorem frechet (E F : Ω → Bool) :
    max 0 (μ.prob E + μ.prob F - 1) ≤ μ.prob (fun x => E x && F x) ∧
      μ.prob (fun x => E x && F x) ≤ min (μ.prob E) (μ.prob F) := by
  constructor
  · refine max_le (μ.bounds _).1 ?_
    have upper := (μ.bounds (fun x => E x || F x)).2
    have identity := μ.inclusion_exclusion E F
    linarith
  · exact le_min (μ.mono fun _ _ h => (Bool.and_eq_true _ _ ▸ h).1)
      (μ.mono fun _ _ h => (Bool.and_eq_true _ _ ▸ h).2)

/-- Normalize any nonnegative weights with positive total mass. -/
def fromWeights (W : Finset Ω) (w : Ω → ℚ) (hn : ∀ x ∈ W, 0 ≤ w x)
    (hp : 0 < ∑ x ∈ W, w x) : Law Ω where
  states := W
  mass x := w x / ∑ y ∈ W, w y
  nonneg x hx := div_nonneg (hn x hx) hp.le
  total := by rw [← sum_div, div_self hp.ne']

def uniform (W : Finset Ω) (h : W.Nonempty) : Law Ω :=
  fromWeights W (fun _ => 1) (fun _ _ => zero_le_one) (by
    simpa using (Nat.cast_pos (α := ℚ)).mpr (card_pos.mpr h))

theorem uniform_prob (W : Finset Ω) (h : W.Nonempty) (E : Ω → Bool) :
    (uniform W h).prob E = ((W.filter fun x => E x).card : ℚ) / W.card := by
  unfold prob uniform fromWeights
  simp only [sum_const, nsmul_eq_mul, mul_one]
  rw [← sum_boole, sum_div]
  exact sum_congr rfl fun x _ => by split <;> simp_all

end Law

section Placement

variable {V Ω : Type} [LinearOrder V] {U S : Finset V}
  {m t : ℕ} {ds : List (List (List V))}

/-- Sampling an eligible set of exactly m additions uniformly gives the
published share, including the two constant cases. -/
theorem uniform_eq_share (hm : m ≤ (U \ S).card) :
    (Law.uniform ((U \ S).powersetCard m) (powersetCard_nonempty.mpr hm)).prob
      (works S t ds) = (countPassing U S t ds m : ℚ) / ways (U \ S).card m := by
  rw [Law.uniform_prob, countPassing_eq, card_powersetCard, ways_eq]
  rfl

/-- A law with full support gives probability one exactly at the
distribution-free guarantee. No claim about zero-weight placements is
possible from probability one alone. -/
theorem full_support_iff (μ : Law (Finset V)) (si : S ⊆ U)
    (states : μ.states = (U \ S).powersetCard m)
    (positive : ∀ X ∈ μ.states, 0 < μ.mass X) :
    μ.prob (works S t ds) = 1 ↔ All U S m t ds := by
  rw [μ.prob_one_iff, ← full_iff si, countPassing_eq, totalPassing, ways_eq,
      ← card_powersetCard, ← states]
  constructor
  · intro h
    exact congrArg Finset.card (filter_true_of_mem fun x hx => h x hx (positive x hx))
  · intro eq X hX _
    have same := eq_of_subset_of_card_le (filter_subset _ _) eq.ge
    have member : X ∈ μ.states.filter (fun Y => meetsAll (S ∪ Y) t ds) := by
      rw [same]
      exact hX
    exact (mem_filter.mp member).2

/-- A nested coupling is enough for monotonicity, even under an
arbitrary distribution on rollout orders. -/
theorem nested_mono (μ : Law Ω) {X Y : Ω → Finset V}
    (step : ∀ w ∈ μ.states, X w ⊆ Y w) :
    μ.prob (fun w => works S t ds (X w)) ≤
      μ.prob (fun w => works S t ds (Y w)) :=
  μ.mono fun w hw => works_mono (step w hw)

/-- The same coupling also works for realized outages, provided both
stages are tested against the same potential failure set. -/
theorem realized_mono (μ : Law Ω) (Z : Ω → Finset V) {X Y : Ω → Finset V}
    (step : ∀ w ∈ μ.states, X w ⊆ Y w) :
    μ.prob (fun w => meetsAll ((S ∪ X w) \ Z w) 0 ds) ≤
      μ.prob (fun w => meetsAll ((S ∪ Y w) \ Z w) 0 ds) :=
  μ.mono fun w hw => meetsAll_mono
    (sdiff_subset_sdiff_left _ (union_subset_union Subset.rfl (step w hw)))

/-- If the observed loss affects at most t active signers, a placement
that passes the robust test still has a path at every demand. -/
theorem realized_of_robust {D Z : Finset V} (ok : meetsAll D t ds)
    (small : (D ∩ Z).card ≤ t) : meetsAll (D \ Z) 0 ds := by
  have live := meetsAll_iff.mp ok (D ∩ Z) inter_subset_left small
  rw [sdiff_inter_self_left] at live
  apply meetsAll_iff.mpr
  intro B _ size
  rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero size), sdiff_empty]
  exact live

/-- For a joint law on signer placements and losses, the lost mass
of robust placements is at most the mass of over-budget outages.
The law may correlate deployment and outage identities arbitrarily. -/
theorem availability_lower (μ : Law Ω) (D Z : Ω → Finset V) :
    max 0 (μ.prob (fun w => meetsAll (D w) t ds) -
      μ.prob (fun w => decide (t < (D w ∩ Z w).card))) ≤
        μ.prob (fun w => meetsAll (D w \ Z w) 0 ds) := by
  let ok := fun w => meetsAll (D w) t ds
  let over := fun w => decide (t < (D w ∩ Z w).card)
  have inside : μ.prob (fun w => ok w && !over w) ≤
      μ.prob (fun w => meetsAll (D w \ Z w) 0 ds) := by
    apply μ.mono
    intro w _ h
    obtain ⟨good, small⟩ := (Bool.and_eq_true _ _).mp h
    exact realized_of_robust good (by simpa [over] using small)
  have lower := (μ.frechet ok (fun w => !over w)).1
  rw [μ.complement, show μ.prob ok + (1 - μ.prob over) - 1 =
    μ.prob ok - μ.prob over by ring] at lower
  exact lower.trans inside

end Placement

end Paper.Probability
