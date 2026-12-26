module

public import NetworkPQC.Threshold.Backup

@[expose] public section

/-!
# Fitting a targeted rollout in an explicit probability budget

All integer charges use the same external unit. Fixed keys are charged
once per observation and position, even when no new nodes are enrolled.
The cap concerns a sufficient upper bound. It is not a failure threshold.
-/

namespace NetworkPQC.Threshold

structure Budget where
  ceiling : ℕ
  residual : ℕ
  fixed : ℕ
  perNode : ℕ
  perPosition : ℕ
  deriving Repr

namespace Budget

variable (b : Budget)

/-- H observations, L possible signature positions. -/
def keyCost (H L : ℕ) := H * (L * b.perPosition)

def base (H L : ℕ) := b.residual + b.fixed * b.keyCost H L

def slope (H L : ℕ) := b.perNode * b.keyCost H L

def charge (H L m : ℕ) := b.base H L + m * b.slope H L

theorem expansion (H L m : ℕ) :
    b.charge H L m = b.residual + (b.fixed + m * b.perNode) * (H * (L * b.perPosition)) := by
  simp only [charge, base, slope, keyCost, Nat.add_mul, Nat.add_assoc, Nat.mul_assoc]

/-- If the base cost already exceeds the budget there is no admissible
count. Zero marginal cost permits the full population. -/
def maximum (N H L : ℕ) : Option ℕ :=
  if b.ceiling < b.base H L then none
  else if b.slope H L = 0 then some N
  else some (min N ((b.ceiling - b.base H L) / b.slope H L))

theorem maximum_iff (N H L m : ℕ) :
    (∃ cap, b.maximum N H L = some cap ∧ m ≤ cap) ↔
      m ≤ N ∧ b.charge H L m ≤ b.ceiling := by
  unfold maximum charge
  split
  · constructor
    · rintro ⟨_, eq, _⟩
      contradiction
    · rintro ⟨_, _⟩
      omega
  · split
    · next zero => simp [zero]; omega
    · next pos =>
      simp only [Option.some.injEq, exists_eq_left', le_min_iff,
        Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero pos)]
      omega

end Budget

namespace Topology

open Finset

variable {V : Type*} [LinearOrder V] {U : Finset V} {fs : List (Family V)} {m t : ℕ}

/-- Existence at *exactly* m. Unused places can be filled from U without
losing resilience, since a witness still fits in the larger rollout. -/
theorem exact_count_iff (sub : ∀ G ∈ fs, ∀ p ∈ G, p ⊆ U) (hm : m ≤ U.card) :
    (∃ D ⊆ U, D.card = m ∧ Robust D t (fun live => ∀ G ∈ fs, Available G live)) ↔
      least U.card (joint t fs) ≤ m := by
  rw [← optimal_iff sub hm]
  constructor
  · rintro ⟨D, hd, eq, ok⟩
    exact ⟨D, hd, eq.le, ok⟩
  · rintro ⟨D, hd, small, ok⟩
    obtain ⟨A, incl, subU, size⟩ := exists_subsuperset_card_eq hd small hm
    exact ⟨A, subU, size, joint_iff.mp (available_mono incl (joint_iff.mpr ok))⟩

/-- Return the lower endpoint without rebuilding the candidate family. -/
theorem recommended_cost {D : Finset V} (sub : ∀ G ∈ fs, ∀ p ∈ G, p ⊆ U)
    (ok : recommend (joint t fs) = some D) : least U.card (joint t fs) = D.card := by
  obtain ⟨hd, feasible, small⟩ := joint_recommend sub ok
  have le := card_le_card hd
  have upper := (exact_count_iff sub le).mp ⟨D, hd, rfl, feasible⟩
  obtain ⟨A, _, eq, works⟩ :=
    (exact_count_iff (t := t) sub (upper.trans le)).mpr le_rfl
  exact le_antisymm upper ((small A works).trans eq.le)

/-- Exact interval for a plan plus a bound on its allocated charge. -/
theorem window_iff (b : Budget) (H L : ℕ) (sub : ∀ G ∈ fs, ∀ p ∈ G, p ⊆ U) :
    (∃ D ⊆ U, D.card = m ∧ Robust D t (fun live => ∀ G ∈ fs, Available G live) ∧
      b.charge H L m ≤ b.ceiling) ↔
    least U.card (joint t fs) ≤ m ∧
      ∃ cap, b.maximum U.card H L = some cap ∧ m ≤ cap := by
  rw [Budget.maximum_iff]
  constructor
  · rintro ⟨D, hd, size, good, ok⟩
    have hm : m ≤ U.card := size ▸ card_le_card hd
    exact ⟨(exact_count_iff sub hm).mp ⟨D, hd, size, good⟩, hm, ok⟩
  · rintro ⟨lo, hm, ok⟩
    obtain ⟨D, hd, size, good⟩ := (exact_count_iff sub hm).mpr lo
    exact ⟨D, hd, size, good, ok⟩

end Topology

end NetworkPQC.Threshold
