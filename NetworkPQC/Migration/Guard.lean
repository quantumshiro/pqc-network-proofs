module

public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-!
# Sender timing under receiver and delivery uncertainty

A send at tick n is checked at n + d. The receiver uses the new policy
at and after tick t. The sender knows inclusive bounds on t and d.
One choice per send must work for every pair in the two intervals.
-/

namespace NetworkPQC.Migration

open Finset

structure Timing where
  earliest : ℕ
  latest : ℕ
  fast : ℕ
  slow : ℕ
  deriving Repr, DecidableEq

namespace Timing

variable {w : Timing} {n t d : ℕ} {P : Bool → Prop}

def Valid (w : Timing) : Prop := w.earliest ≤ w.latest ∧ w.fast ≤ w.slow

def Possible (w : Timing) (t d : ℕ) : Prop :=
  w.earliest ≤ t ∧ t ≤ w.latest ∧ w.fast ≤ d ∧ d ≤ w.slow

/-- The predicate may express any application-specific check on a
message. False is the old policy, true is the new one. -/
def Robust (w : Timing) (n : ℕ) (P : Bool → Prop) : Prop :=
  ∀ t d, w.Possible t d → P (decide (t ≤ n+d))

theorem robust_iff (ok : w.Valid) :
    w.Robust n P ↔ (n+w.fast < w.latest → P false) ∧ (w.earliest ≤ n+w.slow → P true) := by
  constructor
  · intro all
    constructor
    · intro h
      simpa [Nat.not_le_of_lt h] using all w.latest w.fast ⟨ok.1,le_rfl,le_rfl,ok.2⟩
    · intro h
      simpa [h] using all w.earliest w.slow ⟨le_rfl,ok.1,ok.2,le_rfl⟩
  · rintro ⟨old,new⟩ t d ⟨a,b,c,e⟩
    by_cases h : t ≤ n + d
    · simpa [h] using new (by omega)
    · simpa [h] using old (by omega)

/-- These endpoints are truncated at tick zero. -/
def start (w : Timing) := w.earliest - w.slow
def stop (w : Timing) := w.latest - w.fast
def band (w : Timing) := Ico w.start w.stop
def width (w : Timing) := w.stop - w.start

theorem mem_band : n ∈ w.band ↔ n + w.fast < w.latest ∧ w.earliest ≤ n + w.slow := by
  rw [band,mem_Ico,start,stop]
  omega

theorem both_iff (ok : w.Valid) (hn : n ∈ w.band) :
    w.Robust n P ↔ P false ∧ P true := by
  obtain ⟨a,b⟩ := mem_band.mp hn
  rw [robust_iff ok,and_congr (imp_iff_right a) (imp_iff_right b)]

theorem count (w : Timing) : w.band.card = w.width := Nat.card_Ico ..

/-- With enough lead time, uncertainty in the policy transition and
variation in delivery time contribute additively. -/
theorem width_exact (ok : w.Valid) (lead : w.slow ≤ w.earliest) :
    w.width = (w.latest - w.earliest) + (w.slow - w.fast) := by
  obtain ⟨a,b⟩ := ok
  unfold width start stop
  omega

theorem empty_iff (ok : w.Valid) (lead : w.slow ≤ w.earliest) :
    w.band = ∅ ↔ w.earliest = w.latest ∧ w.fast = w.slow := by
  rw [← card_eq_zero,count,width_exact ok lead]
  obtain ⟨a,b⟩ := ok
  omega

end Timing

end NetworkPQC.Migration
