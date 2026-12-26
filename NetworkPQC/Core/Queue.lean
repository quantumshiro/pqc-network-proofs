module

public import Mathlib.Data.List.Induction

@[expose] public section

/-!
# Deterministic work queue

The unit can be bytes of verification input, signature checks or any other
additive work measure. Work arrives before each service quantum. Saturating
subtraction models a server that cannot save unused service for a later slot.
-/

namespace NetworkPQC.Queue

def debt (budget : Nat) (arrivals : List Nat) : Nat :=
  arrivals.foldl (fun pending work => pending + work - budget) 0

@[simp] theorem debt_nil (budget : Nat) : debt budget [] = 0 := rfl

theorem debt_snoc (budget x : Nat) (xs : List Nat) :
    debt budget (xs ++ [x]) = debt budget xs + x - budget := by
  simp [debt]

/-- Exact end-of-trace backlog criterion, for every possible burst.
Unused service before the start of a suffix cannot help it. -/
theorem debt_le_iff (budget : Nat) (xs : List Nat) (cap : Nat) :
    debt budget xs ≤ cap ↔
    ∀ front tail, xs = front ++ tail → tail.sum ≤ tail.length * budget + cap := by
  induction xs using List.reverseRec generalizing cap with
  | nil =>
    constructor
    · intro _ front tail he
      have := congrArg List.length he
      simp at this
      have hn : tail.length = 0 := by omega
      simp [List.eq_nil_of_length_eq_zero hn]
    · intro _
      simp
  | append_singleton xs x ih =>
    rw [debt_snoc]
    constructor
    · intro h front tail he
      induction tail using List.reverseRec with
      | nil => simp
      | append_singleton tail y _ =>
        rw [← List.append_assoc] at he
        obtain ⟨he', hy⟩ := List.append_inj he (by
          have := congrArg List.length he
          simp at this
          simp only [List.length_append]
          omega)
        cases hy
        have hprev := (ih (cap + budget - x)).mp (by omega) front tail he'
        simp only [List.sum_append, List.sum_singleton, List.length_append,
          List.length_singleton, Nat.succ_mul]
        omega
    · intro h
      have hx := h xs [x] rfl
      simp at hx
      have hprev : debt budget xs ≤ cap + budget - x := by
        apply (ih _).mpr
        intro front tail he
        have ht := h front (tail ++ [x]) (by rw [← List.append_assoc, he])
        simp only [List.sum_append, List.sum_singleton, List.length_append,
          List.length_singleton, Nat.succ_mul] at ht
        omega
      omega

/-- A sustained overload adds exactly the excess per time slot. -/
theorem constant_overload {budget work : Nat} (h : budget ≤ work) (n : Nat) :
    debt budget (List.replicate n work) = n * (work - budget) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ', debt_snoc, ih, Nat.succ_mul]
    omega

/-- The budget must be respected on every contiguous interval to prevent
a bound from being crossed at *any* prefix, not merely at the end. -/
theorem all_prefixes_iff (budget : Nat) (xs : List Nat) (cap : Nat) :
    (∀ a b, xs = a ++ b → debt budget a ≤ cap) ↔
    ∀ a burst b, xs = a ++ burst ++ b → burst.sum ≤ burst.length * budget + cap := by
  constructor
  · intro h a burst b he
    exact (debt_le_iff _ _ _).mp (h _ _ he) a burst rfl
  · intro h a b he
    apply (debt_le_iff _ _ _).mpr
    intro front tail split
    exact h front tail b (by rw [he, split])

/-- The precise concurrency limit for equal-cost arrivals in one slot.
If past debt already exceeds service plus cap, zero new arrivals may
still fail. Keeping this side condition avoids a saturated-subtraction bug. -/
theorem simultaneous_iff (budget cap : Nat) (past : List Nat) {work : Nat}
    (positive : 0 < work) (k : Nat) :
    debt budget (past ++ [k * work]) ≤ cap ↔
      debt budget past ≤ budget + cap ∧
      k ≤ (budget + cap - debt budget past) / work := by
  rw [debt_snoc, Nat.le_div_iff_mul_le positive]
  omega

end NetworkPQC.Queue
