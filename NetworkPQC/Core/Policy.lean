module

public import Std

@[expose] public section

/-!
# Staged verification policies

A lane is an independent evidence requirement. Its meaning (including the
trust store to consult) is supplied by each protocol. The phase is trusted
local configuration, never selected by the sender.
-/

namespace NetworkPQC

inductive Lane where
  | classical
  | pq
  deriving DecidableEq, Repr, Inhabited

theorem Lane.forall (P : Lane → Prop) :
    (∀ l, P l) ↔ P .classical ∧ P .pq :=
  ⟨fun h => ⟨h _, h _⟩, fun ⟨hc, hp⟩ l => by cases l <;> assumption⟩

inductive Phase where
  | legacy
  | dual
  | pqOnly
  deriving DecidableEq, Repr, Inhabited

namespace Phase

def rank : Phase → Nat
  | .legacy => 0
  | .dual => 1
  | .pqOnly => 2

def requires : Phase → Lane → Bool
  | .legacy, .pq | .pqOnly, .classical => false
  | _, _ => true

def passes (phase : Phase) (evidence : Lane → Bool) : Bool :=
  match phase with
  | .legacy => evidence .classical
  | .dual => evidence .classical && evidence .pq
  | .pqOnly => evidence .pq

theorem passes_iff (p : Phase) (e : Lane → Bool) :
    p.passes e = true ↔ ∀ l, p.requires l = true → e l = true := by
  cases p <;> simp [passes, Lane.forall, requires]

/-- The first transition turns on the PQ requirement. Retirement of the
classical lane removes a requirement, so acceptance itself is not monotone. -/
theorem pq_sticky {a b : Phase} (h : a.rank ≤ b.rank)
    (ha : a.requires .pq = true) : b.requires .pq = true := by
  cases a <;> cases b <;> simp_all [rank, requires]

theorem pq_of_passes {p : Phase} {e : Lane → Bool}
    (hp : p ≠ .legacy) (he : p.passes e = true) : e .pq = true :=
  (passes_iff _ _).mp he .pq (by cases p <;> simp_all [requires])

theorem dual_refines (e : Lane → Bool) :
    dual.passes e = true ↔ legacy.passes e = true ∧ pqOnly.passes e = true := by
  simp [passes]

/-- Exact fault tolerance criterion. A policy guarantees an arbitrary safety
property under individual lane implications iff it requires a sound lane.
The necessity proof takes evidence to be the requirement bits themselves. -/
theorem robust_iff (p : Phase) (sound : Lane → Prop) :
    (∀ (e : Lane → Bool) (safe : Prop),
      (∀ l, sound l → e l = true → safe) → p.passes e = true → safe) ↔
    ∃ l, p.requires l = true ∧ sound l := by
  constructor
  · intro guarantee
    exact guarantee p.requires _ (fun l h e => ⟨l, e, h⟩)
      ((passes_iff _ _).mpr fun _ he => he)
  · rintro ⟨l, needed, reliable⟩ e _ hs hp
    exact hs l reliable ((passes_iff _ _).mp hp l needed)

end Phase

/-- A disjunction over independently validated lanes protects a property
for *all* evidence assignments exactly when both lanes protect it. -/
theorem any_robust_iff (sound : Lane → Prop) :
    (∀ (e : Lane → Bool) (safe : Prop),
      (∀ l, sound l → e l = true → safe) → (e .classical || e .pq) = true → safe) ↔
    ∀ l, sound l := by
  constructor
  · intro guarantee l
    apply guarantee (fun k => decide (k = l))
    · intro k hk hkl
      simpa [of_decide_eq_true hkl] using hk
    · cases l <;> simp
  · intro all e _ reliable h
    rcases Bool.or_eq_true _ _ |>.mp h with h | h
    · exact reliable _ (all _) h
    · exact reliable _ (all _) h

end NetworkPQC
