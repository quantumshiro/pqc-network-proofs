import NetworkPQC.Core.Policy

/-!
# A protocol-independent, fail-closed control plane

The table is the protected candidate table, indexed by announcement slot.
Rechecking a snapshot is logically atomic. No asynchronous implementation,
crash recovery or global clock is assumed here. An announcement that fails
a check removes the previous candidate for that slot.
-/

namespace NetworkPQC.Control

variable {K D R : Type}

structure Gate (K D R : Type) where
  slot : R → K
  check : Phase → D → R → Bool

structure State (K D R : Type) where
  phase : Phase
  version : Nat
  data : D
  table : K → Option R

inductive Event (K D R : Type) where
  | announce (r : R)
  | withdraw (k : K)
  | advance (requested : Phase)
  | refresh (version : Nat) (data : D)

def initial (p : Phase) (v : Nat) (d : D) : State K D R := ⟨p, v, d, fun _ => none⟩

def keep (g : Gate K D R) (p : Phase) (d : D) (o : Option R) : Option R :=
  o.filter (g.check p d)

theorem keep_iff {g : Gate K D R} {p : Phase} {d : D} {o : Option R} {r : R} :
    keep g p d o = some r ↔ o = some r ∧ g.check p d r = true := by
  simp [keep, Option.filter_eq_some_iff]

def recheck (g : Gate K D R) (s : State K D R) (p : Phase) (v : Nat) (d : D) :
    State K D R := ⟨p, v, d, fun k => keep g p d (s.table k)⟩

def Valid (g : Gate K D R) (s : State K D R) : Prop :=
  ∀ k r, s.table k = some r → g.slot r = k ∧ g.check s.phase s.data r = true

theorem initial_valid (g : Gate K D R) (p : Phase) (v : Nat) (d : D) :
    Valid g (initial p v d) := by simp [Valid, initial]

theorem recheck_valid {g : Gate K D R} {s : State K D R} (hs : Valid g s)
    (p : Phase) (v : Nat) (d : D) : Valid g (recheck g s p v d) := by
  intro k r h
  obtain ⟨hm, hc⟩ := keep_iff.mp h
  exact ⟨(hs k r hm).1, hc⟩

variable [DecidableEq K]

/-- Advance one phase only. Reconfiguration events come from a trusted
local control plane. Versions are monotone local snapshot generations. -/
def step (g : Gate K D R) (s : State K D R) : Event K D R → State K D R
  | .announce r =>
    { s with table := fun k => if k = g.slot r then keep g s.phase s.data (some r) else s.table k }
  | .withdraw slot =>
    { s with table := fun k => if k = slot then none else s.table k }
  | .advance p =>
    if p.rank = s.phase.rank + 1 then recheck g s p s.version s.data else s
  | .refresh v d =>
    if s.version < v then recheck g s s.phase v d else s

theorem step_valid {g : Gate K D R} {s : State K D R} (hs : Valid g s)
    (e : Event K D R) : Valid g (step g s e) := by
  cases e with
  | announce x =>
    intro k r hr
    simp only [step] at hr ⊢
    split at hr
    · rename_i hk
      obtain ⟨he, hc⟩ := keep_iff.mp hr
      cases he
      exact ⟨hk.symm, hc⟩
    · exact hs k r hr
  | withdraw slot =>
    intro k r hr
    simp only [step] at hr ⊢
    split at hr
    · contradiction
    · exact hs k r hr
  | advance p | refresh _ _ =>
    rw [step]
    split
    · exact recheck_valid hs _ _ _
    · exact hs

theorem step_monotone (g : Gate K D R) (s : State K D R) (e : Event K D R) :
    s.phase.rank ≤ (step g s e).phase.rank ∧ s.version ≤ (step g s e).version := by
  cases e <;> simp only [step] <;> try split
  all_goals (try simp only [recheck])
  all_goals omega

theorem stale_ignored (g : Gate K D R) (s : State K D R) {v : Nat} (d : D)
    (hold : v ≤ s.version) : step g s (.refresh v d) = s := by
  simp [step, Nat.not_lt.mpr hold]

theorem withdrawn (g : Gate K D R) (s : State K D R) (k : K) :
    (step g s (.withdraw k)).table k = none := by simp [step]

theorem rejected_removes (g : Gate K D R) (s : State K D R) (r : R)
    (fail : g.check s.phase s.data r = false) :
    (step g s (.announce r)).table (g.slot r) = none := by
  simp [step, keep, fail]

theorem refresh_iff (g : Gate K D R) (s : State K D R) {v : Nat}
    (d : D) (hv : s.version < v) (k : K) (r : R) :
    (step g s (.refresh v d)).table k = some r ↔
      s.table k = some r ∧ g.check s.phase d r = true := by
  simp [step, hv, recheck, keep_iff]

theorem advance_iff (g : Gate K D R) (s : State K D R) {p : Phase}
    (hp : p.rank = s.phase.rank + 1) (k : K) (r : R) :
    (step g s (.advance p)).table k = some r ↔
      s.table k = some r ∧ g.check p s.data r = true := by
  simp [step, hp, recheck, keep_iff]

/-- No event except an announcement can introduce a new candidate. -/
theorem step_source {g : Gate K D R} {s : State K D R} {e : Event K D R} {k : K} {r : R}
    (h : (step g s e).table k = some r) : s.table k = some r ∨ e = .announce r := by
  cases e <;> simp only [step] at h
  · split at h
    · cases (keep_iff.mp h).1
      exact .inr rfl
    · exact .inl h
  · split at h
    · contradiction
    · exact .inl h
  all_goals
    split at h
    · exact .inl (keep_iff.mp h).1
    · exact .inl h

def run (g : Gate K D R) (s : State K D R) (events : List (Event K D R)) :=
  events.foldl (step g) s

theorem run_append (g : Gate K D R) (s : State K D R) (xs ys : List (Event K D R)) :
    run g s (xs ++ ys) = run g (run g s xs) ys := List.foldl_append

theorem run_valid {g : Gate K D R} {s : State K D R} (hs : Valid g s)
    (es : List (Event K D R)) : Valid g (run g s es) := by
  induction es generalizing s with
  | nil => exact hs
  | cons e es ih => exact ih (step_valid hs e)

theorem run_monotone (g : Gate K D R) (s : State K D R) (es : List (Event K D R)) :
    s.phase.rank ≤ (run g s es).phase.rank ∧ s.version ≤ (run g s es).version := by
  induction es generalizing s with
  | nil => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | cons e es ih =>
    obtain ⟨ha, hv⟩ := step_monotone g s e
    obtain ⟨ha', hv'⟩ := ih (step g s e)
    exact ⟨Nat.le_trans ha ha', Nat.le_trans hv hv'⟩

theorem run_source {g : Gate K D R} {s : State K D R} {es : List (Event K D R)}
    {k : K} {r : R} (h : (run g s es).table k = some r) :
    s.table k = some r ∨ Event.announce r ∈ es := by
  induction es generalizing s with
  | nil => exact .inl h
  | cons e es ih =>
    rcases ih (s := step g s e) h with h' | hm
    · rcases step_source h' with old | new
      · exact .inl old
      · exact .inr (List.mem_cons.mpr (.inl new.symm))
    · exact .inr (List.mem_cons_of_mem _ hm)

end NetworkPQC.Control
