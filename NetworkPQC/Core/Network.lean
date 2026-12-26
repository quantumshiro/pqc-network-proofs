import NetworkPQC.Core.Control

/-!
# Interleaving and route selection

A delivery may be delayed, duplicated, reordered or chosen arbitrarily.
The receiver cannot change another node's snapshot or transition phase.
This is a safety model. It imposes no scheduling fairness.
-/

namespace NetworkPQC.Control

variable {Node K D R : Type}

abbrev Fabric (Node K D R : Type) := Node → State K D R
abbrev Delivery (Node K D R : Type) := Node × Event K D R

section Interleaving

variable [DecidableEq Node] [DecidableEq K]

def dispatch (gs : Node → Gate K D R) (f : Fabric Node K D R)
    (e : Delivery Node K D R) : Fabric Node K D R :=
  fun n => if n = e.1 then step (gs n) (f n) e.2 else f n

def execute (gs : Node → Gate K D R) (f : Fabric Node K D R)
    (es : List (Delivery Node K D R)) : Fabric Node K D R :=
  es.foldl (dispatch gs) f

def project (n : Node) (es : List (Delivery Node K D R)) : List (Event K D R) :=
  es.filterMap fun e => if n = e.1 then some e.2 else none

/-- Removing all events at other nodes gives the identical local state. -/
theorem project_execute (gs : Node → Gate K D R) (f : Fabric Node K D R)
    (es : List (Delivery Node K D R)) (n : Node) :
    execute gs f es n = run (gs n) (f n) (project n es) := by
  induction es generalizing f with
  | nil => rfl
  | cons e es ih =>
    change execute gs (dispatch gs f e) es n = _
    rw [ih]
    by_cases he : n = e.1 <;> simp [project, he, dispatch, run]

theorem execute_append (gs : Node → Gate K D R) (f : Fabric Node K D R)
    (xs ys : List (Delivery Node K D R)) :
    execute gs f (xs ++ ys) = execute gs (execute gs f xs) ys := List.foldl_append

theorem independent (gs : Node → Gate K D R) (f : Fabric Node K D R)
    (a b : Delivery Node K D R) (hne : a.1 ≠ b.1) :
    dispatch gs (dispatch gs f a) b = dispatch gs (dispatch gs f b) a := by
  funext n
  by_cases ha : n = a.1
  · subst n
    simp [dispatch, hne]
  · simp [dispatch, ha]

theorem execute_valid {gs : Node → Gate K D R} {f : Fabric Node K D R}
    (h : ∀ n, Valid (gs n) (f n)) (es : List (Delivery Node K D R)) (n : Node) :
    Valid (gs n) (execute gs f es n) := by
  rw [project_execute]
  exact run_valid (h n) _

theorem pq_persists (gs : Node → Gate K D R) (f : Fabric Node K D R)
    (past future : List (Delivery Node K D R)) (n : Node)
    (h : (execute gs f past n).phase.requires .pq = true) :
    (execute gs f (past ++ future) n).phase.requires .pq = true := by
  rw [execute_append, project_execute gs (execute gs f past)]
  exact Phase.pq_sticky (run_monotone _ _ _).1 h

/-- In the absence of reannouncements a missing entry cannot reappear,
even after arbitrarily many policy changes and snapshot refreshes. -/
theorem absent_stays_absent (gs : Node → Gate K D R) (f : Fabric Node K D R)
    (es : List (Delivery Node K D R)) (n : Node) (k : K) (r : R)
    (absent : (f n).table k ≠ some r) (silent : Event.announce r ∉ project n es) :
    (execute gs f es n).table k ≠ some r := by
  rw [project_execute]
  exact fun h => (run_source h).elim absent silent

end Interleaving

section Best

/-- Prefer the highest local score among the provided candidates.
The first occurrence breaks ties. -/
def best (score : R → Nat) : List R → Option R
  | [] => none
  | r :: rs =>
    match best score rs with
    | none => some r
    | some t => if score t ≤ score r then some r else some t

theorem best_none_iff (score : R → Nat) (rs : List R) :
    best score rs = none ↔ rs = [] := by
  cases rs with
  | nil => simp [best]
  | cons r rs =>
    rw [best]
    split
    · simp
    · split <;> simp

theorem best_spec {score : R → Nat} {rs : List R} {r : R}
    (h : best score rs = some r) : r ∈ rs ∧ ∀ x ∈ rs, score x ≤ score r := by
  induction rs generalizing r with
  | nil => simp [best] at h
  | cons a rs ih =>
    rw [best] at h
    split at h
    · rename_i he
      rw [(best_none_iff _ _).mp he]
      cases h
      simp
    · rename_i b he
      obtain ⟨hm, hmax⟩ := ih he
      split at h
      · rename_i hle
        cases h
        exact ⟨List.mem_cons_self, fun x hx => (List.mem_cons.mp hx).elim
          (fun he => by rw [he]; exact Nat.le_refl _) (fun hx' => Nat.le_trans (hmax x hx') hle)⟩
      · rename_i hlt
        cases h
        exact ⟨List.mem_cons_of_mem _ hm, fun x hx => (List.mem_cons.mp hx).elim
          (fun he => by rw [he]; omega) (hmax x)⟩

def choose (s : State K D R) (slots : List K) (score : R → Nat) : Option R :=
  best score (slots.filterMap s.table)

theorem chosen {s : State K D R} {slots : List K} {score : R → Nat} {r : R}
    (h : choose s slots score = some r) :
    (∃ k ∈ slots, s.table k = some r) ∧
    ∀ k ∈ slots, ∀ x, s.table k = some x → score x ≤ score r := by
  obtain ⟨hm, hmax⟩ := best_spec h
  exact ⟨List.mem_filterMap.mp hm, fun k hk x he =>
    hmax x (List.mem_filterMap.mpr ⟨k, hk, he⟩)⟩

theorem choose_available {s : State K D R} {slots : List K}
    {k : K} {r : R} (hk : k ∈ slots) (hr : s.table k = some r) (score : R → Nat) :
    ∃ x, choose s slots score = some x := by
  have hm : r ∈ slots.filterMap s.table := List.mem_filterMap.mpr ⟨k, hk, hr⟩
  cases he : choose s slots score with
  | some x => exact ⟨x, rfl⟩
  | none =>
    rw [(best_none_iff _ _).mp he] at hm
    contradiction

end Best

end NetworkPQC.Control
