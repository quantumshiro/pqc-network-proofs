module

public import NetworkPQC.Migration.Schedule

@[expose] public section

/-!
# Compatibility of messages crossing a migration wave

A directed test describes an emission on the left and its evaluation on
the right. Traffic can be sent at every integer tick. Every delay from
zero through the test's bound is possible. Wave n becomes visible after
tick n. Blocks within a wave are atomic. Time has no terminal deadline.

An old message can cross even an atomic change of a single vertex. A
receiver that rejects old messages must wait for them to drain. This
file treats uninterrupted traffic, without pausing sends or buffering
messages to wait for a different configuration.
-/

namespace NetworkPQC.Migration

open Finset

variable {V : Type} {tests : List (Test V)} {time : V → ℕ}
  {D : Test V → ℕ} {U : Finset V} {k : ℕ}

/-- At tick n, a vertex x has changed exactly when time x < n. -/
def InFlight (tests : List (Test V)) (time : V → ℕ) (D : Test V → ℕ) : Prop :=
  ∀ e ∈ tests, ∀ n d : ℕ, d ≤ D e →
    e.eval (decide (time e.left < n)) (decide (time e.right < n + d)) = true

theorem InFlight.gap (h : InFlight tests time D) {e : Test V} (mem : e ∈ tests)
    (bad : e.rightOnly = false) : time e.left + D e ≤ time e.right := by
  by_contra! later
  have last := h e mem (time e.left) (D e) le_rfl
  simp [Test.eval,later,bad] at last

/-- The delay-zero case forces the ordinary prerequisite order. The last
old emission isolates the only additional inequality, including at self edges. -/
theorem inFlight_iff :
    InFlight tests time D ↔ endpoints tests = true ∧ Ordered (needs tests) time ∧
      ∀ e ∈ tests, e.rightOnly = false → time e.left + D e ≤ time e.right := by
  constructor
  · intro h
    refine ⟨endpoints_iff.mpr ?_,?_,fun _ mem bad => h.gap mem bad⟩
    · intro e mem
      let n := time e.left + time e.right + 1
      have l : time e.left < n := by unfold n; omega
      have r : time e.right < n := by unfold n; omega
      exact ⟨by simpa [Test.eval] using h e mem 0 0 (Nat.zero_le _),
        by simpa [Test.eval,l,r] using h e mem n 0 (Nat.zero_le _)⟩
    · intro x y edge
      obtain ⟨e,mem,dep⟩ := List.mem_flatMap.mp edge
      rcases mem_needs.mp dep with ⟨bad,rfl,rfl⟩ | ⟨bad,rfl,rfl⟩
      · by_contra! later
        have mixed := h e mem (time e.right) 0 (Nat.zero_le _)
        simp [Test.eval,later,bad] at mixed
      · exact (Nat.le_add_right ..).trans (h.gap mem bad)
  · rintro ⟨ok,ord,gap⟩ e mem n d hd
    obtain ⟨old,new⟩ := endpoints_iff.mp ok e mem
    by_cases l : time e.left < n <;> by_cases r : time e.right < n + d
    · simp [Test.eval,l,r,new]
    · have pass : e.leftOnly = true := by
        apply Bool.eq_true_of_not_eq_false
        intro bad
        have dep : Depends (needs tests) e.left e.right :=
          List.mem_flatMap.mpr ⟨e,mem,mem_needs.mpr (.inl ⟨bad,rfl,rfl⟩)⟩
        have order := ord dep
        omega
      simp [Test.eval,l,r,pass]
    · have pass : e.rightOnly = true := by
        apply Bool.eq_true_of_not_eq_false
        intro bad
        have delay := gap e mem bad
        omega
      simp [Test.eval,l,r,pass]
    · simp [Test.eval,l,r,old]

theorem inFlight_zero_iff [DecidableEq V] (scope : Scoped tests U) :
    InFlight tests time (fun _ => 0) ↔ Atomic tests U time := by
  rw [inFlight_iff,atomic_iff scope]
  refine ⟨fun h => ⟨h.1,h.2.1⟩, fun h => ⟨h.1,h.2,?_⟩⟩
  intro e mem bad
  exact h.2 (List.mem_flatMap.mpr ⟨e,mem,mem_needs.mpr (.inr ⟨bad,rfl,rfl⟩)⟩)

/-- A strict delay requirement inside a single component is impossible.
Reachability is reflexive, so the condition also detects self edges. -/
def NoDelayCycle (tests : List (Test V)) (D : Test V → ℕ) : Prop :=
  ¬∃ e ∈ tests, e.rightOnly = false ∧ 0 < D e ∧ Reach (needs tests) e.left e.right

theorem InFlight.noDelayCycle (h : InFlight tests time D) : NoDelayCycle tests D := by
  rintro ⟨e,mem,bad,positive,path⟩
  have order := (inFlight_iff.mp h).2.1.reach path
  have gap := h.gap mem bad
  omega

theorem InFlight.self_delay (h : InFlight tests time D) {e : Test V} (mem : e ∈ tests)
    (same : e.left = e.right) (bad : e.rightOnly = false) : D e = 0 := by
  have gap := h.gap mem bad
  rw [same] at gap
  omega

/-- Insert enough idle ticks between distinct waves for even the longest
transit. Multiplication by a positive integer preserves the batch bound. -/
def transitScale (tests : List (Test V)) (D : Test V → ℕ) : ℕ :=
  (tests.map D).toFinset.sup id + 1

theorem delay_lt_scale {e : Test V} (mem : e ∈ tests) :
    D e < transitScale tests D :=
  Nat.lt_succ_of_le (Finset.le_sup (f := id)
    (List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,mem,rfl⟩)))

theorem AtMost.scaled (bound : AtMost U time k) {m : ℕ} (pos : 0 < m) :
    AtMost U (fun x => time x * m) k := by
  intro n
  rcases (batch U (fun x => time x * m) n).eq_empty_or_nonempty with empty | ⟨x,hx⟩
  · simp [empty]
  · refine le_trans (card_le_card ?_) (bound (time x))
    intro y hy
    obtain ⟨mem,eq⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem,Nat.eq_of_mul_eq_mul_right pos
      (eq.trans (mem_filter.mp hx).2.symm)⟩

variable [LinearOrder V]

def transitSchedule (U : Finset V) (tests : List (Test V)) (D : Test V → ℕ) (x : V) : ℕ :=
  schedule U (needs tests) x * transitScale tests D

theorem atMost_transitSchedule (scope : Scoped tests U) :
    AtMost U (transitSchedule U tests D) (minimum U (needs tests)) :=
  (atMost_schedule scope.internal).scaled (Nat.succ_pos _)

theorem inFlight_transitSchedule (scope : Scoped tests U)
    (ok : endpoints tests = true) (acyclic : NoDelayCycle tests D) :
    InFlight tests (transitSchedule U tests D) D := by
  apply inFlight_iff.mpr
  have ord := ordered_schedule scope.internal
  have stretched : Ordered (needs tests) (transitSchedule U tests D) :=
    fun _ _ dep => Nat.mul_le_mul_right _ (ord dep)
  refine ⟨ok,stretched,?_⟩
  intro e mem bad
  have dep : Depends (needs tests) e.right e.left :=
    List.mem_flatMap.mpr ⟨e,mem,mem_needs.mpr (.inr ⟨bad,rfl,rfl⟩)⟩
  by_cases zero : D e = 0
  · rw [zero,Nat.add_zero]
    exact stretched dep
  have earlier : schedule U (needs tests) e.left < schedule U (needs tests) e.right := by
    apply lt_of_le_of_ne (ord dep)
    intro eq
    obtain ⟨l,r⟩ := scope e mem
    exact acyclic ⟨e,mem,bad,Nat.pos_of_ne_zero zero,
      ((same_wave_iff scope.internal l r).mp eq).1⟩
  have enough := Nat.mul_le_mul_right (transitScale tests D) earlier
  rw [Nat.succ_mul] at enough
  exact (Nat.add_le_add_left (delay_lt_scale (D := D) mem).le _).trans enough

theorem inFlight_minimum (scope : Scoped tests U) :
    (∃ time, InFlight tests time D ∧ AtMost U time k) ↔
      endpoints tests = true ∧ minimum U (needs tests) ≤ k ∧ NoDelayCycle tests D := by
  constructor
  · rintro ⟨_,run,bound⟩
    obtain ⟨ok,ord,_⟩ := inFlight_iff.mp run
    exact ⟨ok,lower scope.internal ord bound,run.noDelayCycle⟩
  · rintro ⟨ok,width,acyclic⟩
    exact ⟨_,inFlight_transitSchedule scope ok acyclic,
      fun n => (atMost_transitSchedule scope n).trans width⟩

/-- Check feasibility by reachability on the finite inventory, without
enumerating time or delay values. The inventory must cover both endpoints. -/
def transitFeasible (U : Finset V) (tests : List (Test V)) (D : Test V → ℕ) (k : ℕ) :=
  endpoints tests && decide (minimum U (needs tests) ≤ k) &&
    tests.all fun e => decide (e.rightOnly = false → 0 < D e →
      e.right ∉ closure U (needs tests) e.left)

theorem transitFeasible_iff (scope : Scoped tests U) :
    transitFeasible U tests D k = true ↔
      ∃ time, InFlight tests time D ∧ AtMost U time k := by
  rw [inFlight_minimum scope]
  simp only [transitFeasible,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,and_assoc]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  constructor
  · rintro h ⟨e,mem,bad,pos,path⟩
    exact h e mem bad pos ((mem_closure scope.internal (scope e mem).1).mpr path)
  · intro h e mem bad pos hit
    exact h ⟨e,mem,bad,pos,(mem_closure scope.internal (scope e mem).1).mp hit⟩

theorem transitFeasible_schedule (scope : Scoped tests U)
    (ok : transitFeasible U tests D k = true) :
    InFlight tests (transitSchedule U tests D) D ∧ AtMost U (transitSchedule U tests D) k := by
  obtain ⟨ends,width,cycles⟩ := (inFlight_minimum scope).mp ((transitFeasible_iff scope).mp ok)
  exact ⟨inFlight_transitSchedule scope ends cycles,
    fun n => (atMost_transitSchedule scope n).trans width⟩

end NetworkPQC.Migration
