import ProtocolLaws
import ParallelServices

/-!
# Combining several checks when only the input marginals are known

Each task may have its own finite state space, local pass condition and
admissible laws. No shared latent variable or independence is assumed.
The output event requires all tasks. A local state of one task must not
be identified with a coordinate of another unless the equality is
explicitly enforced. The examples below concern separate attempts.
-/

namespace Paper.ServiceEvents

open Finset Paper.Probability Paper.ParallelServices Paper.ProtocolLaws

set_option autoImplicit false

section Intervals
variable {I : Type} [Fintype I] [DecidableEq I] {Ω : I → Type}
  (E : ∀ i, Ω i → Bool) (allows : ∀ i, Law (Ω i) → Prop)
  (L U : I → ℚ)

/-- A joint law is constrained through its local laws. -/
def possible (a : ℚ) : Prop :=
  ∃ (μ : ∀ i, Law (Ω i)) (π : Law (∀ i, Ω i)),
    (∀ i, allows i (μ i)) ∧ Marginals μ π ∧ π.prob (every E) = a

/-- To realize a simultaneous pass rate a, choose each local rate as
max(L i,a). If a raises any lower endpoint, the corresponding test
alone has failure probability 1-a. -/
theorem compose (admissible : ∀ i, L i ≤ U i)
    (interval : ∀ i (x : ℚ), (∃ μ, allows i μ ∧ μ.prob (E i) = x) ↔ L i ≤ x ∧ x ≤ U i)
    (a : ℚ) :
    possible E allows a ↔
      max 0 (1 - ∑ i, (1 - L i)) ≤ a ∧ a ≤ 1 ∧ ∀ i, a ≤ U i := by
  constructor
  · rintro ⟨μ, π, ok, marg, hit⟩
    have localBounds i := (interval i _).mp ⟨_,ok i,rfl⟩
    obtain ⟨lo,mid,high⟩ := (joint_range μ E a).mp ⟨π,marg,hit⟩
    refine ⟨le_trans ?_ lo,mid,fun i => (high i).trans (localBounds i).2⟩
    exact max_le_max le_rfl (sub_le_sub_left
      (sum_le_sum fun i _ => sub_le_sub_left (localBounds i).1 _) _)
  · rintro ⟨lo,mid,high⟩
    have choice (i : I) : ∃ μ, allows i μ ∧ μ.prob (E i) = max (L i) a :=
      (interval i _).mpr ⟨le_max_left _ _,max_le (admissible i) (high i)⟩
    choose μ ok hit using choice
    have bound : 1 - ∑ i, (1 - (μ i).prob (E i)) ≤ a := by
      by_cases all : ∀ i, a ≤ L i
      · simp only [hit, fun i => max_eq_left (all i)]
        exact (le_max_right _ _).trans lo
      · push Not at all
        obtain ⟨i,hi⟩ := all
        have single := single_le_sum (s := univ) (f := fun j => 1 - (μ j).prob (E j))
          (fun j _ => sub_nonneg.mpr ((μ j).bounds _).2) (mem_univ i)
        rw [hit i,max_eq_right hi.le] at single
        linarith
    obtain ⟨π,marg,eq⟩ := (joint_range μ E a).mpr
      ⟨max_le ((le_max_left _ _).trans lo) bound,mid,fun i => by rw [hit]; exact le_max_right _ _⟩
    exact ⟨μ,π,ok,marg,eq⟩

end Intervals

section Protocols
variable {I : Type} [Fintype I] [DecidableEq I] (tests : I → Event)

def tasks (i : I) := check id id (tests i).test
def trials (_ : I) (μ : Law (Bool × Bool)) := left.Couples right μ

/-- There are two unknown dependencies: the relation between the inputs
of a single task and the relation between separate tasks. -/
theorem range (a : ℚ) :
    possible (tasks tests) trials a ↔
      max 0 (1 - ∑ i, (1 - ((tests i).row.1 : ℚ)/100)) ≤ a ∧ a ≤ 1 ∧
      ∀ i, a ≤ ((tests i).row.2.2 : ℚ)/100 := by
  apply compose (tasks tests) trials (fun i => ((tests i).row.1 : ℚ)/100)
    (fun i => ((tests i).row.2.2 : ℚ)/100)
  · intro i
    cases tests i <;> decide +kernel
  · exact fun i => (example_report (tests i)).2

theorem product :
    (independent (fun _ : I => left.product right)).prob (every (tasks tests)) =
      ∏ i, ((tests i).row.2.1 : ℚ)/100 := by
  rw [independent_prob]
  exact prod_congr rfl fun i _ => (example_report (tests i)).1

/-- Two separate probes. The second is not conditional on the first. -/
def probes (i : Bool) : Event := if i then .tls13 else .dnssec

theorem probe_range (a : ℚ) :
    possible (tasks probes) trials a ↔ 0 ≤ a ∧ a ≤ 45/100 := by
  rw [range, Fintype.sum_bool, Bool.forall_bool]
  simp only [probes, Event.row, ↓reduceIte, Bool.false_eq_true, Nat.cast_ofNat]
  rw [max_eq_left (by decide +kernel)]
  constructor
  · rintro ⟨lo,_,h⟩
    exact ⟨lo,by linarith⟩
  · rintro ⟨lo,hi⟩
    exact ⟨lo,by linarith,by constructor <;> linarith⟩

/-- If each probe uses product inputs but the two probes may be
dependent, their one-probe rates are fixed at 40 and 65 percent. -/
theorem probe_between (a : ℚ) :
    (∃ π, Marginals (fun _ : Bool => left.product right) π ∧
      π.prob (every (tasks probes)) = a) ↔ 5/100 ≤ a ∧ a ≤ 40/100 := by
  rw [joint_range, Fintype.sum_bool, Bool.forall_bool]
  have d : (left.product right).prob (tasks probes false) = 40/100 :=
    (example_report .dnssec).1
  have t : (left.product right).prob (tasks probes true) = 65/100 :=
    (example_report .tls13).1
  rw [d,t,max_eq_right (by decide +kernel)]
  constructor
  · rintro ⟨lo,_,h⟩
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨lo,hi⟩
    exact ⟨by linarith,by linarith,by constructor <;> linarith⟩

theorem probe_independent :
    (independent (fun _ : Bool => left.product right)).prob (every (tasks probes)) = 26/100 := by
  rw [product, Fintype.prod_bool]
  decide +kernel

end Protocols

end Paper.ServiceEvents
