module

public import NetworkPQC.IKEv2.Handshake

@[expose] public section

/-!
# Executable one-proposal planner

The product of offered methods is intended for small configurations.
Candidate order is enumeration order, independent of responder
preference. The AUTH class is an explicit input to the comparison.
-/

namespace NetworkPQC.IKEv2

def combinations : List (List (Option Method)) → List (List (Option Method))
  | [] => [[]]
  | o :: os =>
    (if o.isEmpty then [none] else o).flatMap fun pick =>
      (combinations os).map (pick :: ·)

theorem combinations_iff (os : List (List (Option Method))) (xs : List (Option Method)) :
    xs ∈ combinations os ↔ slotsOK os xs = true := by
  induction os generalizing xs with
  | nil => cases xs <;> simp [combinations,slotsOK]
  | cons o os ih =>
    cases xs with
    | nil => simp [combinations,slotsOK]
    | cons x xs =>
      cases o <;> cases x <;> simp [combinations,slotsOK,ih] <;> grind

def Proposal.choices (o : Proposal) : List Choice :=
  o.first.flatMap fun first => (combinations o.slots).map (Choice.mk first)

theorem Proposal.mem_choices (o : Proposal) (c : Choice) :
    c ∈ o.choices ↔ c.first ∈ o.first ∧ slotsOK o.slots c.slots = true := by
  cases c
  simp [choices,combinations_iff]

/-- A planner for an explicitly finite configuration, not a packet
parser. Skip overlarge inputs before enumerating the product. -/
def plans (i r : Peer) (o : Proposal) (p : Policy) (pq : Method → Bool)
    (authPQ : Bool) (budget : Nat) : List Choice :=
  if o.slots.length ≤ 7 then
    o.choices.filter fun c => decide (
      (Init.mk 0 i r o c).Agreed ∧ p.permits pq c.methods authPQ ∧ c.extra.length+2 ≤ budget)
  else []

variable {i r : Peer} {o : Proposal} {c : Choice} {p : Policy} {pq : Method → Bool}
    {authPQ : Bool} {budget : Nat}

/-- A plan is returned exactly if there is a complete synthetic
execution within budget for that choice and authentication class.
The tag is chosen when the INIT messages actually exist. -/
theorem mem_plans_iff (tag : Nat) :
    c ∈ plans i r o p pq authPQ budget ↔
      ∃ (rs : List Round) (a : Auth), a.pq = authPQ ∧ rs.length+2 ≤ budget ∧
        authorize p pq ⟨tag,i,r,o,c⟩ rs a = true := by
  rw [within_budget_iff,plans]
  by_cases h : o.slots.length ≤ 7
  · rw [ite_eq_left h,List.mem_filter,decide_eq_true_eq]
    constructor
    · exact fun h => h.2
    · rintro ⟨ok,perm,bound⟩
      exact ⟨(o.mem_choices _).mpr ⟨ok.1,ok.2.2.1⟩,ok,perm,bound⟩
  · rw [ite_eq_right h]
    simp [Init.Agreed,h]

theorem plans_empty_iff (tag : Nat) :
    plans i r o p pq authPQ budget = [] ↔
    ∀ (c : Choice) (rs : List Round) (a : Auth),
      a.pq = authPQ → rs.length+2 ≤ budget →
        authorize p pq ⟨tag,i,r,o,c⟩ rs a = false := by
  constructor
  · intro empty c rs a label bound
    cases h : authorize p pq ⟨tag,i,r,o,c⟩ rs a with
    | false => rfl
    | true =>
      have mem := (mem_plans_iff tag).mpr ⟨rs,a,label,bound,h⟩
      simp [empty] at mem
  · intro exclude
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro c mem
    obtain ⟨rs,a,label,bound,ok⟩ := (mem_plans_iff tag).mp mem
    rw [exclude c rs a label bound] at ok
    contradiction

end NetworkPQC.IKEv2
