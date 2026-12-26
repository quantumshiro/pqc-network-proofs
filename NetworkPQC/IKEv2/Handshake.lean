module

public import NetworkPQC.IKEv2.Exchanges

@[expose] public section

/-!
# IKE_AUTH and authorization of one initial IKE SA

Local verification supplies the result, the transcript to which it applies
and the assurance class of peer authentication. The comparison below is
at the level of abstract, unambiguous identifiers for the checked content,
not bytes or an implementation of IntAuth. The authenticated binding
includes the pair of IKE_SA_INIT messages and both directions of every
intermediate exchange. The final key generation is checked locally.
-/

namespace NetworkPQC.IKEv2

structure Round where
  event : Event
  requestTag : Nat
  responseTag : Nat
  deriving Repr, DecidableEq

def headers (rs : List Round) := rs.map Round.event

structure Binding where
  initTag : Nat
  proposal : Proposal
  choice : Choice
  rounds : List Round
  authID : Nat
  generation : Nat
  deriving Repr, DecidableEq

def bindTo (x : Init) (rs : List Round) (g : Nat) : Binding :=
  ⟨x.tag,x.proposal,x.choice,rs,g+1,g⟩

structure Auth where
  bound : Binding
  verified : Bool
  pq : Bool
  deriving Repr, DecidableEq

/-- These requirements are trusted local settings. Both apply in
addition to a successful IKE_AUTH exchange. -/
structure Policy where
  exchange : Bool
  authentication : Bool
  deriving Repr, DecidableEq

def strict : Policy := ⟨true,true⟩

def Policy.permits (p : Policy) (pq : Method → Bool) (ms : List Method) (authPQ : Bool) : Prop :=
  (p.exchange = true → ∃ m ∈ ms, pq m = true) ∧
  (p.authentication = true → authPQ = true)

instance (p : Policy) (pq : Method → Bool) (ms : List Method) (authPQ : Bool) :
    Decidable (p.permits pq ms authPQ) := by unfold Policy.permits; infer_instance

/-- Gate one SA. PQ use is tested on the completed request history. -/
def authorize (p : Policy) (pq : Method → Bool) (x : Init) (rs : List Round) (a : Auth) : Bool :=
  decide x.Agreed &&
    match run (start x.choice) (headers rs) with
    | none => false
    | some t =>
      decide (t.pending = [] ∧ a.verified = true ∧ a.bound = bindTo x rs t.generation ∧
        p.permits pq (x.choice.first :: (headers rs).map Event.request) a.pq)

variable {x : Init} {p : Policy} {pq : Method → Bool} {rs : List Round} {a : Auth}

theorem authorize_iff : authorize p pq x rs a = true ↔
    x.Agreed ∧ headers rs = schedule 0 x.choice.extra ∧
    a.verified = true ∧ a.bound = bindTo x rs rs.length ∧
    p.permits pq x.choice.methods a.pq := by
  rw [authorize,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨agreed,ok⟩
    cases hr : run (start x.choice) (headers rs) with
    | none => simp [hr] at ok
    | some t =>
      rw [hr] at ok
      obtain ⟨empty,auth,bound,perm⟩ := of_decide_eq_true ok
      obtain ⟨req,_,gen⟩ := run_prefix hr
      rw [empty,List.append_nil] at req
      rw [req] at perm
      simp only [headers,List.length_map] at gen
      rw [gen] at bound
      exact ⟨agreed,completed_iff.mp ⟨t,hr,empty⟩,auth,bound,perm⟩
  · rintro ⟨agreed,trace,auth,bound,perm⟩
    obtain ⟨t,hr,empty⟩ := completed_iff.mpr trace
    obtain ⟨req,_,gen⟩ := run_prefix hr
    rw [empty,List.append_nil] at req
    simp only [headers,List.length_map] at gen
    simp only [hr,req,gen,decide_eq_true_eq]
    exact ⟨agreed,empty,auth,bound,perm⟩

theorem completed_methods (ok : authorize p pq x rs a = true) :
    (headers rs).map Event.request = x.choice.extra ∧
    (headers rs).map Event.response = x.choice.extra ∧
    a.bound.generation = rs.length ∧ a.bound.authID = rs.length+1 := by
  obtain ⟨_,trace,_,bound,_⟩ := authorize_iff.mp ok
  simp [trace,bound,bindTo]

theorem round_count (ok : authorize p pq x rs a = true) :
    rs.length = x.choice.extra.length := by
  have eq := congrArg List.length (authorize_iff.mp ok).2.1
  simpa [headers] using eq

/-- A premature IKE_AUTH cannot authorize this initial SA, regardless of
any claims in the offered or selected transforms. -/
theorem incomplete_rejected (early : rs.length < x.choice.extra.length) :
    authorize p pq x rs a = false := by
  cases h : authorize p pq x rs a with
  | false => rfl
  | true => exact False.elim ((Nat.ne_of_lt early) (round_count h))

theorem missing_support (old : pq x.choice.first = false) (required : p.exchange = true)
    (absent : x.initiator.intermediate = false ∨ x.responder.intermediate = false ∨
      ¬ ∃ k ∈ x.initiator.methods, k ∈ x.responder.methods ∧ pq k = true) :
    authorize p pq x rs a = false := by
  cases h : authorize p pq x rs a with
  | false => rfl
  | true =>
    obtain ⟨agreed,_,_,_,perm⟩ := authorize_iff.mp h
    obtain ⟨i,r,common⟩ := agreed.shared_pq old (perm.1 required)
    simp [i,r,common] at absent

/-- A transcript accepted in two contexts pins both INIT messages,
the normalized negotiation and every request and response. -/
theorem bound_agreement {y : Init} {other : List Round}
    (ok : authorize p pq x rs a = true) (ok' : authorize p pq y other a = true) :
    x.tag = y.tag ∧ x.proposal = y.proposal ∧ x.choice = y.choice ∧ rs = other := by
  have eq := (authorize_iff.mp ok).2.2.2.1.symm.trans (authorize_iff.mp ok').2.2.2.1
  simp only [bindTo,Binding.mk.injEq] at eq
  exact ⟨eq.1,eq.2.1,eq.2.2.1,eq.2.2.2.1⟩

/-- A synthetic successful execution for the budget result. Tags are
opaque; this is not a construction of cryptographic authentication. -/
def exampleRounds (c : Choice) : List Round :=
  (schedule 0 c.extra).map fun e => ⟨e,e.requestID,e.responseID⟩

theorem example_headers (c : Choice) : headers (exampleRounds c) = schedule 0 c.extra := by
  simp [headers,exampleRounds,Function.comp_def]

/-- Exact capability in an ideal, loss-free execution with successful
AUTH of the specified assurance class. Count one initial round, one
per selected non-NONE ADDKE, and one IKE_AUTH round. -/
theorem within_budget_iff (budget : Nat) (authPQ : Bool) :
    (∃ (rs : List Round) (a : Auth), a.pq = authPQ ∧ rs.length+2 ≤ budget ∧
      authorize p pq x rs a = true) ↔
      x.Agreed ∧ p.permits pq x.choice.methods authPQ ∧ x.choice.extra.length+2 ≤ budget := by
  constructor
  · rintro ⟨rs,a,rfl,limit,ok⟩
    obtain ⟨agreed,_,_,_,perm⟩ := authorize_iff.mp ok
    rw [round_count ok] at limit
    exact ⟨agreed,perm,limit⟩
  · rintro ⟨agreed,perm,limit⟩
    let rounds := exampleRounds x.choice
    refine ⟨rounds,⟨bindTo x rounds rounds.length,true,authPQ⟩,rfl,?_,
      authorize_iff.mpr ⟨agreed,example_headers _,rfl,rfl,perm⟩⟩
    simpa [rounds,exampleRounds] using limit

end NetworkPQC.IKEv2
