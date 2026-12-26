module

public import NetworkPQC.IKEv2.Negotiation

@[expose] public section

/-!
# IKE_INTERMEDIATE rounds (RFC 9242 §§3.2–3.3, RFC 9370 §2.2.2)

Generation 0 is the key state immediately after IKE_SA_INIT. An event
summarizes a request and its response, with the two Message IDs, method
identifiers and the generation that protected each message. Completion
is supplied by the local implementation after checks and key update.
Other types of intermediate exchanges are outside this profile.
-/

namespace NetworkPQC.IKEv2

structure Event where
  requestID : Nat
  responseID : Nat
  requestKey : Nat
  responseKey : Nat
  request : Method
  response : Method
  completed : Bool
  deriving Repr, DecidableEq

structure State where
  generation : Nat
  pending : List Method
  deriving Repr, DecidableEq

def start (c : Choice) : State := ⟨0,c.extra⟩

def expected (g : Nat) (m : Method) : Event :=
  ⟨g+1,g+1,g,g,m,m,true⟩

def advance (s : State) (e : Event) : Option State :=
  match s.pending with
  | [] => none
  | m :: rest =>
    if e = expected s.generation m then some ⟨s.generation+1,rest⟩ else none

def run (s : State) : List Event → Option State
  | [] => some s
  | e :: events => (advance s e).bind fun t => run t events

def schedule (g : Nat) : List Method → List Event
  | [] => []
  | m :: ms => expected g m :: schedule (g+1) ms

@[simp] theorem schedule_length (g : Nat) (ms : List Method) :
    (schedule g ms).length = ms.length := by
  induction ms generalizing g <;> simp_all [schedule]

@[simp] theorem schedule_requests (g : Nat) (ms : List Method) :
    (schedule g ms).map Event.request = ms := by
  induction ms generalizing g <;> simp_all [schedule,expected]

@[simp] theorem schedule_responses (g : Nat) (ms : List Method) :
    (schedule g ms).map Event.response = ms := by
  induction ms generalizing g <;> simp_all [schedule,expected]

theorem run_scheduled (done pending : List Method) (g : Nat) :
    run ⟨g,done ++ pending⟩ (schedule g done) = some ⟨g+done.length,pending⟩ := by
  induction done generalizing g with
  | nil => simp [run,schedule]
  | cons m rest ih =>
    simp only [List.cons_append,schedule,run,advance,ite_true,Option.bind_some,List.length_cons]
    rw [ih,show g+1+rest.length = g+(rest.length+1) by omega]

variable {s t : State} {es : List Event} {c : Choice}

/-- A successful prefix fixes exactly the completed methods, the
outstanding list and the generation used by the next exchange. -/
theorem run_iff : run s es = some t ↔
    ∃ done, s.pending = done ++ t.pending ∧ es = schedule s.generation done ∧
      t.generation = s.generation + done.length := by
  constructor
  · induction es generalizing s with
    | nil =>
      intro ok
      have eq : s = t := Option.some.inj ok
      subst t
      exact ⟨[],rfl,rfl,rfl⟩
    | cons e es ih =>
      rcases s with ⟨g,_ | ⟨m,rest⟩⟩
      · simp [run,advance]
      intro ok
      simp only [run,advance] at ok
      split at ok
      · rename_i h
        subst e
        obtain ⟨done,a,b,d⟩ := ih ok
        exact ⟨m :: done,congrArg (m :: ·) a,congrArg (_ :: ·) b,
          by simp only [List.length_cons]; change t.generation = g+1+done.length at d; omega⟩
      · simp at ok
  · rintro ⟨done,h,trace,gen⟩
    rcases s with ⟨g,todo⟩
    rcases t with ⟨n,rest⟩
    change todo = done ++ rest at h
    change n = g + done.length at gen
    subst todo n es
    exact run_scheduled done rest g

theorem completed_iff :
    (∃ s, run (start c) es = some s ∧ s.pending = []) ↔ es = schedule 0 c.extra := by
  constructor
  · rintro ⟨s,h,done⟩
    obtain ⟨ms,split,events,_⟩ := run_iff.mp h
    rw [done, List.append_nil] at split
    change c.extra = ms at split; rw [split]; exact events
  · rintro rfl
    exact ⟨⟨c.extra.length,[]⟩, run_iff.mpr ⟨c.extra, (List.append_nil _).symm,rfl,
      (Nat.zero_add _).symm⟩,rfl⟩

/-- Both sides' reported methods agree with the same prefix; the two
Message IDs and key generations are fixed by the schedule. -/
theorem run_prefix (ok : run (start c) es = some t) :
    es.map Event.request ++ t.pending = c.extra ∧
    es.map Event.response ++ t.pending = c.extra ∧ t.generation = es.length := by
  obtain ⟨ms,hp,he,hg⟩ := run_iff.mp ok
  simp only [start, Nat.zero_add] at hp he hg
  simp [he,hg,hp]

end NetworkPQC.IKEv2
