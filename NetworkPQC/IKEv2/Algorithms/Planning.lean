module

public import NetworkPQC.IKEv2.Algorithms.Profiles

@[expose] public section

/-!
# Transport-constrained authorization and planning for an initial SA

One UDP IKE_SA_INIT pair, the KE-only IKE_INTERMEDIATE pairs named by
the selected ADDKEs and a single IKE_AUTH pair. Admission checks whether
complete partitions exist. Successful delivery, reassembly, binding and
the validity of the supplied size inputs remain external obligations.
-/

namespace NetworkPQC.IKEv2.Algorithms

namespace Leg

/-- IKE fragmentation is unavailable to the cleartext INIT message.
The protected AUTH body gets the same fragmentation policy as ADDKE. -/
def endpoints (l : Leg) (d : Direction) (both : Bool) (first : Method) : Bool :=
  (initialKE d first).any (fun n =>
    decide (28 + l.initOther + n ≤ min l.initBudget (65535 - 8))) &&
    decide (l.path.Fits both l.authBody)

def Endpoints (l : Leg) (d : Direction) (both : Bool) (first : Method) : Prop :=
  (∃ n, initialKE d first = some n ∧ 28 + l.initOther + n ≤ min l.initBudget (65535 - 8)) ∧
  ∃ xs, l.path.Layout both l.authBody xs

theorem endpoints_iff {l : Leg} {d : Direction} {both : Bool} {first : Method} :
    l.endpoints d both first = true ↔ l.Endpoints d both first := by
  simp only [endpoints, Endpoints, Bool.and_eq_true, Option.any_eq_true,
    decide_eq_true_eq, Path.fits_iff]

/-- A layout for every completed intermediate message in this direction. -/
def Intermediate (l : Leg) (d : Direction) (both : Bool) (ms : List Method) : Prop :=
  ∀ m ∈ ms, ∃ k, KEM.lookup m = some k ∧ ∃ xs, l.path.Layout both (k.ke d) xs

end Leg

namespace Transport

def admits (t : Transport) (c : Choice) : Bool :=
  (t.request.endpoints .request t.both c.first &&
   t.response.endpoints .response t.both c.first) &&
  c.extra.all (fun m => (KEM.lookup m).any fun k => decide (t.Carries k))

def Trace (t : Transport) (x : Init) (rs : List Round) : Prop :=
  (t.request.Endpoints .request t.both x.choice.first ∧
   t.response.Endpoints .response t.both x.choice.first) ∧
  t.request.Intermediate .request t.both ((headers rs).map Event.request) ∧
  t.response.Intermediate .response t.both ((headers rs).map Event.response)

variable {t : Transport} {c : Choice} {p : Policy} {pq : Method → Bool}
  {x : Init} {rs : List Round} {a : Auth}

theorem admits_iff : t.admits c = true ↔
    (t.request.Endpoints .request t.both c.first ∧
     t.response.Endpoints .response t.both c.first) ∧
    ∀ m ∈ c.extra, ∃ k, KEM.lookup m = some k ∧ t.Carries k := by
  simp only [admits, Bool.and_eq_true, Leg.endpoints_iff, List.all_eq_true,
    Option.any_eq_true, decide_eq_true_eq]

/-- Agreement with the actual request and response sequence follows from
the parent state machine. The fragmentation partition is not an AUTH tag. -/
theorem trace_iff (ok : authorize p pq x rs a = true) :
    t.admits x.choice = true ↔ t.Trace x rs := by
  obtain ⟨req,res,_⟩ := completed_methods ok
  rw [admits_iff,Trace,req,res]
  constructor
  · rintro ⟨base, all⟩
    refine ⟨base, ?_, ?_⟩
    · intro m mem
      obtain ⟨k, known, fits, _⟩ := all m mem
      exact ⟨k, known, Path.fits_iff.mp fits⟩
    · intro m mem
      obtain ⟨k, known, _, fits⟩ := all m mem
      exact ⟨k, known, Path.fits_iff.mp fits⟩
  · rintro ⟨base, out, back⟩
    refine ⟨base, ?_⟩
    intro m mem
    obtain ⟨k, known, reqFits⟩ := out m mem
    obtain ⟨l, other, resFits⟩ := back m mem
    rw [known] at other
    cases other
    exact ⟨k, known, Path.fits_iff.mpr reqFits, Path.fits_iff.mpr resFits⟩

end Transport

/-- The parent authorization gate is mandatory even when every size fits. -/
def authorizeUDP (t : Transport) (p : Policy) (trusted : KEM → Bool) (x : Init)
    (rs : List Round) (a : Auth) : Bool :=
  authorize p (classify trusted) x rs a && t.admits x.choice

/-- The same size context is used for all choices here. If the INIT or
AUTH context varies by choice, supply that context for each comparison. -/
def plansUDP (t : Transport) (i r : Peer) (o : Proposal) (p : Policy)
    (trusted : KEM → Bool) (authPQ : Bool) (rounds : Nat) : List Choice :=
  (plans i r o p (classify trusted) authPQ rounds).filter t.admits

variable {t : Transport} {p : Policy} {trusted : KEM → Bool}
  {x : Init} {rs : List Round} {a : Auth} {c : Choice}
  {i r : Peer} {o : Proposal} {authPQ : Bool} {rounds : Nat}

theorem authorizeUDP_iff : authorizeUDP t p trusted x rs a = true ↔
    authorize p (classify trusted) x rs a = true ∧ t.Trace x rs := by
  rw [authorizeUDP, Bool.and_eq_true]
  exact ⟨fun h => ⟨h.1, (Transport.trace_iff h.1).mp h.2⟩,
    fun h => ⟨h.1, (Transport.trace_iff h.1).mpr h.2⟩⟩

/-- Completeness is for synthetic executions within the supplied budget,
including actual per-direction layouts for all protected messages. -/
theorem mem_plansUDP_iff (tag : Nat) : c ∈ plansUDP t i r o p trusted authPQ rounds ↔
    ∃ (rs : List Round) (a : Auth), a.pq = authPQ ∧ rs.length + 2 ≤ rounds ∧
      authorize p (classify trusted) ⟨tag,i,r,o,c⟩ rs a = true ∧
      t.Trace ⟨tag,i,r,o,c⟩ rs := by
  rw [plansUDP, List.mem_filter, mem_plans_iff tag]
  constructor
  · rintro ⟨⟨rs,a,label,bound,ok⟩, fits⟩
    exact ⟨rs,a,label,bound,ok,(Transport.trace_iff ok).mp fits⟩
  · rintro ⟨rs,a,label,bound,ok,trace⟩
    exact ⟨⟨rs,a,label,bound,ok⟩,(Transport.trace_iff ok).mpr trace⟩

/-- With a classical first KE, a *selected*, shared and trusted ADDKE must fit
in both directions. Having PQ implementations in the inventories is weaker. -/
theorem strict_needs_addKE (first : x.choice.first = 31)
    (ok : authorizeUDP t strict trusted x rs a = true) :
    ∃ k, trusted k = true ∧ k.method ∈ x.choice.extra ∧
      k.method ∈ x.initiator.methods ∧ k.method ∈ x.responder.methods ∧ t.Carries k := by
  obtain ⟨approved, sized⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨agree,_,_,_,perm⟩ := authorize_iff.mp approved
  obtain ⟨m, mem, post⟩ := perm.1 rfl
  have common := agree.2.2.2.2.2 m mem
  rcases List.mem_cons.mp mem with h | extra
  · rw [h, first] at post
    contradiction
  obtain ⟨k, known, label⟩ := (Option.any_eq_true _ _).mp post
  obtain ⟨l, known', fits⟩ := (Transport.admits_iff.mp sized).2 m extra
  rw [known] at known'
  cases known'
  rw [KEM.lookup_iff.mp known] at extra common
  exact ⟨k, label, extra, common.1, common.2, fits⟩

/-- No strict fallback to NONE, even with arbitrary extra round budget. -/
theorem no_strict_plan (first : o.first = [31])
    (blocked : ∀ k : KEM, trusted k = true → k.method ∈ i.methods →
      k.method ∈ r.methods → ¬ t.Carries k) :
    plansUDP t i r o strict trusted authPQ rounds = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro c mem
  obtain ⟨rs,a,_,_,ok,trace⟩ := (mem_plansUDP_iff 0).mp mem
  have chosen : c.first = 31 := by
    have agreed : c.first ∈ o.first := (authorize_iff.mp ok).1.1
    simpa [first] using agreed
  obtain ⟨k,label,_,hi,hr,fits⟩ :=
    strict_needs_addKE chosen (authorizeUDP_iff.mpr ⟨ok,trace⟩)
  exact blocked k label hi hr fits

/-- Conditional key and identity assurance from the state machine, plus a
transport witness. No cryptographic property follows from the byte counts. -/
theorem strictUDP_safe {K : Type} {keys : KeyModel K} {authenticated : Binding → Prop}
    (sound : keys.Sound (classify trusted))
    (trust : a.verified = true → a.pq = true → authenticated a.bound)
    (ok : authorizeUDP t strict trusted x rs a = true) :
    keys.protectedKey (keys.final x rs) ∧ authenticated (bindTo x rs rs.length) ∧
      t.Trace x rs := by
  obtain ⟨approved,trace⟩ := authorizeUDP_iff.mp ok
  obtain ⟨key,auth⟩ := strict_safe sound trust approved
  exact ⟨key,auth,trace⟩

end NetworkPQC.IKEv2.Algorithms
