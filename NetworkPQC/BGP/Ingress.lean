import NetworkPQC.BGP.Reader
import NetworkPQC.BGP.Routing

/-!
# From a sequence of raw UPDATEs to selection

The delivery label (prefix, peer) is explicit. A failed packet check, even
a disagreement with the label, clears only that slot. This is a policy for
the protected table. The generic BGP error-handling state machine is outside
the model. An admission is computed against the view at delivery, never
against the future view. The translation is a specification, so the semantic
gate may repeat the same pure check.
-/

namespace NetworkPQC.BGP.Ingress

open Control Octets Routing Packet

variable {PK : Type}

abbrev Local (PK : Type) := Event Slot (Config PK) (Slot × Bytes)
abbrev Inputs (PK : Type) := List (ASN × Local PK)

def link (node : ASN) (cfg : Config PK) (k : Slot) : Session :=
  let cap := cfg.link k.2 k.1.afi
  ⟨node, k.2, cap.bgpsec, cap.extended⟩

def parse (c : Crypto PK Bytes) (node : ASN) (s : RIB PK Bytes)
    (k : Slot) (bs : Bytes) : Option Frame :=
  (receive c s.phase s.data.db (link node s.data k) bs).filter
    (fun f => decide (f.update.nlri = k.1))

def interpret (c : Crypto PK Bytes) (node : ASN) (s : RIB PK Bytes) :
    Local PK → Action PK Bytes
  | .announce (k, bs) =>
    match parse c node s k bs with
    | some f => .announce ⟨k.2, f.update⟩
    | none => .withdraw k
  | .withdraw k => .withdraw k
  | .advance p => .advance p
  | .refresh v d => .refresh v d

theorem rejected_clears {c : Crypto PK Bytes} {node : ASN} {s : RIB PK Bytes}
    {k : Slot} {bs : Bytes} (fail : parse c node s k bs = none) :
    (step (gate c node) s (interpret c node s (.announce (k, bs)))).table k = none := by
  rw [interpret, fail]
  exact withdrawn ..

theorem parse_iff {c : Crypto PK Bytes} {node : ASN} {s : RIB PK Bytes}
    {k : Slot} {bs : Bytes} {u : Update Bytes} {nh : Bytes}
    (raw : ∀ l, c.size l = List.length) :
    parse c node s k bs = some ⟨u, nh⟩ ↔
      (bs = serialize u nh [] ∧ nh.length = nextHopLength u.nlri.afi ∧
      u.extraBytes = 0 ∧ admit c s.phase s.data.db (link node s.data k) u = true) ∧
      u.nlri = k.1 := by
  simp only [parse, Option.filter_eq_some_iff, receive_iff raw, decide_eq_true_eq]

theorem accepted_installs {c : Crypto PK Bytes} {node : ASN} {s : RIB PK Bytes}
    {k : Slot} {bs : Bytes} {u : Update Bytes} {nh : Bytes}
    (raw : ∀ l, c.size l = List.length)
    (ok : parse c node s k bs = some ⟨u, nh⟩) :
    (step (gate c node) s (interpret c node s (.announce (k, bs)))).table k =
      some ⟨k.2, u⟩ := by
  obtain ⟨⟨_, _, _, valid⟩, label⟩ := (parse_iff raw).mp ok
  obtain ⟨n, peer⟩ := k
  change u.nlri = n at label
  subst n
  rw [interpret, ok]
  simp only [step, gate, Route.slot, ite_true]
  exact keep_iff.mpr ⟨rfl, valid⟩

def compile (c : Crypto PK Bytes) (f : Network PK Bytes) : Inputs PK → Traffic PK Bytes
  | [] => []
  | (node, e) :: es =>
    let d := (node, interpret c node (f node) e)
    d :: compile c (dispatch (gate c) f d) es

def replay (c : Crypto PK Bytes) (f : Network PK Bytes) (es : Inputs PK) : Network PK Bytes :=
  execute (gate c) f (compile c f es)

theorem compile_append (c : Crypto PK Bytes) (f : Network PK Bytes) (xs ys : Inputs PK) :
    compile c f (xs ++ ys) = compile c f xs ++ compile c (replay c f xs) ys := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨node, e⟩ := x
    simp only [List.cons_append, compile]
    rw [ih]
    rfl

theorem replay_append (c : Crypto PK Bytes) (f : Network PK Bytes) (xs ys : Inputs PK) :
    replay c f (xs ++ ys) = replay c (replay c f xs) ys := by
  unfold replay
  rw [compile_append, execute_append]
  rfl

/-- Every semantic announcement has a concrete input at the same node.
The witness includes the exact state in which the original bytes passed. -/
theorem source {c : Crypto PK Bytes} {f : Network PK Bytes} {es : Inputs PK}
    {node : ASN} {r : Route Bytes}
    (mem : Event.announce r ∈ project node (compile c f es)) :
    ∃ before after bs nh,
      es = before ++ (node, Event.announce (r.slot, bs)) :: after ∧
      parse c node (replay c f before node) r.slot bs = some ⟨r.update, nh⟩ := by
  induction es generalizing f with
  | nil => simp [project, compile] at mem
  | cons e es ih =>
    obtain ⟨a, ev⟩ := e
    let d := (a, interpret c a (f a) ev)
    let nextState := dispatch (gate c) f d
    change Event.announce r ∈ project node (d :: compile c nextState es) at mem
    rw [project, List.filterMap_cons] at mem
    have tail (hm : Event.announce r ∈ project node (compile c nextState es)) :
        ∃ before after bs nh,
          (a, ev) :: es = before ++ (node, Event.announce (r.slot, bs)) :: after ∧
          parse c node (replay c f before node) r.slot bs = some ⟨r.update, nh⟩ := by
      obtain ⟨before, after, bs, nh, eq, accepted⟩ := ih hm
      exact ⟨(a, ev) :: before, after, bs, nh, congrArg ((a, ev) :: ·) eq, accepted⟩
    by_cases same : node = a
    · subst node
      simp only [d, ite_true, List.mem_cons] at mem
      rcases mem with head | rest
      · cases ev with
        | announce arg =>
          obtain ⟨⟨net, peer⟩, bs⟩ := arg
          rw [interpret] at head
          cases h : parse c a (f a) (net, peer) bs with
          | none => rw [h] at head; contradiction
          | some frame =>
            obtain ⟨u, nh⟩ := frame
            rw [h] at head
            have eh : r = ⟨peer, u⟩ := Event.announce.inj head
            have label : u.nlri = net :=
              of_decide_eq_true (Option.filter_eq_some_iff.mp h).2
            subst r net
            exact ⟨[], es, bs, nh, rfl, h⟩
        | withdraw _ | advance _ | refresh _ _ => simp [interpret] at head
      · exact tail rest
    · simp only [d, same, ite_false] at mem
      exact tail mem

/-- Selection preserves a witness for the same bytes at reception and in
the current configuration, even across changes in phase or capabilities. -/
def Witness (c : Crypto PK Bytes) (f : Network PK Bytes) (es : Inputs PK)
    (node : ASN) (r : Route Bytes) : Prop :=
  ∃ before after bs nh,
    es = before ++ (node, Event.announce (r.slot, bs)) :: after ∧
    bs = serialize r.update nh [] ∧
    parse c node (replay c f before node) r.slot bs = some ⟨r.update, nh⟩ ∧
    parse c node (replay c f es node) r.slot bs = some ⟨r.update, nh⟩

theorem selected_bytes {c : Crypto PK Bytes} {phases : ASN → Phase} {cfg : ASN → Config PK}
    {es : Inputs PK} {node : ASN} {net : Prefix} {peers : List ASN}
    {score : Route Bytes → Nat} {r : Route Bytes}
    (raw : ∀ l, c.size l = List.length)
    (sel : select (replay c (boot phases cfg) es node) net peers score = some r) :
    Witness c (boot phases cfg) es node r := by
  obtain ⟨_, _, mem, now⟩ := trace_selection c phases cfg
    (compile c (boot phases cfg) es) node sel
  obtain ⟨before, after, bs, nh, split, ok⟩ := source mem
  obtain ⟨⟨eq, len, extras, _⟩, label⟩ := (parse_iff raw).mp ok
  exact ⟨before, after, bs, nh, split, eq, ok, (parse_iff raw).mpr ⟨⟨eq, len, extras, now⟩, label⟩⟩

end NetworkPQC.BGP.Ingress
