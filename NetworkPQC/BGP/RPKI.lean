import NetworkPQC.Core.Authority
import NetworkPQC.BGP.Provenance

/-!
# A restricted projection of RPKI products

A scope lists disjoint or overlapping IP prefixes and individual AS numbers.
ROA entries and router keys are different fact types. Trust-path algorithms
are independent from a router's subject-key algorithm. No DER, CMS or
repository protocol parser is modeled here.
-/

namespace NetworkPQC.BGP.RPKI

open Authority

variable {I PK Sig S : Type}

structure Resources where
  networks : List Prefix
  systems : List ASN
  deriving Repr, DecidableEq

inductive Product (PK : Type) where
  | roa (v : VRP)
  | router (subject : Lane) (key : Binding PK)
  deriving Repr, DecidableEq

def encloses (parent child : Prefix) : Bool :=
  decide (parent.afi = child.afi) && parent.bits.isPrefixOf child.bits

def Resources.includes (a : Resources) (net : Prefix) : Bool :=
  a.networks.any (encloses · net)

def smaller (a b : Resources) : Bool :=
  b.networks.all a.includes && b.systems.all (fun asn => decide (asn ∈ a.systems))

def covers (a : Resources) : Product PK → Bool
  | .roa v => a.includes v.net
  | .router _ b => decide (b.asn ∈ a.systems)

theorem encloses_trans {a b c : Prefix} (hab : encloses a b = true)
    (hbc : encloses b c = true) : encloses a c = true := by
  simp only [encloses, Bool.and_eq_true, decide_eq_true_eq, List.isPrefixOf_iff_prefix]
    at hab hbc ⊢
  exact ⟨hab.1.trans hbc.1, hab.2.trans hbc.2⟩

theorem covers_mono (a b : Resources) (f : Product PK) (sub : smaller a b = true)
    (h : covers b f = true) : covers a f = true := by
  simp only [smaller, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at sub
  cases f with
  | router l k =>
    exact decide_eq_true (sub.2 _ (of_decide_eq_true h))
  | roa v =>
    obtain ⟨n, hn, hcover⟩ := List.any_eq_true.mp h
    obtain ⟨x, hx, hxn⟩ := List.any_eq_true.mp (sub.1 n hn)
    exact List.any_eq_true.mpr ⟨x, hx, encloses_trans hxn hcover⟩

abbrev Publication (I PK Sig : Type) := Bundle I Resources (Product PK) Sig

structure Repository (I PK Sig : Type) where
  time : Nat
  anchored : Lane → I → Resources → Bool
  revoked : I → Nat → Bool
  verify : I → Metadata → Claim I Resources (Product PK) → Sig → Bool
  publications : List (Publication I PK Sig)
  ready : Lane → Bool

namespace Repository

variable (r : Repository I PK Sig)

def validator : Validator I Resources (Product PK) Sig :=
  ⟨r.time, r.anchored, r.revoked, r.verify, smaller, covers⟩

def facts (l : Lane) : List (Product PK) :=
  (r.publications.filter (r.validator.accepts l)).map (·.chain.fact)

def view (l : Lane) : View PK where
  ready := r.ready l
  vrps := (r.facts l).filterMap fun
    | .roa v => some v
    | .router _ _ => none
  keys := (r.facts l).filterMap fun
    | .roa _ => none
    | .router subject b => if subject = l then some b else none

theorem mem_facts {f : Product PK} {l : Lane} :
    f ∈ r.facts l ↔ ∃ b ∈ r.publications, r.validator.accepts l b = true ∧ b.chain.fact = f := by
  simp only [facts, List.mem_map, List.mem_filter, and_assoc]

theorem mem_vrps {v : VRP} {l : Lane} :
    v ∈ (r.view l).vrps ↔ Product.roa v ∈ r.facts l := by
  constructor
  · intro h
    obtain ⟨p, hp, he⟩ := List.mem_filterMap.mp h
    cases p with
    | roa x => cases he; exact hp
    | router => contradiction
  · intro h
    exact List.mem_filterMap.mpr ⟨_, h, rfl⟩

theorem mem_keys {b : Binding PK} {l : Lane} :
    b ∈ (r.view l).keys ↔ Product.router l b ∈ r.facts l := by
  constructor
  · intro h
    obtain ⟨p, hp, he⟩ := List.mem_filterMap.mp h
    cases p with
    | roa => contradiction
    | router subject x =>
      change (if subject = l then some x else none) = some b at he
      split at he
      · rename_i heq
        cases he
        cases heq
        exact hp
      · contradiction
  · intro h
    exact List.mem_filterMap.mpr ⟨_, h, by simp⟩

/-- Both the router key *type* and each issuer's evidence lane matter.
An untrusted or missing intermediate cannot be hidden by a PQ subject key. -/
theorem key_path {l : Lane} {b : Binding PK} (h : b ∈ (r.view l).keys) :
    ∃ p ∈ r.publications, p.chain.fact = .router l b ∧ b.asn ∈ p.scope.systems ∧
      ∀ m ∈ p.chain.metadata, m.lane = l ∧ m.first ≤ r.time ∧ r.time < m.expiry := by
  obtain ⟨p, hp, ha, he⟩ := (r.mem_facts.mp (r.mem_keys.mp h))
  simp only [Validator.accepts, Bool.and_eq_true] at ha
  have hc := r.validator.within_root covers_mono ha.2
  rw [he] at hc
  exact ⟨p, hp, he, of_decide_eq_true hc, r.validator.homogeneous ha.2⟩

theorem origin_path {l : Lane} {v : VRP} (h : v ∈ (r.view l).vrps) :
    ∃ p ∈ r.publications, p.chain.fact = .roa v ∧ p.scope.includes v.net = true ∧
      ∀ m ∈ p.chain.metadata, m.lane = l ∧ m.first ≤ r.time ∧ r.time < m.expiry := by
  obtain ⟨p, hp, ha, he⟩ := r.mem_facts.mp (r.mem_vrps.mp h)
  simp only [Validator.accepts, Bool.and_eq_true] at ha
  have hc := r.validator.within_root covers_mono ha.2
  rw [he] at hc
  exact ⟨p, hp, he, hc, r.validator.homogeneous ha.2⟩

def authorized (w : World PK S) : Product PK → Prop
  | .roa v => ∀ n a, v.Matches n a → w.licensed n a
  | .router subject b => w.owns subject b.asn b.ski b.key

/-- Explicitly limited to issued statements on *accepted* paths of this lane. -/
def Accounted (l : Lane) (log : Journal I Resources (Product PK)) : Prop :=
  ∀ b ∈ r.publications, r.validator.accepts l b = true → Recorded log b.root b.chain

theorem faithful {w : World PK S} {l : Lane} {log : Journal I Resources (Product PK)}
    {trusted : I → Resources → Prop}
    (gov : Governance r.validator l log trusted (authorized w))
    (recorded : r.Accounted l log) : Faithful w l (r.view l) := by
  have all : ∀ f ∈ r.facts l, authorized w f := by
    intro f hf
    obtain ⟨b, hb, hv, rfl⟩ := r.mem_facts.mp hf
    exact sound gov hv (recorded b hb hv)
  exact ⟨fun _ hv => all _ (r.mem_vrps.mp hv), fun _ hk => all _ (r.mem_keys.mp hk)⟩

/-- Instantiation of the PQ path theorem with no global 'Faithful' premise. -/
theorem pq_safe_from_roots {w : World PK S} {c : Crypto PK S} {p : Phase}
    {s : Session} {u : Update S} {log : Journal I Resources (Product PK)}
    {trusted : I → Resources → Prop}
    (ha : admit c p r.view s u = true) (hp : p ≠ .legacy)
    (gov : Governance r.validator .pq log trusted (authorized w))
    (recorded : r.Accounted .pq log) (discipline : Disciplined w .pq)
    (auth : ¬FreshAt w c r.view s u .pq) : Safe w s u :=
  pq_safe ha hp (r.faithful gov recorded) discipline auth

end Repository

end NetworkPQC.BGP.RPKI
