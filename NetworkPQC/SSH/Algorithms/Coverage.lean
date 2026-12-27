module

public import NetworkPQC.SSH.Algorithms.Profiles
public import NetworkPQC.PQC.Diversity

@[expose] public section

/-!
# Exact name matching, directional budgets and grouped withdrawals

Both a hybrid exchange and the composite host signature are required.
Budget is a local planning target for the two KEX payloads. Group removal
is a policy change or outage of a KEM family, not of the host signature.
-/

namespace NetworkPQC.SSH.Algorithms

structure Plan where
  budget : Lengths
  withdrawn : Finset Group := ∅
  deriving DecidableEq

def Plan.usable (g : Plan) (m : Method) : Bool :=
  let cost := m.payload .mldsa44Ed25519
  m.hybrid && decide (m.group ∉ g.withdrawn) &&
    decide (cost.init ≤ g.budget.init ∧ cost.reply ≤ g.budget.reply)

def Plan.remove (g : Plan) (X : Finset Group) := {g with withdrawn := g.withdrawn ∪ X}

structure Menu where
  methods : List Method
  hosts : List Host
  deriving DecidableEq, Repr

namespace Menu

def choose (c s : Menu) : Option (Method × Host) := do
  let m ← first c.methods s.methods
  let h ← first c.hosts s.hosts
  return (m,h)

/-- Filter before sending KEXINIT. An empty list cannot yield a choice. -/
def restrict (c : Menu) (g : Plan) : Menu :=
  ⟨c.methods.filter g.usable,c.hosts.filter Host.composite⟩

def compatibleHost (c s : Menu) :=
  Host.mldsa44Ed25519 ∈ c.hosts ∧ Host.mldsa44Ed25519 ∈ s.hosts

def common (c s : Menu) (g : Plan) : Finset Method :=
  c.methods.toFinset.filter fun m => m ∈ s.methods ∧ g.usable m = true

variable {g : Plan} {c s : Menu} {m : Method} {h : Host}

theorem chosen_iff : c.choose s = some (m,h) ↔
    first c.methods s.methods = some m ∧ first c.hosts s.hosts = some h := by
  simp [choose,Option.bind_eq_some_iff]

theorem selected (pick : (c.restrict g).choose s = some (m,h)) :
    g.usable m = true ∧ h.composite = true := by
  obtain ⟨a,b⟩ := chosen_iff.mp pick
  exact ⟨(List.mem_filter.mp (first_mem a).1).2,(List.mem_filter.mp (first_mem b).1).2⟩

theorem preserved (pick : c.choose s = some (m,h))
    (allowed : g.usable m = true) (host : h.composite = true) :
    (c.restrict g).choose s = some (m,h) := by
  obtain ⟨key,sig⟩ := chosen_iff.mp pick
  exact chosen_iff.mpr ⟨first_filter key allowed,first_filter sig host⟩

theorem available_iff : ((c.restrict g).choose s).isSome = true ↔
    c.compatibleHost s ∧ (c.common s g).Nonempty := by
  have pair : ∀ a : Menu, (a.choose s).isSome = true ↔
      (first a.methods s.methods).isSome = true ∧ (first a.hosts s.hosts).isSome = true := by
    intro a
    unfold choose
    cases first a.methods s.methods <;> cases first a.hosts s.hosts <;> simp
  rw [pair,first_available,first_available]
  simp only [restrict,List.mem_filter,Host.composite,decide_eq_true_eq,
    compatibleHost,common,Finset.Nonempty,Finset.mem_filter,List.mem_toFinset]
  constructor
  · rintro ⟨⟨k,⟨kc,ok⟩,ks⟩,⟨_,⟨hc,rfl⟩,hs⟩⟩
    exact ⟨⟨hc,hs⟩,k,kc,ks,ok⟩
  · rintro ⟨⟨hc,hs⟩,k,kc,ks,ok⟩
    exact ⟨⟨k,⟨kc,ok⟩,ks⟩,_,⟨hc,rfl⟩,hs⟩

theorem common_remove (c s : Menu) (g : Plan) (X : Finset Group) :
    c.common s (g.remove X) = PQC.Common.without Method.group X (c.common s g) := by
  ext k
  simp [common,Plan.usable,Plan.remove,PQC.Common.without]
  grind

/-- Count distinct KEM families of the exact common usable names. Matching
family numbers alone would incorrectly permit incompatible wire names. -/
theorem survives_iff (c s : Menu) (g : Plan) (f : Nat) :
    (∀ X : Finset Group, X.card ≤ f → ((c.restrict (g.remove X)).choose s).isSome = true) ↔
      c.compatibleHost s ∧ f < ((c.common s g).image Method.group).card := by
  simp only [available_iff,common_remove,← PQC.Common.diverse_iff]
  exact ⟨fun all => ⟨(all ∅ (by simp)).1,fun X hx => (all X hx).2⟩,
    fun both X hx => ⟨both.1,both.2 X hx⟩⟩

end Menu

/-- These observations refer to one specific pair of KEXINIT messages,
host identity, public key and exchange hash. The two component checks
are supplied by the implementation. -/
structure Report where
  method : Method
  host : Host
  measured : Lengths
  completed : Bool
  trusted : Bool
  edVerified : Bool
  mlVerified : Bool
  deriving DecidableEq, Repr

def Report.valid (r : Report) : Bool :=
  decide (r.measured = r.method.fields) && r.completed && r.trusted &&
    r.edVerified && r.mlVerified

/-- A local post-selection check. It never tries the next name. -/
def check (g : Plan) (c s : Menu) (r : Report) : Bool :=
  decide (c.choose s = some (r.method,r.host)) && g.usable r.method &&
    r.host.composite && r.valid

theorem check_iff {g : Plan} {c s : Menu} {r : Report} :
    check g c s r = true ↔ c.choose s = some (r.method,r.host) ∧
      g.usable r.method = true ∧ r.host.composite = true ∧
      r.measured = r.method.fields ∧ r.completed = true ∧ r.trusted = true ∧
      r.edVerified = true ∧ r.mlVerified = true := by
  simp [check,Report.valid,and_assoc]

/-- A log is indexed by the actual proposals. Evidence from the original
proposals cannot be silently reused after filtering. -/
abbrev Log := Menu → Menu → Report → Prop

def Served (log : Log) (g : Plan) (c s : Menu) : Prop :=
  ∃ r, log (c.restrict g) s r ∧ check g (c.restrict g) s r = true

def Prepared (log : Log) (g : Plan) (c s : Menu) : Prop :=
  ∀ k h, (c.restrict g).choose s = some (k,h) →
    ∃ r, log (c.restrict g) s r ∧ r.method = k ∧ r.host = h ∧ r.valid = true

theorem served_iff {log : Log} {g : Plan} {c s : Menu} (ready : Prepared log g c s) :
    Served log g c s ↔ ((c.restrict g).choose s).isSome = true := by
  constructor
  · rintro ⟨r,_,ok⟩
    exact Option.isSome_iff_exists.mpr ⟨_,(check_iff.mp ok).1⟩
  · intro avail
    obtain ⟨⟨k,h⟩,pick⟩ := Option.isSome_iff_exists.mp avail
    obtain ⟨r,mem,rfl,rfl,ok⟩ := ready k h pick
    obtain ⟨allowed,host⟩ := Menu.selected pick
    exact ⟨r,mem,by simp [check,pick,allowed,host,ok]⟩

theorem service_iff {log : Log} {g : Plan} {c s : Menu} {f : Nat}
    (ready : ∀ X : Finset Group, X.card ≤ f → Prepared log (g.remove X) c s) :
    (∀ X : Finset Group, X.card ≤ f → Served log (g.remove X) c s) ↔
      c.compatibleHost s ∧ f < ((c.common s g).image Method.group).card := by
  rw [← Menu.survives_iff]
  exact forall_congr' fun X => forall_congr' fun hx => served_iff (ready X hx)

end NetworkPQC.SSH.Algorithms
