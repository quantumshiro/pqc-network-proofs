module

public import NetworkPQC.Core.Policy

@[expose] public section

/-!
# TLS 1.3 full handshakes with server certificates

Each constructor represents one concrete, mutually understood algorithm
or group in a two-choice deployment. A profile describes a single possible
outcome with successful baseline validation, including Finished, name,
certificate path, transcript and key checks. See docs/tls.md for scope.
-/

namespace NetworkPQC.TLS

inductive Group where
  | classical
  | hybrid
  deriving DecidableEq, Repr

structure Profile where
  group : Group
  /-- Issuer signatures in validation order, starting at an independently
  trusted anchor. Exclude the anchor's own self-signature. -/
  path : List Lane
  /-- Server CertificateVerify. -/
  proof : Lane
  deriving DecidableEq, Repr

/-- Each transition is allowed to infer a claim about the next key
(or the authenticated transcript) only from a trusted preceding key and
a reliable signature lane. Intermediate claims are otherwise arbitrary. -/
def PathRules : List Lane → Prop → Prop → Prop
  | [], trusted, goal => trusted → goal
  | lane :: rest, trusted, goal =>
    ∃ next : Prop, (lane = .pq → trusted → next) ∧ PathRules rest next goal

theorem pathRules_iff (ls : List Lane) (trusted goal : Prop) :
    PathRules ls trusted goal ↔ (∀ l ∈ ls, l = .pq) → trusted → goal := by
  induction ls generalizing trusted with
  | nil => simp [PathRules]
  | cons l ls ih =>
    rw [PathRules, List.forall_mem_cons]
    constructor
    · rintro ⟨next, step, rest⟩ ⟨h, hs⟩ anchor
      exact (ih next).mp rest hs (step h anchor)
    · intro good
      refine ⟨l = .pq ∧ trusted, fun h t => ⟨h, t⟩, (ih _).mpr ?_⟩
      exact fun hs h => good ⟨h.1, hs⟩ h.2

namespace Profile

def hybrid (x : Profile) := decide (x.group = .hybrid)

def pqAuth (x : Profile) := (x.path ++ [x.proof]).all fun l => decide (l = .pq)

/-- Conditional passive confidentiality for a completed honest session.
The implication for the hybrid group is an explicit external hypothesis. -/
def Confidential (x : Profile) : Prop :=
  ∀ secret : Prop, (x.group = .hybrid → secret) → secret

/-- Derivability of server authentication with a trusted anchor and no
assurance from classical signatures in the threat model. -/
def Authenticated (x : Profile) : Prop :=
  ∀ peer : Prop, PathRules (x.path ++ [x.proof]) True peer → peer

def Protected (x : Profile) : Prop := x.Confidential ∧ x.Authenticated

theorem confidential_iff (x : Profile) : x.Confidential ↔ x.hybrid = true :=
  ⟨fun h => decide_eq_true (h _ id), fun h _ key => key (of_decide_eq_true h)⟩

theorem authenticated_iff (x : Profile) : x.Authenticated ↔ x.pqAuth = true := by
  simp only [Authenticated, pathRules_iff, pqAuth, List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun h => h _ (fun p _ => p), fun h _ chain => chain h trivial⟩

theorem protected_iff (x : Profile) :
    x.Protected ↔ x.hybrid = true ∧ x.pqAuth = true :=
  and_congr x.confidential_iff x.authenticated_iff

theorem authenticated_path_iff (x : Profile) :
    x.Authenticated ↔ (∀ l ∈ x.path, l = .pq) ∧ x.proof = .pq := by
  simp [authenticated_iff, pqAuth]

end Profile

/-- ClientHello projection. Lists come from a well-formed offer.
`retryBudget` permits one additional round trip for a missing share. -/
structure Client where
  groups : List Group
  shares : List Group
  signatures : List Lane
  certSignatures : Option (List Lane)
  retryBudget : Bool

/-- Locally required properties, independent of the advertisement. -/
structure Policy where
  requireHybrid : Bool
  requireAuth : Bool

def optional : Policy := ⟨false, false⟩
def strict : Policy := ⟨true, true⟩

def Policy.accepts (p : Policy) (x : Profile) : Bool :=
  (!p.requireHybrid || x.hybrid) && (!p.requireAuth || x.pqAuth)

theorem strict_iff (x : Profile) : strict.accepts x = true ↔ x.Protected := by
  simp [Policy.accepts, strict, Profile.protected_iff]

namespace Client

/-- Effective certificate algorithm set when signature_algorithms_cert
is absent, and a strict compatibility check for the entire chosen path. -/
def compatible (c : Client) (x : Profile) : Bool :=
  decide (x.group ∈ c.groups) && decide (x.proof ∈ c.signatures) &&
    x.path.all fun l => decide (l ∈ c.certSignatures.getD c.signatures)

def timely (c : Client) (x : Profile) : Bool :=
  decide (x.group ∈ c.shares) || c.retryBudget

/-- The server picks its first compatible profile. A later failure of a
local check ends the attempt without trying another candidate. -/
def run (c : Client) (p : Policy) (server : List Profile) : Option Profile :=
  (server.find? c.compatible).filter fun x => c.timely x && p.accepts x

theorem run_iff (c : Client) (p : Policy) (s : List Profile) (x : Profile) :
    c.run p s = some x ↔
      (c.compatible x = true ∧ ∃ before after, s = before ++ x :: after ∧
        ∀ y ∈ before, (!c.compatible y) = true) ∧
      c.timely x = true ∧ p.accepts x = true := by
  rw [run, Option.filter_eq_some_iff, List.find?_eq_some_iff_append, Bool.and_eq_true]

theorem strict_run_iff (c : Client) (s : List Profile) (x : Profile) :
    c.run strict s = some x ↔ c.run optional s = some x ∧ x.Protected := by
  simp only [run_iff, strict_iff]
  have ok : optional.accepts x = true := by simp [Policy.accepts, optional]
  simp [ok, and_assoc]

/-- Alternative deployment with a jointly configured server that knows
the local constraints before making its choice. -/
def coordinated (c : Client) (p : Policy) (s : List Profile) : Option Profile :=
  s.find? fun x => c.compatible x && c.timely x && p.accepts x

theorem coordinated_strict_iff (c : Client) (s : List Profile) :
    (c.coordinated strict s).isSome = true ↔
      ∃ x ∈ s, c.compatible x = true ∧ c.timely x = true ∧ x.Protected := by
  simp [coordinated, strict_iff, and_assoc]

theorem coordinated_preserves (c : Client) (p : Policy) (s : List Profile) (x : Profile)
    (h : c.run p s = some x) : c.coordinated p s = some x := by
  obtain ⟨⟨ok, a, b, eq, skip⟩, budget, allowed⟩ := (c.run_iff p s x).mp h
  apply List.find?_eq_some_iff_append.mpr
  refine ⟨by simp [ok, budget, allowed], a, b, eq, ?_⟩
  intro y hy
  have failed : c.compatible y = false := by simpa using skip y hy
  simp [failed]

/-- Exact condition for both availability and joint protection when the
server preference order is unknown. Every compatible profile can be
chosen first in some permutation, including one that fails local checks. -/
theorem all_orders_iff (c : Client) (p : Policy) (s : List Profile) :
    (∀ order, s.Perm order → ∃ x, c.run p order = some x ∧ x.Protected) ↔
      (∃ x ∈ s, c.compatible x = true) ∧
      ∀ x ∈ s, c.compatible x = true →
        c.timely x = true ∧ p.accepts x = true ∧ x.Protected := by
  constructor
  · intro all
    obtain ⟨x, h, _⟩ := all s (.refl s)
    have found := (Option.filter_eq_some_iff.mp h).1
    refine ⟨⟨x, List.mem_of_find?_eq_some found, List.find?_some found⟩, ?_⟩
    intro y hy ok
    obtain ⟨z, hz, good⟩ := all _ (List.perm_cons_erase hy)
    obtain ⟨first, passes⟩ := Option.filter_eq_some_iff.mp hz
    rw [List.find?_cons_of_pos ok] at first
    obtain rfl := Option.some.inj first
    exact ⟨(Bool.and_eq_true _ _).mp passes |>.1,
      (Bool.and_eq_true _ _).mp passes |>.2, good⟩
  · rintro ⟨⟨y, hy, ok⟩, all⟩ order perm
    have success : (order.find? c.compatible).isSome = true :=
      List.find?_isSome.mpr ⟨y, perm.mem_iff.mp hy, ok⟩
    obtain ⟨x, found⟩ := Option.isSome_iff_exists.mp success
    obtain ⟨budget, allowed, good⟩ :=
      all x (perm.mem_iff.mpr (List.mem_of_find?_eq_some found)) (List.find?_some found)
    exact ⟨x, Option.filter_eq_some_iff.mpr ⟨found, by simp [budget, allowed]⟩, good⟩

end Client

end NetworkPQC.TLS
