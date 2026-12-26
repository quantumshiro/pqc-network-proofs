import NetworkPQC.Core.Policy

/-!
# Signed delegation paths

This is a semantic model of an already parsed, linear certification path.
It is deliberately independent of X.509 and BGP. Every delegation and the
terminal assertion has its own signed validity and algorithm information.
-/

namespace NetworkPQC.Authority

variable {I A F Sig : Type}

structure Metadata where
  lane : Lane
  serial : Nat
  first : Nat
  expiry : Nat
  deriving Repr, DecidableEq

inductive Claim (I A F : Type) where
  | delegate (child : I) (scope : A)
  | assertFact (f : F)
  deriving Repr, DecidableEq

inductive Chain (I A F Sig : Type) where
  | via (info : Metadata) (child : I) (scope : A) (signature : Sig) (rest : Chain I A F Sig)
  | leaf (info : Metadata) (f : F) (signature : Sig)
  deriving Repr, DecidableEq

def Chain.fact : Chain I A F Sig → F
  | .via _ _ _ _ rest => rest.fact
  | .leaf _ f _ => f

def Chain.metadata : Chain I A F Sig → List Metadata
  | .via m _ _ _ rest => m :: rest.metadata
  | .leaf m _ _ => [m]

structure Bundle (I A F Sig : Type) where
  root : I
  scope : A
  chain : Chain I A F Sig
  deriving Repr, DecidableEq

structure Validator (I A F Sig : Type) where
  now : Nat
  anchored : Lane → I → A → Bool
  revoked : I → Nat → Bool
  verify : I → Metadata → Claim I A F → Sig → Bool
  narrower : A → A → Bool
  covers : A → F → Bool

namespace Validator

variable (v : Validator I A F Sig)

def active (l : Lane) (issuer : I) (m : Metadata) : Bool :=
  decide (m.lane = l) && decide (m.first ≤ v.now) && decide (v.now < m.expiry) &&
    !v.revoked issuer m.serial

def walk (l : Lane) : I → A → Chain I A F Sig → Bool
  | issuer, scope, .leaf m fact signature =>
    v.active l issuer m && v.covers scope fact && v.verify issuer m (.assertFact fact) signature
  | issuer, scope, .via m child sub signature rest =>
    v.active l issuer m && v.narrower scope sub &&
      v.verify issuer m (.delegate child sub) signature && walk l child sub rest

def accepts (l : Lane) (b : Bundle I A F Sig) : Bool :=
  v.anchored l b.root b.scope && v.walk l b.root b.scope b.chain

/-- A valid PQ leaf cannot conceal a classical ancestor. Every metadata
entry, even several delegations above a router key, must pass this test. -/
theorem homogeneous {l : Lane} {i : I} {a : A} {ch : Chain I A F Sig}
    (h : v.walk l i a ch = true) :
    ∀ m ∈ ch.metadata, m.lane = l ∧ m.first ≤ v.now ∧ v.now < m.expiry := by
  induction ch generalizing i a with
  | leaf m f sig =>
    simp only [walk, active, Bool.and_eq_true, decide_eq_true_eq] at h
    simpa [Chain.metadata] using
      And.intro h.1.1.1.1.1 (And.intro h.1.1.1.1.2 h.1.1.1.2)
  | via m child sub sig rest ih =>
    simp only [walk, active, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [Chain.metadata, List.forall_mem_cons]
    exact ⟨⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2⟩, ih h.2⟩

theorem rejects_mixed {l : Lane} {b : Bundle I A F Sig} {m : Metadata}
    (hm : m ∈ b.chain.metadata) (different : m.lane ≠ l) :
    v.accepts l b = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  simp only [accepts, Bool.and_eq_true] at h
  exact different (v.homogeneous h.2 m hm).1

/-- A successful path cannot expand the initial resource grant. -/
theorem within_root
    (sub : ∀ a b f, v.narrower a b = true → v.covers b f = true → v.covers a f = true)
    {l : Lane} {i : I} {a : A} {ch : Chain I A F Sig} (h : v.walk l i a ch = true) :
    v.covers a ch.fact = true := by
  induction ch generalizing i a with
  | leaf m f sig =>
    simp only [walk, Bool.and_eq_true] at h
    exact h.1.2
  | via m child s sig rest ih =>
    simp only [walk, Bool.and_eq_true] at h
    exact sub a s rest.fact h.1.1.2 (ih h.2)

end Validator

/-- Only actual signed claims are in this journal. Verifying bytes are
related to it on the finite set of accepted paths by 'Recorded'. -/
abbrev Journal (I A F : Type) := I → Metadata → Claim I A F → Prop

def Recorded (log : Journal I A F) : I → Chain I A F Sig → Prop
  | i, .leaf m f _ => log i m (.assertFact f)
  | i, .via m child sub _ rest => log i m (.delegate child sub) ∧ Recorded log child rest

/-- The trusted facts at the root, and local rules for honest delegation
and publication. Validity and revocation are checked at observation time. -/
structure Governance (v : Validator I A F Sig) (l : Lane) (log : Journal I A F)
    (trusted : I → A → Prop) (authorized : F → Prop) : Prop where
  root : ∀ i a, v.anchored l i a = true → trusted i a
  child : ∀ i a m j sub, trusted i a → v.active l i m = true → v.narrower a sub = true →
    log i m (.delegate j sub) → trusted j sub
  publish : ∀ i a m f, trusted i a → v.active l i m = true → v.covers a f = true →
    log i m (.assertFact f) → authorized f

theorem sound {v : Validator I A F Sig} {l : Lane} {log : Journal I A F}
    {trusted : I → A → Prop} {authorized : F → Prop}
    (gov : Governance v l log trusted authorized) {b : Bundle I A F Sig}
    (ok : v.accepts l b = true) (known : Recorded log b.root b.chain) : authorized b.chain.fact := by
  suffices inner : ∀ i a (ch : Chain I A F Sig), trusted i a → v.walk l i a ch = true →
      Recorded log i ch → authorized ch.fact by
    simp only [Validator.accepts, Bool.and_eq_true] at ok
    exact inner _ _ _ (gov.root _ _ ok.1) ok.2 known
  intro i a ch
  induction ch generalizing i a with
  | leaf m f sig =>
    intro t h r
    simp only [Validator.walk, Bool.and_eq_true] at h
    exact gov.publish i a m f t h.1.1 h.1.2 r
  | via m child sub sig rest ih =>
    intro t h r
    simp only [Validator.walk, Bool.and_eq_true] at h
    rw [Recorded] at r
    exact ih child sub (gov.child i a m child sub t h.1.1.1 h.1.1.2 r.1) h.2 r.2

end NetworkPQC.Authority
