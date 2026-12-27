module

public import NetworkPQC.TLS.Resumption.Provenance

@[expose] public section

/-!
# Resumption admission, including inherited and current guarantees

Timestamps in this model are integer seconds on a common clock. Each
event names a ticket issued by the connection immediately preceding it.
An independent validator must confirm this binding and the ticket context.
-/

namespace NetworkPQC.TLS.Resumption

/-- RFC 9846 section 4.3.9. The client can offer shares even when
the server ultimately chooses PSK-only. Shares are the actual shares
available for the selected ClientHello after any permitted retry. -/
structure Offer where
  pskOnly : Bool
  withShare : Bool
  shares : List Group
  deriving DecidableEq, Repr

def Offer.permits (o : Offer) : Mode → Bool
  | .psk => o.pskOnly
  | .share g => o.withShare && decide (g ∈ o.shares)

/-- 'bound' is a trusted observation, never a flag supplied by the peer.
It covers the correct parent, identity, ticket validity checks not modeled
by the clock, KDF hash, binder, Finished, and other baseline requirements.
-/
structure Attempt where
  issued : Nat
  lifetime : Nat
  now : Nat
  offer : Offer
  selected : Mode
  bound : Bool
  deriving DecidableEq, Repr

def maxLifetime : Nat := 604800

/-- Conservative endpoint policy. The advertised expiry is excluded,
and out-of-range lifetimes are rejected outright. -/
def Attempt.valid (a : Attempt) (previous : Nat) : Bool :=
  a.bound && a.offer.permits a.selected &&
    decide (previous ≤ a.issued ∧ a.issued ≤ a.now ∧
      a.lifetime ≤ maxLifetime ∧ a.now < a.issued + a.lifetime)

theorem Attempt.valid_iff (a : Attempt) (previous : Nat) :
    a.valid previous = true ↔
      a.bound = true ∧ a.offer.permits a.selected = true ∧ previous ≤ a.issued ∧
      a.issued ≤ a.now ∧ a.lifetime ≤ maxLifetime ∧ a.now < a.issued + a.lifetime := by
  simp [valid, and_assoc]

theorem Attempt.zero_invalid {a : Attempt} (zero : a.lifetime = 0) (previous : Nat) :
    a.valid previous = false := by
  rw [← Bool.not_eq_true, valid_iff, zero]
  omega

structure Rules where
  /-- Require the two guarantees inherited from the original connection. -/
  requireOrigin : Bool
  /-- Require actual fresh hybrid key agreement on every resumption. -/
  requireFresh : Bool
  /-- An optional absolute age limit counted from the original handshake. -/
  cap : Option Nat
  deriving DecidableEq, Repr

def Rules.timely (p : Rules) (origin now : Nat) : Bool :=
  match p.cap with
  | none => true
  | some limit => decide (now < origin + limit)

def Rules.allows (p : Rules) (origin : Nat) (a : Attempt) : Bool :=
  (!p.requireFresh || a.selected.fresh) && p.timely origin a.now

structure State where
  origin : Nat
  previous : Nat
  evidence : Evidence
  deriving DecidableEq, Repr

def start (x : Profile) (t : Nat) : State := ⟨t, t, initial x⟩

def State.advance (s : State) (a : Attempt) : State :=
  ⟨s.origin, a.now, s.evidence.next a.selected⟩

def approved (p : Rules) (s : State) (a : Attempt) : Bool :=
  a.valid s.previous && (!p.requireOrigin || s.evidence.backed) && p.allows s.origin a

def run (p : Rules) (s : State) : List Attempt → Option State
  | [] => some s
  | a :: rest => if approved p s a then run p (s.advance a) rest else none

def ValidFrom (previous : Nat) : List Attempt → Prop
  | [] => True
  | a :: rest => a.valid previous = true ∧ ValidFrom a.now rest

def Matches (p : Rules) (s : State) (xs : List Attempt) : Prop :=
  (xs ≠ [] → p.requireOrigin = true → s.evidence.backed = true) ∧
  ∀ a ∈ xs, p.allows s.origin a = true

theorem matches_cons (p : Rules) (s : State) (a : Attempt) (xs : List Attempt) :
    Matches p s (a :: xs) ↔
      (p.requireOrigin = true → s.evidence.backed = true) ∧
      p.allows s.origin a = true ∧ Matches p (s.advance a) xs := by
  simp only [Matches, State.advance, Evidence.next_backed, List.forall_mem_cons,
    ne_eq, List.cons_ne_nil, not_false_eq_true, true_implies]
  exact ⟨fun ⟨origin,allowed,rest⟩ => ⟨origin,allowed,fun _ => origin,rest⟩,
    fun ⟨origin,allowed,_,rest⟩ => ⟨origin,allowed,rest⟩⟩

/-- Exact factorization of a sequential check. All selected modes and
ages are checked, but the two inherited guarantees need be checked once. -/
theorem run_iff (p : Rules) (s : State) (xs : List Attempt) (t : State) :
    run p s xs = some t ↔
      ValidFrom s.previous xs ∧ Matches p s xs ∧ xs.foldl State.advance s = t := by
  induction xs generalizing s with
  | nil => simp [run, ValidFrom, Matches]
  | cons a xs ih =>
    rw [run, ValidFrom, matches_cons, List.foldl_cons]
    have ha : approved p s a = true ↔
        a.valid s.previous = true ∧ (p.requireOrigin = true → s.evidence.backed = true) ∧
          p.allows s.origin a = true := by
      cases h : p.requireOrigin <;> simp [approved,h,and_assoc]
    split
    · rename_i accepted
      obtain ⟨valid,origin,allowed⟩ := ha.mp accepted
      rw [ih]
      exact ⟨fun ⟨v,m,e⟩ => ⟨⟨valid,v⟩,⟨origin,allowed,m⟩,e⟩,
        fun ⟨⟨_,v⟩,⟨_,_,m⟩,e⟩ => ⟨v,m,e⟩⟩
    · rename_i bad
      exact ⟨fun h => by contradiction,
        fun ⟨⟨v,_⟩,⟨o,a',_⟩,_⟩ => (bad (ha.mpr ⟨v,o,a'⟩)).elim⟩

theorem run_some_iff (p : Rules) (s : State) (xs : List Attempt) :
    (run p s xs).isSome = true ↔ ValidFrom s.previous xs ∧ Matches p s xs := by
  simp only [Option.isSome_iff_exists, run_iff]
  exact ⟨fun ⟨_,v,m,_⟩ => ⟨v,m⟩,fun ⟨v,m⟩ => ⟨_,v,m,rfl⟩⟩

theorem fold_origin (s : State) (xs : List Attempt) :
    (xs.foldl State.advance s).origin = s.origin := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih => exact ih (s.advance a)

theorem fold_evidence (s : State) (xs : List Attempt) :
    (xs.foldl State.advance s).evidence =
      (xs.map Attempt.selected).foldl Evidence.next s.evidence := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih => exact ih (s.advance a)

theorem run_origin {p : Rules} {s t : State} {xs : List Attempt}
    (ok : run p s xs = some t) : t.origin = s.origin :=
  (run_iff .. |>.mp ok).2.2 ▸ fold_origin s xs

/-- A policy change alone cannot add resumption successes when the
underlying ticket chain and all negotiations are held fixed. -/
theorem tightening_iff (p : Rules) (s : State) (xs : List Attempt) (t : State) :
    run p s xs = some t ↔
      run ⟨false,false,none⟩ s xs = some t ∧ Matches p s xs := by
  have base : Matches ⟨false,false,none⟩ s xs := by
    simp [Matches, Rules.allows, Rules.timely]
  simp only [run_iff, base, true_and]
  exact ⟨fun ⟨v,m,e⟩ => ⟨⟨v,e⟩,m⟩,fun ⟨⟨v,e⟩,m⟩ => ⟨v,m,e⟩⟩

theorem run_append (p : Rules) (s : State) (xs ys : List Attempt) :
    run p s (xs ++ ys) = (run p s xs).bind fun u => run p u ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.cons_append, run]
    split
    · exact ih _
    · rfl

/-- The caller can test the lineage independently of the original
local policy. We check only resumptions and assume no certificate fallback. -/
theorem migration_iff {c : Client} {server : List Profile} {x : Profile} {τ : Nat}
    {xs : List Attempt} (done : c.run optional server = some x) (used : xs ≠ [])
    (cap : Option Nat) :
    (run ⟨true,true,cap⟩ (start x τ) xs).isSome = true ↔
      c.run strict server = some x ∧ ValidFrom τ xs ∧
      ∀ a ∈ xs, a.selected.fresh = true ∧ Rules.timely ⟨true,true,cap⟩ τ a.now = true := by
  have same : (start x τ).evidence.backed = true ↔ x.Protected := backed_iff x []
  rw [run_some_iff, Client.strict_run_iff]
  simp only [Matches, true_implies, same, done, true_and, Rules.allows, Bool.not_true,
    Bool.false_or, Bool.and_eq_true]
  exact ⟨fun ⟨v,px,r⟩ => ⟨px used,v,r⟩,fun ⟨px,v,r⟩ => ⟨v,fun _ => px,r⟩⟩

/-- A completed nonempty chain accepted under origin enforcement
preserves the two conditional assurances. -/
theorem assured {p : Rules} {x : Profile} {τ : Nat} {xs : List Attempt} {u : State}
    (required : p.requireOrigin = true) (used : xs ≠ [])
    (ok : run p (start x τ) xs = some u) {c : Claims} (h : c.Sound x) :
    u.evidence.backed = true ∧ c.secret (xs.map Attempt.selected) ∧
      c.peer (xs.map Attempt.selected) := by
  obtain ⟨_,⟨origin,_⟩,rfl⟩ := (run_iff ..).mp ok
  have root : x.Protected := (backed_iff x []).mp (origin used required)
  rw [fold_evidence]
  exact ⟨(backed_iff x _).mpr root,(joint_iff x _).mpr root c h⟩

theorem assured_prefix {p : Rules} {x : Profile} {τ : Nat} {xs ys : List Attempt} {u : State}
    (required : p.requireOrigin = true) (used : xs ≠ [])
    (ok : run p (start x τ) (xs ++ ys) = some u) {c : Claims} (h : c.Sound x) :
    ∃ t, run p (start x τ) xs = some t ∧ t.evidence.backed = true ∧
      c.secret (xs.map Attempt.selected) ∧ c.peer (xs.map Attempt.selected) := by
  rw [run_append] at ok
  obtain ⟨t,done,_⟩ := Option.bind_eq_some_iff.mp ok
  exact ⟨t,done,assured required used done h⟩

end NetworkPQC.TLS.Resumption
