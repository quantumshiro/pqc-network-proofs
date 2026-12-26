module

public import NetworkPQC.Core.Policy

@[expose] public section

/-!
# DNSSEC positive answers at the apex of a delegated zone

Each entry extends the parent's name by one label. A candidate proof selects
one DS record, one key signing the DNSKEY RRset and one zone key per lane.
Both lanes refer to the same RRsets. An absent signature may be represented
by a token rejected by the verification oracle.
-/

namespace NetworkPQC.DNSSEC

abbrev Zone := List Nat

structure Key where
  lane : Lane
  id : Nat
  zoneFlag : Bool
  deriving DecidableEq, Repr

inductive RecordType where
  | a
  | aaaa
  | mx
  deriving DecidableEq, Repr

structure Query where
  apex : Zone
  kind : RecordType
  deriving DecidableEq, Repr

/-- Natural numbers stand for parsed DS records and canonical RDATA, respectively. -/
inductive Statement where
  | ds (parent child : Zone) (records : List Nat)
  | dnskey (zone : Zone) (keys : List Key)
  | answer (query : Query) (data : Nat)
  deriving DecidableEq, Repr

structure RRSIG where
  inception : Nat
  expiration : Nat
  originalTTL : Nat
  token : Nat
  deriving DecidableEq, Repr

def RRSIG.current (s : RRSIG) (now : Nat) : Bool :=
  decide (s.inception ≤ now ∧ now ≤ s.expiration)

structure Selection where
  record : Nat
  ksk : Key
  zsk : Key
  dsSig : RRSIG
  keySig : RRSIG

structure Delegation where
  label : Nat
  records : List Nat
  keys : List Key
  select : Lane → Selection

structure Response where
  root : Lane → Key
  steps : List Delegation
  data : Nat
  answerSig : Lane → RRSIG

/-- A root key is already authenticated. The DS matcher checks the exact
owner, key digest, tag and algorithm. Signature verification binds signer,
algorithm, tag, signed metadata and canonical statement. -/
structure Validator where
  now : Nat
  anchor : Key → Bool
  matchesDS : Zone → Nat → Key → Bool
  verify : Key → Statement → RRSIG → Bool

namespace Validator

variable (v : Validator)

def check (l : Lane) (k : Key) (m : Statement) (s : RRSIG) : Bool :=
  decide (k.lane = l) && k.zoneFlag && s.current v.now && v.verify k m s

def step (l : Lane) (parent : Zone) (signer : Key) (d : Delegation) : Bool :=
  let child := d.label :: parent
  let a := d.select l
  v.check l signer (.ds parent child d.records) a.dsSig &&
    decide (a.record ∈ d.records) && v.matchesDS child a.record a.ksk &&
    decide (a.ksk ∈ d.keys) && v.check l a.ksk (.dnskey child d.keys) a.keySig &&
    decide (a.zsk ∈ d.keys)

def walk (l : Lane) (q : Query) (data : Nat) (sig : RRSIG) :
    Zone → Key → List Delegation → Bool
  | zone, k, [] => decide (q.apex = zone) && v.check l k (.answer q data) sig
  | zone, k, d :: ds => v.step l zone k d &&
      walk l q data sig (d.label :: zone) (d.select l).zsk ds

def evidence (q : Query) (r : Response) (l : Lane) : Bool :=
  v.anchor (r.root l) && v.walk l q r.data (r.answerSig l) [] (r.root l) r.steps

/-- An experimental strict policy on complete, homogeneous candidate chains. -/
def accepts (p : Phase) (q : Query) (r : Response) : Bool :=
  p.passes (v.evidence q r)

/-- Comparator restricted to the same two candidate chains. -/
def either (q : Query) (r : Response) : Bool :=
  v.evidence q r .classical || v.evidence q r .pq

theorem check_iff {l : Lane} {k : Key} {m : Statement} {s : RRSIG} :
    v.check l k m s = true ↔ k.lane = l ∧ k.zoneFlag = true ∧
      s.current v.now = true ∧ v.verify k m s = true := by
  simp [check, and_assoc]

theorem step_iff {l : Lane} {z : Zone} {k : Key} {d : Delegation} :
    v.step l z k d = true ↔
      let a := d.select l
      let child := d.label :: z
      v.check l k (.ds z child d.records) a.dsSig = true ∧
      a.record ∈ d.records ∧ v.matchesDS child a.record a.ksk = true ∧
      a.ksk ∈ d.keys ∧ v.check l a.ksk (.dnskey child d.keys) a.keySig = true ∧
      a.zsk ∈ d.keys := by
  simp [step, and_assoc]

end Validator

/-- Publication and authorization are distinct from the bits returned by the validator. -/
structure World where
  issued : Key → Statement → RRSIG → Prop
  delegated : Zone → Key → Prop
  trusted : Zone → Key → Prop
  authorized : Query → Nat → Prop

/-- Local assumptions scoped to a single lane and the current observation.
Only signatures made under authenticated keys are required to be genuine. -/
structure Sound (v : Validator) (w : World) (l : Lane) : Prop where
  root : ∀ k, k.lane = l → v.anchor k = true → w.trusted [] k
  recorded : ∀ z k m s, (w.trusted z k ∨ w.delegated z k) →
    v.check l k m s = true → w.issued k m s
  delegate : ∀ z child k records s record ksk, w.trusted z k →
    s.current v.now = true → w.issued k (.ds z child records) s →
    record ∈ records → v.matchesDS child record ksk = true → w.delegated child ksk
  keyset : ∀ z k keys s zsk, w.delegated z k → s.current v.now = true →
    w.issued k (.dnskey z keys) s → k ∈ keys → zsk ∈ keys → w.trusted z zsk
  publish : ∀ q data k s, w.trusted q.apex k → s.current v.now = true →
    w.issued k (.answer q data) s → w.authorized q data

namespace Sound

variable {v : Validator} {w : World} {l : Lane} {q : Query} {r : Response}

theorem step {z : Zone} {k : Key} {d : Delegation} (h : Sound v w l)
    (hz : w.trusted z k) (ok : v.step l z k d = true) :
    w.trusted (d.label :: z) (d.select l).zsk := by
  obtain ⟨ds, member, matched, ksk, keys, zsk⟩ := v.step_iff.mp ok
  have delegated := h.delegate _ _ _ _ _ _ _ hz (v.check_iff.mp ds).2.2.1
    (h.recorded _ _ _ _ (.inl hz) ds) member matched
  exact h.keyset _ _ _ _ _ delegated (v.check_iff.mp keys).2.2.1
    (h.recorded _ _ _ _ (.inr delegated) keys) ksk zsk

theorem walk {z : Zone} {k : Key} {ds : List Delegation} {data : Nat} {sig : RRSIG}
    (h : Sound v w l) (hz : w.trusted z k)
    (ok : v.walk l q data sig z k ds = true) : w.authorized q data := by
  induction ds generalizing z k with
  | nil =>
    simp only [Validator.walk, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨rfl, valid⟩ := ok
    exact h.publish _ _ _ _ hz (v.check_iff.mp valid).2.2.1
      (h.recorded _ _ _ _ (.inl hz) valid)
  | cons d ds ih =>
    simp only [Validator.walk, Bool.and_eq_true] at ok
    exact ih (h.step hz ok.1) ok.2

theorem evidence (h : Sound v w l) (ok : v.evidence q r l = true) :
    w.authorized q r.data := by
  obtain ⟨anchor, path⟩ := Bool.and_eq_true _ _ |>.mp ok
  have rootLane : (r.root l).lane = l := by
    cases e : r.steps with
    | nil =>
      rw [e, Validator.walk, Bool.and_eq_true] at path
      exact (v.check_iff.mp path.2).1
    | cons d ds =>
      rw [e, Validator.walk, Bool.and_eq_true] at path
      exact (v.check_iff.mp (v.step_iff.mp path.1).1).1
  exact h.walk (h.root _ rootLane anchor) path

/-- The classical lane may make arbitrary errors. -/
theorem pq_accept {p : Phase} (h : Sound v w .pq) (strict : p.requires .pq = true)
    (ok : v.accepts p q r = true) : w.authorized q r.data :=
  h.evidence ((Phase.passes_iff _ _).mp ok .pq strict)

end Sound

end NetworkPQC.DNSSEC
