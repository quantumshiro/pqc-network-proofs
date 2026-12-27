module

public import NetworkPQC.TLS.Resumption.Tickets
public import Mathlib.Data.Finset.Card

@[expose] public section

/-!
# Early data and replay domains

A first flight has no knowledge of the server's eventual choice of key
share. Client eligibility and server processing are separate decisions.
For a single authenticated first-flight identity and a fixed replay
window, a domain uses one consistent, atomic test-and-record store.
-/

namespace NetworkPQC.TLS.Resumption.Early

open Finset

/-- Local knowledge before sending a nonempty application payload. -/
structure Flight where
  issued : Nat
  lifetime : Nat
  now : Nat
  /-- Includes association to this parent, hostname, and first PSK. -/
  ticketOK : Bool
  /-- Application profile permits this specific operation. -/
  appAllows : Bool
  bytes : Nat
  maxBytes : Nat
  /-- Does *this payload* require a fresh hybrid key in this session? -/
  newKeyRequired : Bool
  /-- This operation's local maximum age of the root authentication. -/
  originLimit : Nat
  deriving DecidableEq, Repr

def permits (s : State) (f : Flight) : Bool :=
  s.evidence.backed && !f.newKeyRequired && f.ticketOK && f.appAllows &&
    decide (0 < f.bytes ∧ f.bytes ≤ f.maxBytes ∧ s.previous ≤ f.issued ∧
      f.issued ≤ f.now ∧ f.lifetime ≤ maxLifetime ∧ f.now < f.issued + f.lifetime ∧
      f.now < s.origin + f.originLimit)

theorem permits_iff (s : State) (f : Flight) :
    permits s f = true ↔ s.evidence.backed = true ∧ f.newKeyRequired = false ∧
      f.ticketOK = true ∧ f.appAllows = true ∧ 0 < f.bytes ∧ f.bytes ≤ f.maxBytes ∧
      s.previous ≤ f.issued ∧ f.issued ≤ f.now ∧ f.lifetime ≤ maxLifetime ∧
      f.now < f.issued + f.lifetime ∧ f.now < s.origin + f.originLimit := by
  simp [permits,and_assoc]

theorem fresh_excludes_early (s : State) {f : Flight} (need : f.newKeyRequired = true) :
    permits s f = false := by simp [permits,need]

/-- This uses the history ending *before* the new ClientHello. -/
theorem prior_guarantees {p : Rules} {x : Profile} {τ : Nat} {xs : List Attempt}
    {s : State} {f : Flight} (history : run p (start x τ) xs = some s)
    (send : permits s f = true) :
    x.Protected ∧ ∀ c : Claims, c.Sound x →
      c.secret (xs.map Attempt.selected) ∧ c.peer (xs.map Attempt.selected) := by
  have evidence := ((permits_iff ..).mp send).1
  rw [← ((run_iff ..).mp history).2.2,fold_evidence] at evidence
  have root := (backed_iff x (xs.map Attempt.selected)).mp evidence
  exact ⟨root,(joint_iff ..).mpr root⟩

/-- Server prerequisites before claiming a replay record. 'baseline'
includes binder, prior context, local expiry, application permission
and record-level checks available at this stage, not a future Finished. -/
structure Checks where
  baseline : Bool
  firstPsk : Bool
  sameVersionSuiteAlpn : Bool
  ageOK : Bool
  noRetry : Bool
  deriving DecidableEq, Repr

def Checks.pass (g : Checks) : Bool :=
  g.baseline && g.firstPsk && g.sameVersionSuiteAlpn && g.ageOK && g.noRetry

structure Visit (Z : Type) where
  zone : Z
  checks : Checks
  deriving DecidableEq, Repr

variable {Z : Type} [DecidableEq Z]

/-- Each domain accepts the same validated identity at most once.
A rejected request consumes no record in this abstraction. -/
def count (seen : Finset Z) : List (Visit Z) → Nat
  | [] => 0
  | v :: vs =>
    if v.checks.pass && decide (v.zone ∉ seen) then
      count (insert v.zone seen) vs + 1
    else count seen vs

def eligible (vs : List (Visit Z)) : Finset Z :=
  ((vs.filter fun v => v.checks.pass).map Visit.zone).toFinset

theorem mem_eligible {z : Z} {vs : List (Visit Z)} :
    z ∈ eligible vs ↔ ∃ v ∈ vs, v.checks.pass = true ∧ v.zone = z := by
  simp [eligible,and_assoc]

/-- The exact number of acceptances equals the number of distinct
eligible domains not already covered by the initial replay store. -/
theorem count_eq (seen : Finset Z) (vs : List (Visit Z)) :
    count seen vs = (eligible vs \ seen).card := by
  induction vs generalizing seen with
  | nil => simp [count,eligible]
  | cons v vs ih =>
    by_cases pass : v.checks.pass = true
    · have add : eligible (v :: vs) = insert v.zone (eligible vs) := by
        simp [eligible,pass]
      by_cases recorded : v.zone ∈ seen
      · have same : insert v.zone (eligible vs) \ seen = eligible vs \ seen := by
          ext z
          simp only [mem_sdiff,mem_insert]
          grind
        simp [count,pass,recorded,add,ih,same]
      · have more : insert v.zone (eligible vs) \ seen =
            insert v.zone (eligible vs \ insert v.zone seen) := by
          ext z
          simp only [mem_sdiff,mem_insert]
          grind
        have fresh : v.zone ∉ eligible vs \ insert v.zone seen := by simp
        simp only [count,pass,recorded,not_false_eq_true,decide_true,Bool.and_self,ite_true,
          ih,add,more,card_insert_of_notMem fresh]
    · have skip : eligible (v :: vs) = eligible vs := by simp [eligible,pass]
      simp [count,pass,skip,ih]

/-- First-flight uses accepted by both the client policy and domain
checks. The list is for one authenticated identity, not arbitrary data. -/
def processed (s : State) (f : Flight) (vs : List (Visit Z)) : Nat :=
  if permits s f then count ∅ vs else 0

theorem processed_eq (s : State) (f : Flight) (vs : List (Visit Z)) :
    processed s f vs = if permits s f then (eligible vs).card else 0 := by
  simp [processed,count_eq]

theorem once_iff {s : State} {f : Flight} (send : permits s f = true) (vs : List (Visit Z)) :
    processed s f vs ≤ 1 ↔
      ∀ v ∈ vs, v.checks.pass = true → ∀ w ∈ vs, w.checks.pass = true → v.zone = w.zone := by
  simp only [processed_eq, send, ite_true, card_le_one]
  constructor
  · intro same v hv pv w hw pw
    exact same _ (mem_eligible.mpr ⟨v,hv,pv,rfl⟩) _ (mem_eligible.mpr ⟨w,hw,pw,rfl⟩)
  · intro same a ha b hb
    obtain ⟨v,hv,pv,rfl⟩ := mem_eligible.mp ha
    obtain ⟨w,hw,pw,rfl⟩ := mem_eligible.mp hb
    exact same v hv pv w hw pw

/-- Sharp worst case for domains which could all accept the same
identity. A bound on the number of servers is unnecessary when
servers share the same atomic replay store. -/
theorem worst_case_iff {s : State} {f : Flight} (send : permits s f = true)
    (zones : Finset Z) (k : Nat) :
    (∀ vs : List (Visit Z), eligible vs ⊆ zones → processed s f vs ≤ k) ↔
      zones.card ≤ k := by
  simp only [processed_eq, send, ite_true]
  constructor
  · intro all
    let yes : Checks := ⟨true,true,true,true,true⟩
    let visits := zones.toList.map fun z => Visit.mk z yes
    have covers : eligible visits = zones := by
      ext z
      simp [mem_eligible,visits,yes,Checks.pass]
    exact covers ▸ all visits covers.subset
  · exact fun size _ sub => (card_le_card sub).trans size

end NetworkPQC.TLS.Resumption.Early
