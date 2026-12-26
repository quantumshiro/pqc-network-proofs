import NetworkPQC.Core.Network
import NetworkPQC.BGP.Provenance

/-!
# Arbitrary mixed-deployment traces

'peer' in an announcement is the ingress session index. Its identity, the
local AS, AFI-specific capabilities, and the validation snapshot are external
to the UPDATE. An untrusted UPDATE cannot select the local phase.
-/

namespace NetworkPQC.BGP.Routing

open Control

variable {PK S : Type}

structure Capabilities where
  bgpsec : Bool
  extended : Bool
  deriving Repr

structure Config (PK : Type) where
  db : Snapshot PK
  link : ASN → AFI → Capabilities

structure Route (S : Type) where
  peer : ASN
  update : Update S
  deriving Repr, DecidableEq

abbrev Slot := Prefix × ASN
abbrev RIB (PK S : Type) := State Slot (Config PK) (Route S)
abbrev Action (PK S : Type) := Event Slot (Config PK) (Route S)
abbrev Network (PK S : Type) := Fabric ASN Slot (Config PK) (Route S)
abbrev Traffic (PK S : Type) := List (Delivery ASN Slot (Config PK) (Route S))

def Route.slot (r : Route S) : Slot := (r.update.nlri, r.peer)

def session (a : ASN) (cfg : Config PK) (r : Route S) : Session :=
  let cap := cfg.link r.peer r.update.nlri.afi
  ⟨a, r.peer, cap.bgpsec, cap.extended⟩

def gate (c : Crypto PK S) (a : ASN) : Gate Slot (Config PK) (Route S) where
  slot := Route.slot
  check p cfg r := admit c p cfg.db (session a cfg r) r.update

def boot (phases : ASN → Phase) (cfg : ASN → Config PK) : Network PK S :=
  fun a => initial (phases a) 0 (cfg a)

/-- No lower-ranked route gets to bypass the gate. The score is arbitrary
and may even prefer routes with no post-quantum signatures. -/
def select (s : RIB PK S) (net : Prefix) (peers : List ASN) (score : Route S → Nat) :=
  choose s (peers.map (net, ·)) score

theorem selection_spec {c : Crypto PK S} {a : ASN} {s : RIB PK S}
    {net : Prefix} {peers : List ASN} {score : Route S → Nat} {r : Route S}
    (valid : Valid (gate c a) s) (hs : select s net peers score = some r) :
    r.update.nlri = net ∧ r.peer ∈ peers ∧ s.table r.slot = some r ∧
    admit c s.phase s.data.db (session a s.data r) r.update = true := by
  obtain ⟨k, hm, he⟩ := (chosen hs).1
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
  obtain ⟨hslot, ha⟩ := valid _ _ he
  change (r.update.nlri, r.peer) = (net, p) at hslot
  obtain ⟨hn, heq⟩ := Prod.mk.inj hslot
  exact ⟨hn, heq.symm ▸ hp, by rwa [show r.slot = _ from hslot], ha⟩

theorem boot_valid (c : Crypto PK S) (phases : ASN → Phase) (cfg : ASN → Config PK)
    (a : ASN) : Valid (gate c a) (boot phases cfg a) :=
  initial_valid _ _ _ _

/-- End-to-end invariant: chosen entries were actually announced to this
router, fit its current session, and satisfy its *current* phase and view.
Other nodes can be in any phase. -/
theorem trace_selection (c : Crypto PK S) (phases : ASN → Phase) (cfg : ASN → Config PK)
    (es : Traffic PK S) (a : ASN) {net : Prefix} {peers : List ASN}
    {score : Route S → Nat} {r : Route S}
    (hs : select (execute (gate c) (boot phases cfg) es a) net peers score = some r) :
    let t := execute (gate c) (boot phases cfg) es a
    r.update.nlri = net ∧ r.peer ∈ peers ∧ Event.announce r ∈ project a es ∧
      admit c t.phase t.data.db (session a t.data r) r.update = true := by
  have hv := execute_valid (boot_valid c phases cfg) es a
  obtain ⟨hn, hm, hr, ha⟩ := selection_spec hv hs
  rw [project_execute] at hr
  exact ⟨hn, hm, (run_source hr).resolve_left (by simp [boot, initial]), ha⟩

/-- Main migration result. Once this AS crossed the PQ threshold, *all*
future selected routes, including any retained or reannounced ones, have
authorized origins and exact honest-AS path provenance, conditional on
the current PQ view, signing discipline and no fresh PQ success.
No premise refers to the security of the classical cryptography. -/
theorem migration_safe (w : World PK S) (c : Crypto PK S)
    (phases : ASN → Phase) (cfg : ASN → Config PK) (past future : Traffic PK S)
    (a : ASN) {net : Prefix} {peers : List ASN} {score : Route S → Nat} {r : Route S}
    (cut : (execute (gate c) (boot phases cfg) past a).phase.requires .pq = true) :
    let t := execute (gate c) (boot phases cfg) (past ++ future) a
    let s := session a t.data r
    select t net peers score = some r →
    Faithful w .pq (t.data.db .pq) → Disciplined w .pq →
    ¬FreshAt w c t.data.db s r.update .pq →
    r.update.nlri = net ∧ r.peer ∈ peers ∧
      r.update.bytes c ≤ limit s.extended ∧
      Checked c t.data.db s r.update .pq ∧ Safe w s r.update := by
  intro t s hs ht hd hf
  obtain ⟨hn, hm, _, ha⟩ := trace_selection c phases cfg (past ++ future) a hs
  have hq := pq_persists (gate c) (boot phases cfg) past future a cut
  have h := admit_iff.mp ha
  exact ⟨hn, hm, h.1, h.2.2 .pq hq, protected_safe ha hq ht hd hf⟩

/-- A dual-to-PQ-only policy change, alone, loses no installed entry. -/
theorem retirement_preserves (c : Crypto PK S) (a : ASN) (t : RIB PK S)
    (valid : Valid (gate c a) t) (phase : t.phase = .dual) :
    (step (gate c a) t (.advance .pqOnly)).table = t.table := by
  funext k
  have next : Phase.pqOnly.rank = t.phase.rank + 1 := by rw [phase]; rfl
  cases he : t.table k with
  | none => simp [step, next, recheck, he, keep]
  | some r =>
    refine (advance_iff _ _ next _ _).mpr ⟨he, ?_⟩
    have ha := (valid _ _ he).2
    rw [phase] at ha
    exact (dual_iff_both _ _ _ _).mp ha |>.2

/-- A freshly applied snapshot with no current matching VRP cannot leave
a previously installed route eligible in the required lane. -/
theorem revoke_origin (c : Crypto PK S) (a : ASN) (t : RIB PK S)
    (cfg : Config PK) (v : Nat) (hv : t.version < v) (r : Route S) (l : Lane)
    (need : t.phase.requires l = true)
    (absent : ¬ ∃ x ∈ (cfg.db l).vrps, x.Matches r.update.nlri (origin r.update.path)) :
    (step (gate c a) t (.refresh v cfg)).table r.slot ≠ some r := by
  intro h
  have ha := ((refresh_iff _ _ _ hv _ _).mp h).2
  exact absent ((admit_iff.mp ha).2.2 l need).originValid

/-- Revoking *all* matching keys for even one signature position is enough.
A different currently authorized key with the same SKI is not ruled out by
revoking a single certificate. -/
theorem revoke_key (c : Crypto PK S) (a : ASN) (t : RIB PK S)
    (cfg : Config PK) (v : Nat) (hv : t.version < v) (r : Route S) (l : Lane)
    (need : t.phase.requires l = true) (j : Job S) (hj : j ∈ r.update.work a l)
    (absent : ∀ pk, (⟨j.signer, j.segment.ski, pk⟩ : Binding PK) ∉ (cfg.db l).keys) :
    (step (gate c a) t (.refresh v cfg)).table r.slot ≠ some r := by
  intro h
  have ha := ((refresh_iff _ _ _ hv _ _).mp h).2
  obtain ⟨pk, hm, _⟩ := Job.check_iff.mp (((admit_iff.mp ha).2.2 l need).jobs j hj)
  exact absent pk hm

end NetworkPQC.BGP.Routing
