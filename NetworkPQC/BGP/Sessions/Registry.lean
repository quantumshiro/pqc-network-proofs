import NetworkPQC.BGP.Measurement
import NetworkPQC.BGP.Retirement

/-!
# BGPsec session inventory

One logical session per directed AS pair and AFI. A shared OPEN fixes
four-octet-AS support and extended-size reception for the two AFIs. The
BGPsec capability for version 0 is directional and AFI-specific. The
per-port assurance requirement is trusted local configuration.
-/

namespace NetworkPQC.BGP.Sessions

open Adoption Deployment Export Measurement Placement

structure Port where
  src : ASN
  dst : ASN
  afi : AFI
  deriving Repr, DecidableEq

structure Announced where
  fourOctet : Bool
  extended : Bool
  mp : AFI → Bool
  send : AFI → Bool
  receive : AFI → Bool

structure Book (PK : Type) where
  ports : List Port
  /-- 'advertised a b' gives the OPEN capabilities announced by a to b. -/
  advertised : ASN → ASN → Announced
  policy : Port → Phase
  db : Port → Snapshot PK
  extra : Port → Nat

structure Arrival (S : Type) where
  src : ASN
  dst : ASN
  packet : Update S

namespace Book

variable {PK S : Type} (b : Book PK)

/-- The policy inventory includes silent sessions and failed negotiations.
There is no implicit algorithm-suite negotiation. -/
def policies : List (ASN × Phase) :=
  b.ports.map fun e => (e.dst, b.policy e)

/-- Reuse the baseline populations and activity logs in a configuration
comparison. Ignore the old policies entirely. -/
def survey (w : Survey ASN) : Survey ASN := {w with policies := b.policies}

def enabled (e : Port) : Bool :=
  let a := b.advertised e.src e.dst
  let z := b.advertised e.dst e.src
  decide (e ∈ b.ports) && a.fourOctet && z.fourOctet &&
    a.mp e.afi && z.mp e.afi && a.send e.afi && z.receive e.afi

def link (e : Port) : Link PK :=
  ⟨b.db e, b.policy e, b.enabled e, (b.advertised e.dst e.src).extended, b.extra e⟩

def links (afi : AFI) : Links PK := fun src dst => b.link ⟨src,dst,afi⟩

def session (e : Port) : Session := (b.link e).session e.dst e.src

theorem enabled_iff (e : Port) :
    b.enabled e = true ↔ e ∈ b.ports ∧
      (b.advertised e.src e.dst).fourOctet = true ∧
      (b.advertised e.dst e.src).fourOctet = true ∧
      (b.advertised e.src e.dst).mp e.afi = true ∧
      (b.advertised e.dst e.src).mp e.afi = true ∧
      (b.advertised e.src e.dst).send e.afi = true ∧
      (b.advertised e.dst e.src).receive e.afi = true := by
  simp [enabled, and_assoc]

theorem recorded {e : Port} (ok : (b.session e).bgpsec = true) : e ∈ b.ports :=
  ((b.enabled_iff e).mp ok).1

theorem mem_receivers (w : Survey ASN) (r : ASN) :
    r ∈ (b.survey w).receivers ↔ ∃ e ∈ b.ports, e.dst = r := by
  simp [survey, policies, Survey.receivers]

theorem mem_required (w : Survey ASN) (r : ASN) :
    r ∈ (b.survey w).required ↔
      (∃ e ∈ b.ports, e.dst = r) ∧
      ∀ e ∈ b.ports, e.dst = r → (b.policy e).requires .pq = true := by
  rw [Survey.mem_required, mem_receivers]
  simp only [survey, policies, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨seen,all⟩
    exact ⟨seen,fun e he here => all _ ⟨e,he,here,rfl⟩⟩
  · rintro ⟨seen,all⟩
    refine ⟨seen,?_⟩
    rintro p ⟨e,he,here,rfl⟩
    exact all e he here

def reading (a : Arrival S) : Checking PK S :=
  let e : Port := ⟨a.src,a.dst,a.packet.nlri.afi⟩
  ⟨b.session e,b.db e,a.packet⟩

/-- A local signing event counts regardless of delivery. Checking events
use this inventory's session and trust data, including the receiver's
size advertisement. They can be optional diagnostic checks. -/
def measure (U I : Finset ASN) (sign : Signer S) (c : Crypto PK S)
    (outgoing : List (Signing S)) (incoming : List (Arrival S)) : Survey ASN :=
  observe U I b.policies sign c ⟨outgoing,incoming.map b.reading⟩

theorem verifier_on_record {U I : Finset ASN} {sign : Signer S} {c : Crypto PK S}
    {outgoing : List (Signing S)} {incoming : List (Arrival S)} {r : ASN}
    (used : r ∈ (b.measure U I sign c outgoing incoming).verifiers) :
    ∃ a ∈ incoming, a.dst = r ∧ ⟨a.src,r,a.packet.nlri.afi⟩ ∈ b.ports ∧
      a.packet.bytes c ≤ limit (b.advertised r a.src).extended := by
  obtain ⟨event,member,sz,wf,_,eq⟩ := checker_iff.mp used
  obtain ⟨a,mem,rfl⟩ := List.mem_map.mp member
  change a.dst = r at eq
  subst r
  exact ⟨a,mem,rfl,b.recorded (e := ⟨a.src,a.dst,a.packet.nlri.afi⟩) wf.secure,sz⟩

/-- Recompute *all* links for the demand from the book, ignoring cached
links. The request's prefix, signing profile and candidate paths stay fixed. -/
def bind (d : Demand PK S) : Demand PK S :=
  {d with links := b.links d.net.afi}

theorem traversed {c : Crypto PK S} {sign : Signer S} {emit : Phase} {n : Prefix}
    {r : ASN} {p : Path}
    (ok : traverses c (b.links n.afi) sign emit n r p = true) :
    EveryHop r p fun dst h hs =>
      let e : Port := ⟨h.asn,dst,n.afi⟩
      e ∈ b.ports ∧ b.enabled e = true ∧
      admit c (b.policy e) (b.db e) (b.session e)
        (generate sign emit n dst (h :: hs) (b.extra e)) = true := by
  induction p generalizing r with
  | nil => simp [EveryHop]
  | cons h hs ih =>
    rw [every_cons]
    obtain ⟨tail,here⟩ := Bool.and_eq_true _ _ |>.mp ok
    have active := (admit_iff.mp here).2.1.secure
    exact ⟨⟨b.recorded (e := ⟨h.asn,r,n.afi⟩) active,active,here⟩,ih tail⟩

/-- Arbitrary input to the protected table, including traffic that never
appeared in the candidate families. The port membership follows from
admission. No separate lookup of a policy from a potentially stale survey. -/
theorem inbound {world : World PK S} {w : Survey ASN} {R : Finset ASN}
    {c : Crypto PK S} {u : Update S} {src dst : ASN}
    (guarded : Secured (b.survey w) R) (target : dst ∈ R)
    (trust : Faithful world .pq (b.db ⟨src,dst,u.nlri.afi⟩ .pq))
    (disc : Disciplined world .pq)
    (auth : ¬FreshAt world c (b.db ⟨src,dst,u.nlri.afi⟩)
      (b.session ⟨src,dst,u.nlri.afi⟩) u .pq)
    (ok : admit c (b.policy ⟨src,dst,u.nlri.afi⟩) (b.db ⟨src,dst,u.nlri.afi⟩)
      (b.session ⟨src,dst,u.nlri.afi⟩) u = true) :
    Safe world (b.session ⟨src,dst,u.nlri.afi⟩) u := by
  have mem := b.recorded (e := ⟨src,dst,u.nlri.afi⟩) (admit_iff.mp ok).2.1.secure
  have required := (secured_iff ..).mp guarded target
  exact protected_safe ok (((b.mem_required w dst).mp required).2 _ mem rfl) trust disc auth

end Book

end NetworkPQC.BGP.Sessions
