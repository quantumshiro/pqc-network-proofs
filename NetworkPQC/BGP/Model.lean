import NetworkPQC.BGP.Origin

/-!
# One-prefix BGPsec updates

All lists run from the ingress peer back to the origin (wire order).
The profile is unicast, external BGP, ordinary ASes, positive pCount, no
confederations and zero flags. Classic AS_PATH is forbidden on signed input.
The two option slots enforce at most one block for each of two known suites.
-/

namespace NetworkPQC.BGP

structure Hop where
  asn : ASN
  count : Nat := 1
  flags : Nat := 0
  deriving DecidableEq, Repr, Inhabited

def Hop.ok (h : Hop) : Bool :=
  validAS h.asn && decide (0 < h.count ∧ h.count ≤ 255) && decide (h.flags = 0)

abbrev Path := List Hop

def origin (path : Path) : ASN := (path.getLast?.map Hop.asn).getD 0

/-- AS_PATH expansion for the restricted, positive-pCount profile. -/
def expand (path : Path) : List ASN :=
  path.flatMap fun h => List.replicate h.count h.asn

theorem mem_expand_iff {asNo : ASN} {path : Path}
    (ok : path.all Hop.ok = true) :
    asNo ∈ expand path ↔ ∃ h ∈ path, asNo = h.asn := by
  simp only [expand, List.mem_flatMap, List.mem_replicate]
  constructor
  · rintro ⟨h, hm, -, ha⟩
    exact ⟨h, hm, ha⟩
  · rintro ⟨h, hm, ha⟩
    have hh := List.all_eq_true.mp ok h hm
    simp only [Hop.ok, Bool.and_eq_true, decide_eq_true_eq] at hh
    exact ⟨h, hm, Nat.ne_of_gt hh.1.2.1, ha⟩

/-- The SKI is carried inside the signature segment, not the signed hop. -/
structure Segment (S : Type) where
  ski : SKI
  sig : S
  deriving DecidableEq, Repr

/-- Typed form of RFC 8205 §5.2, Fig. 9. "previous" contains every older
signature segment in the same block. SAFI is fixed to unicast. -/
structure Message (S : Type) where
  target : ASN
  path : Path
  previous : List (Segment S)
  lane : Lane
  nlri : Prefix
  deriving DecidableEq, Repr, Inhabited

/-- One signature verification request, reconstructed from the update. -/
structure Job (S : Type) where
  signer : ASN
  msg : Message S
  segment : Segment S
  deriving DecidableEq, Repr

/-- Session facts supplied by the receiver, for the AFI in question.
'extended' means this receiver advertised extended message support. -/
structure Session where
  receiver : ASN
  peer : ASN
  bgpsec : Bool
  extended : Bool
  deriving Repr, DecidableEq

structure Update (S : Type) where
  nlri : Prefix
  path : Path
  classical : Option (List (Segment S))
  pq : Option (List (Segment S))
  asPathPresent : Bool := false
  extraBytes : Nat := 0
  deriving Repr, DecidableEq

variable {S PK : Type}

def Update.block (u : Update S) : Lane → Option (List (Segment S))
  | .classical => u.classical
  | .pq => u.pq

/-- The size function is supplied by the encoding, not by the sender. -/
structure Crypto (PK S : Type) where
  verify : PK → Message S → S → Bool
  size : Lane → S → Nat

/-- The newly encountered AS is the next target when moving toward the
origin. A separate length test is essential because this recursion zips. -/
def jobs (lane : Lane) (net : Prefix) :
    ASN → Path → List (Segment S) → List (Job S)
  | dst, h :: hs, s :: ss =>
    ⟨h.asn, ⟨dst, h :: hs, ss, lane, net⟩, s⟩ :: jobs lane net h.asn hs ss
  | _, _, _ => []

theorem jobs_length (l : Lane) (n : Prefix) (dst : ASN)
    (path : Path) (ss : List (Segment S)) :
    (jobs l n dst path ss).length = min path.length ss.length := by
  induction path generalizing dst ss with
  | nil => simp [jobs]
  | cons h hs ih =>
    cases ss <;> simp [jobs, ih] <;> omega

def Update.work (u : Update S) (dst : ASN) (l : Lane) : List (Job S) :=
  jobs l u.nlri dst u.path ((u.block l).getD [])

theorem work_length_le (u : Update S) (dst : ASN) (l : Lane) :
    (u.work dst l).length ≤ u.path.length := by
  simp only [Update.work, jobs_length]
  exact Nat.min_le_left _ _

/-- All matching keys are considered. Neither an SKI alone nor an ASN alone
identifies a usable key. -/
def Job.check (j : Job S) (c : Crypto PK S) (keys : List (Binding PK)) : Bool :=
  keys.any fun b =>
    decide (b.asn = j.signer) && decide (b.ski = j.segment.ski) &&
      c.verify b.key j.msg j.segment.sig

theorem Job.check_iff {j : Job S} {c : Crypto PK S} {keys : List (Binding PK)} :
    j.check c keys = true ↔
    ∃ pk, (⟨j.signer, j.segment.ski, pk⟩ : Binding PK) ∈ keys ∧
      c.verify pk j.msg j.segment.sig = true := by
  simp only [Job.check, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, k, pk⟩, h, ⟨ha, hk⟩, hv⟩
    dsimp at ha hk
    subst a k
    exact ⟨pk, h, hv⟩
  · rintro ⟨pk, h, hv⟩
    exact ⟨_, h, ⟨rfl, rfl⟩, hv⟩

/-- Actual sizes include the 20-byte SKI and the 2-byte signature length. -/
def segmentBytes (size : S → Nat) (s : Segment S) : Nat := 22 + size s.sig

def blockBytes (size : S → Nat) : Option (List (Segment S)) → Nat
  | none => 0
  | some ss => 3 + (ss.map (segmentBytes size)).sum

def pathBytes (path : Path) : Nat := 2 + 6 * path.length

/-- Header (19), two UPDATE length fields (2+2), ORIGIN (4),
MP_REACH_NLRI (3-byte header, AFI, SAFI, NH length, next hop, reserved,
prefix length and significant octets) and extended-length path header (4).
Additional attributes or a second IPv6 next hop are charged as extra bytes. -/
def overhead (n : Prefix) (extra : Nat) : Nat :=
  let nh := match n.afi with | .ipv4 => 4 | .ipv6 => 16
  19 + 2 + 2 + 4 + (3 + 2 + 1 + 1 + nh + 1 + 1 + (n.bits.length + 7) / 8) + 4 + extra

def Update.bytes (u : Update S) (c : Crypto PK S) : Nat :=
  overhead u.nlri u.extraBytes + pathBytes u.path +
    blockBytes (c.size .classical) u.classical + blockBytes (c.size .pq) u.pq

/-- RFC 8654 §4, in the direction toward the receiving speaker. -/
def limit (extended : Bool) : Nat := if extended then 65535 else 4096

end NetworkPQC.BGP
