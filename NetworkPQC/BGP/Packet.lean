import NetworkPQC.BGP.Binding
import NetworkPQC.BGP.Capacity

/-!
# Reference serialization for length accounting

One UPDATE, no withdrawals, ORIGIN=IGP, a single next hop, MP_REACH_NLRI
and an extended-length BGPsec_PATH (optional, non-transitive, type 33).
The tail is supplied by the caller. This is not a parser or an implementation
of a BGP session. In particular no packet is ever transmitted.
-/

namespace NetworkPQC.BGP.Packet

open Octets Wire

def securePath (p : Path) : Bytes :=
  be 2 (pathBytes p) ++ p.flatMap hopBytes

def block (l : Lane) : Option (List (Segment Bytes)) → Bytes
  | none => []
  | some ss =>
    let b := suite l :: ss.flatMap sigBytes
    be 2 (2 + b.length) ++ b

def pathValue (u : Update Bytes) : Bytes :=
  securePath u.path ++ block .classical u.classical ++ block .pq u.pq

def reach (n : Prefix) (nh : Bytes) : Bytes :=
  let value := afiBytes n.afi ++ ([1, UInt8.ofNat nh.length] ++ nh) ++
    (0 :: UInt8.ofNat n.bits.length :: pack n.bits)
  [0x80, 14, UInt8.ofNat value.length] ++ value

def attributes (u : Update Bytes) (nh extra : Bytes) : Bytes :=
  let v := pathValue u
  [0x40, 1, 1, 0] ++ reach u.nlri nh ++ [0x90, 33] ++ be 2 v.length ++ v ++ extra

def serialize (u : Update Bytes) (nh extra : Bytes) : Bytes :=
  let attrs := attributes u nh extra
  List.replicate 16 0xff ++ be 2 (23 + attrs.length) ++ [2, 0, 0] ++
    be 2 attrs.length ++ attrs

def nextHopLength : AFI → Nat
  | .ipv4 => 4
  | .ipv6 => 16

theorem securePath_size (p : Path) : (securePath p).length = pathBytes p := by
  have h : (p.flatMap hopBytes).length = 6 * p.length := by
    induction p with
    | nil => simp
    | cons x xs ih => simp [ih, Nat.mul_succ, Nat.add_comm]
  simp only [securePath, pathBytes, List.length_append, length_be, h]

theorem block_size (l : Lane) (ss : Option (List (Segment Bytes))) :
    (block l ss).length = blockBytes List.length ss := by
  cases ss with
  | none => rfl
  | some ss =>
    have h : (ss.flatMap sigBytes).length = (ss.map (segmentBytes List.length)).sum := by
      induction ss with
      | nil => simp
      | cons x xs ih => simp only [List.flatMap_cons, List.length_append, length_sig, ih,
          List.map_cons, List.sum_cons, segmentBytes]
    simp only [block, List.length_append, length_be, List.length_cons, h, blockBytes]
    omega

theorem pathValue_size (u : Update Bytes) :
    (pathValue u).length = pathBytes u.path +
      blockBytes List.length u.classical + blockBytes List.length u.pq := by
  simp only [pathValue, List.length_append, securePath_size, block_size]

theorem reach_size (n : Prefix) (nh : Bytes) :
    (reach n nh).length = 9 + nh.length + (n.bits.length + 7) / 8 := by
  unfold reach
  cases n.afi <;> simp [afiBytes] <;> omega

theorem reach_field_fits {n : Prefix} (hn : n.wellFormed = true)
    {nh : Bytes} (h : nh.length = nextHopLength n.afi) :
    (reach n nh).length - 3 < 256 := by
  have := net_short hn
  rw [reach_size, h]
  cases n.afi <;> simp only [nextHopLength] <;> omega

theorem serialized_size {PK : Type} (c : Crypto PK Bytes)
    (raw : ∀ l, c.size l = List.length)
    (u : Update Bytes) {nh extra : Bytes}
    (h : nh.length = nextHopLength u.nlri.afi) (he : extra.length = u.extraBytes) :
    (serialize u nh extra).length = u.bytes c := by
  simp only [serialize, attributes, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil, length_be, reach_size, pathValue_size, h, he,
    Update.bytes, raw, overhead]
  cases u.nlri.afi <;> simp only [nextHopLength] <;> omega

/-- The length checked by the protected gate is the length of the serialized
bytes. The UPDATE, attributes and BGPsec_PATH value fit two-octet fields. -/
theorem accepted_fits {PK : Type} {c : Crypto PK Bytes} (raw : ∀ l, c.size l = List.length)
    {p : Phase} {db : Snapshot PK} {s : Session} {u : Update Bytes}
    (ha : admit c p db s u = true) {nh extra : Bytes}
    (h : nh.length = nextHopLength u.nlri.afi) (he : extra.length = u.extraBytes) :
    (serialize u nh extra).length ≤ limit s.extended ∧
    (attributes u nh extra).length ≤ 65535 ∧ (pathValue u).length ≤ 65535 ∧
    (reach u.nlri nh).length - 3 < 256 := by
  have hs := serialized_size c raw u h he
  obtain ⟨ht, wf, -⟩ := admit_iff.mp ha
  have hb := Nat.le_trans ht (limit_le _)
  have hv := reach_field_fits wf.net h
  refine ⟨by rwa [hs], ?_, ?_, hv⟩
  · simp only [serialize, List.length_append, List.length_replicate,
      List.length_cons, List.length_nil, length_be] at hs
    omega
  · rw [pathValue_size]
    simp only [Update.bytes, raw] at hb
    omega

end NetworkPQC.BGP.Packet
