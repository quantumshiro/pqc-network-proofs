import NetworkPQC.BGP.PathReader

/-!
# A byte-to-safety theorem for the restricted UPDATE profile

This reader accepts exactly the canonical, admitted one-prefix messages
with ORIGIN=IGP, a single next hop, and no extra attributes. It is
deliberately stricter than a general BGP implementation. Candidate decoding
is total. The final byte comparison validates all skipped fields, including
the lengths, flags, suite ordering and unused trailing bits.
-/

namespace NetworkPQC.BGP.Packet

open Octets Wire

structure Frame where
  update : Update Bytes
  nextHop : Bytes
  deriving DecidableEq, Repr

def Frame.bytes (f : Frame) := serialize f.update f.nextHop []

def readReach : Reader (Prefix × Bytes)
  | _ :: _ :: _ :: _ :: af :: _ :: len :: rest =>
    let nh := field len.toNat rest
    let bits := (nh.2.tail.headD 0).toNat
    let packed := field ((bits + 7) / 8) (nh.2.drop 2)
    let net : Prefix := ⟨if af = 1 then .ipv4 else .ipv6, unpack bits packed.1⟩
    ((net, nh.1), packed.2)
  | _ => ((⟨.ipv4, []⟩, []), [])

theorem readReach_ok {n : Prefix} (hn : n.wellFormed = true) {nh : Bytes}
    (size : nh.length = nextHopLength n.afi) (tail : Bytes) :
    readReach (reach n nh ++ tail) = ((n, nh), tail) := by
  have netSmall : n.bits.length < 2^8 := by have := net_short hn; omega
  have nhSmall : nh.length < 2^8 := by rw [size]; cases n.afi <;> decide
  cases n with
  | mk f bits =>
    change bits.length < 2^8 at netSmall
    cases f <;>
      simp only [reach, afiBytes, List.append_assoc, List.cons_append, List.nil_append,
        readReach, UInt8.toNat_ofNat', Nat.mod_eq_of_lt nhSmall,
        field_append (x := nh) rfl, List.tail_cons, List.headD_cons,
        Nat.mod_eq_of_lt netSmall, List.drop_succ_cons, List.drop_zero,
        field_append (length_pack bits), unpack_pack] <;> rfl

/-- Decode enough to re-encode a candidate. Never use 'candidate'
in isolation as an admission or parsing decision. -/
def candidate (bs : Bytes) : Frame :=
  let net := readReach (bs.drop 27)
  let path := readSecure (net.2.drop 4)
  let lanes := readBlocks path.1.length path.2
  ⟨⟨net.1.1, path.1, lanes.1, lanes.2, false, 0⟩, net.1.2⟩

variable {PK : Type} {c : Crypto PK Bytes} {u : Update Bytes} {db : Snapshot PK}
  {p : Phase} {s : Session} {nh bs : Bytes}

theorem readHeaders_ok (hn : u.nlri.wellFormed = true)
    (size : nh.length = nextHopLength u.nlri.afi) :
    let net := readReach ((serialize u nh []).drop 27)
    net.1 = (u.nlri, nh) ∧ net.2.drop 4 = pathValue u := by
  let attrs := attributes u nh []
  let header : Bytes := List.replicate 16 0xff ++ be 2 (23 + attrs.length) ++
    [2,0,0] ++ be 2 attrs.length ++ [0x40,1,1,0]
  let hdr : Bytes := [0x90,33] ++ be 2 (pathValue u).length
  have size1 : header.length = 27 := by simp [header]
  have size2 : hdr.length = 4 := by simp [hdr]
  have split : serialize u nh [] = header ++ (reach u.nlri nh ++ (hdr ++ pathValue u)) := by
    simp only [serialize, header, hdr, attrs, attributes, List.append_assoc, List.append_nil]
  simp only [split, List.drop_left' size1, readReach_ok hn size, List.drop_left' size2, and_self]

theorem candidate_ok (raw : ∀ l, c.size l = List.length) (ha : admit c p db s u = true)
    (size : nh.length = nextHopLength u.nlri.afi) (extra : u.extraBytes = 0) :
    candidate (serialize u nh []) = ⟨u, nh⟩ := by
  have ok := (admit_iff.mp ha).2.1
  obtain ⟨net, head⟩ := readHeaders_ok ok.net size
  obtain ⟨path, lanes⟩ := readPath_ok raw ha
  unfold candidate
  simp only [net, head, lanes]
  simp only [path]
  have nas := ok.exclusive
  cases u
  simp_all only

/-- Check the receive limit *before* candidate construction. Reject if
any byte fails to match the canonical representation. -/
def receive (c : Crypto PK Bytes) (p : Phase) (db : Snapshot PK) (s : Session)
    (bs : Bytes) : Option Frame :=
  if bs.length ≤ limit s.extended then
    let f := candidate bs
    if f.nextHop.length = nextHopLength f.update.nlri.afi ∧ f.bytes = bs then
      if admit c p db s f.update then some f else none
    else none
  else none

theorem receive_iff (raw : ∀ l, c.size l = List.length) :
    receive c p db s bs = some ⟨u, nh⟩ ↔
      bs = serialize u nh [] ∧ nh.length = nextHopLength u.nlri.afi ∧
      u.extraBytes = 0 ∧ admit c p db s u = true := by
  constructor
  · intro success
    unfold receive at success
    split at success
    next =>
      dsimp only at success
      split at success
      next ok =>
        split at success
        next ha =>
          have eq := Option.some.inj success
          have he : (candidate bs).update.extraBytes = 0 := rfl
          rw [eq] at ok ha he
          exact ⟨ok.2.symm, ok.1, he, ha⟩
        next => contradiction
      next => contradiction
    next => contradiction
  · rintro ⟨rfl, size, extra, ha⟩
    have fit := (accepted_fits raw ha size (extra := []) extra.symm).1
    rw [receive, ite_eq_left fit, candidate_ok raw ha size extra]
    simp only [Frame.bytes, size, and_self, ite_true, ha]

theorem receive_safe {f : Frame} {w : World PK Bytes} {width : Nat}
    (raw : ∀ l, c.size l = List.length)
    (success : receive c p db s bs = some f) (post : p ≠ .legacy)
    (fixed : Fixed c .pq width) (trust : Faithful w .pq (db .pq))
    (disc : Disciplined w .pq) (record : LoggedBytes width w c db s f.update .pq) :
    bs = f.bytes ∧ bs.length ≤ limit s.extended ∧ Safe w s f.update := by
  obtain ⟨u, nh⟩ := f
  obtain ⟨eq, size, extra, ha⟩ := (receive_iff raw).mp success
  have fit := (accepted_fits raw ha size (extra := []) extra.symm).1
  exact ⟨eq, eq.symm ▸ fit, safe_from_octets ha post fixed trust disc record⟩

end NetworkPQC.BGP.Packet
