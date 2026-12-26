import NetworkPQC.Core.Decoding
import NetworkPQC.BGP.Packet

/-!
# Inverse of the canonical BGPsec_PATH serialization

The path count is computed from the two-octet Secure_Path length.
Block lengths, suite order and all remaining fields are checked against
the entire canonical encoding before the outer reader returns success.
-/

namespace NetworkPQC.BGP.Packet

open Octets Wire

def readHop : Reader Hop := fun bs =>
  let asn := number 4 (bs.drop 2)
  (⟨asn.1, (bs.headD 0).toNat, (bs.tail.headD 0).toNat⟩, asn.2)

theorem readHop_ok (h : Hop) (ok : h.ok = true) (tail : Bytes) :
    readHop (hopBytes h ++ tail) = (h, tail) := by
  simp only [Hop.ok, validAS, Bool.and_eq_true, decide_eq_true_eq] at ok
  have small : h.asn < 256^4 := ok.1.1.2
  have count : h.count < 2^8 := by have := ok.1.2.2; omega
  have flags : h.flags < 2^8 := by rw [ok.2]; decide
  unfold readHop hopBytes
  simp only [List.cons_append, List.drop_succ_cons, List.drop_zero, List.headD_cons,
    List.tail_cons, number_append small, UInt8.toNat_ofNat', Nat.mod_eq_of_lt count,
    Nat.mod_eq_of_lt flags]

def readSegment : Reader (Segment Bytes) := fun bs =>
  let key := number 20 bs
  let len := number 2 key.2
  let sig := field len.1 len.2
  (⟨BitVec.ofNat 160 key.1, sig.1⟩, sig.2)

theorem readSegment_ok (s : Segment Bytes) (small : s.sig.length ≤ 65535) (tail : Bytes) :
    readSegment (sigBytes s ++ tail) = (s, tail) := by
  have hk : s.ski.toNat < 256 ^ 20 := s.ski.isLt
  have hs : s.sig.length < 256 ^ 2 := by omega
  unfold readSegment sigBytes
  simp only [List.append_assoc, number_append hk, number_append hs,
    field_append (x := s.sig) rfl, BitVec.ofNat_toNat, BitVec.setWidth_eq]

def readSecure : Reader Path := fun bs =>
  let len := number 2 bs
  many readHop ((len.1 - 2) / 6) len.2 []

theorem readSecure_ok (p : Path) (ok : p.all Hop.ok = true)
    (small : pathBytes p ≤ 65535) (tail : Bytes) :
    readSecure (securePath p ++ tail) = (p, tail) := by
  have hk : pathBytes p < 256^2 := by omega
  have cnt : (pathBytes p - 2) / 6 = p.length := by unfold pathBytes; omega
  have parsed := many_flatMap readHop hopBytes p
    (fun x h => readHop_ok x (List.all_eq_true.mp ok x h)) tail []
  simp only [readSecure, securePath, List.append_assoc, number_append hk, cnt,
    parsed, List.reverse_nil, List.nil_append]

def readBlock (l : Lane) (hops : Nat) : Reader (Option (List (Segment Bytes))) := fun bs =>
  if (bs.drop 2).head? = some (suite l) then
    let segs := many readSegment hops (bs.drop 3) []
    (some segs.1, segs.2)
  else (none, bs)

theorem readBlock_present (l : Lane) (hops : Nat) (ss : List (Segment Bytes))
    (len : ss.length = hops) (small : ∀ x ∈ ss, x.sig.length ≤ 65535) (tail : Bytes) :
    readBlock l hops (block l (some ss) ++ tail) = (some ss, tail) := by
  have parsed := many_flatMap readSegment sigBytes ss
    (fun x h => readSegment_ok x (small x h)) tail []
  subst hops
  let k := 2 + (suite l :: ss.flatMap sigBytes).length
  change readBlock l _ ((be 2 k ++ (suite l :: ss.flatMap sigBytes)) ++ tail) = _
  rw [List.append_assoc, readBlock]
  have first : ((be 2 k ++ ((suite l :: ss.flatMap sigBytes) ++ tail)).drop 2).head? =
      some (suite l) := by rw [List.drop_left' (length_be ..)]; rfl
  rw [ite_eq_left first, show 3 = 2 + 1 by rfl, ← List.drop_drop,
      List.drop_left' (length_be ..)]
  simp [parsed]

theorem readBlock_absent (l : Lane) (hops : Nat) (tail : Bytes)
    (absent : (tail.drop 2).head? ≠ some (suite l)) :
    readBlock l hops tail = (none, tail) := by rw [readBlock, ite_eq_right absent]

theorem pq_not_classical (pq : Option (List (Segment Bytes))) :
    ((block .pq pq).drop 2).head? ≠ some (suite .classical) := by
  cases pq with
  | none => decide
  | some ss =>
    simp only [block, List.drop_left' (length_be ..), List.head?_cons]
    decide

def readBlocks (hops : Nat) (bs : Bytes) :=
  let old := readBlock .classical hops bs
  let pq := readBlock .pq hops old.2
  (old.1, pq.1)

variable {PK : Type} {c : Crypto PK Bytes} {u : Update Bytes} {db : Snapshot PK}
  {p : Phase} {s : Session}

theorem readBlocks_ok (raw : ∀ l, c.size l = List.length) (ha : admit c p db s u = true) :
    readBlocks u.path.length (block .classical u.classical ++ block .pq u.pq) =
      (u.classical, u.pq) := by
  have ok (l : Lane) (ss : List (Segment Bytes)) (he : u.block l = some ss) (tail : Bytes) :
      readBlock l u.path.length (block l (some ss) ++ tail) = (some ss, tail) := by
    have align := (admit_iff.mp ha).2.1.blocks l
    rw [he, aligned, Bool.and_eq_true] at align
    apply readBlock_present _ _ _ (of_decide_eq_true align.1)
    intro x mem
    simpa only [raw] using ((fields_fit ha).2.2 l).2 ss he x mem
  have second : readBlock .pq u.path.length (block .pq u.pq) = (u.pq, []) := by
    cases he : u.pq with
    | none => rfl
    | some ss => simpa using ok .pq ss he []
  unfold readBlocks
  cases he : u.classical with
  | none =>
    rw [block, List.nil_append, readBlock_absent _ _ _ (pq_not_classical _)]
    simp only [second]
  | some ss =>
    rw [ok .classical ss he]
    simp only [second]

theorem readPath_ok (raw : ∀ l, c.size l = List.length) (ha : admit c p db s u = true) :
    let secure := readSecure (pathValue u)
    secure.1 = u.path ∧ readBlocks secure.1.length secure.2 = (u.classical, u.pq) := by
  simp only [pathValue, List.append_assoc,
    readSecure_ok _ (admit_iff.mp ha).2.1.hops (fields_fit ha).2.1,
    readBlocks_ok raw ha, and_self]

end NetworkPQC.BGP.Packet
