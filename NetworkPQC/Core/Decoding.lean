import NetworkPQC.Core.Octets

/-!
# Decoding fixed fields and lists

Readers here are total candidate decoders. A protocol must check length
and canonical re-encoding before accepting an input. The lemmas prove
round trips on the encoder's domain with arbitrary following bytes.
-/

namespace NetworkPQC.Octets

def littleValue : Bytes → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * littleValue bs

def integer (bs : Bytes) : Nat := littleValue bs.reverse

theorem be_succ (k v : Nat) : be (k+1) v = be k (v / 256) ++ [UInt8.ofNat v] := by
  unfold be
  exact List.reverse_cons

theorem integer_be {k v : Nat} (small : v < 256 ^ k) : integer (be k v) = v := by
  induction k generalizing v with
  | zero =>
    change 0 = v
    simp at small
    omega
  | succ k ih =>
    rw [Nat.pow_succ] at small
    have h := ih ((Nat.div_lt_iff_lt_mul (by decide : 0 < 256)).mpr small)
    unfold integer at h ⊢
    rw [be_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      littleValue, h, UInt8.toNat_ofNat']
    exact Nat.mod_add_div v 256

def binary : Nat → Nat → List Bool
  | 0, _ => []
  | k+1, x =>
    if x < 2^k then false :: binary k x else true :: binary k (x - 2^k)

@[simp] theorem binary_value (bs : List Bool) : binary bs.length (value bs) = bs := by
  induction bs with
  | nil => rfl
  | cons x xs ih =>
    cases x
    · simp only [value, List.length_cons, binary, ite_eq_left (value_lt xs), ih]
    · have no : ¬2^xs.length + value xs < 2^xs.length := by omega
      simp only [value, List.length_cons, binary, ite_eq_right no,
        Nat.add_sub_cancel_left, ih]

def unpack (count : Nat) (bs : Bytes) : List Bool :=
  (binary (8 * bs.length) (integer bs)).take count

theorem unpack_pack (xs : List Bool) : unpack xs.length (pack xs) = xs := by
  have len : (pack xs).length = octets xs := length_pack xs
  rw [unpack, len, ← pad_length, pack, integer_be (pad_lt xs), binary_value,
    pad, List.take_left]

abbrev Reader (α : Type) := Bytes → α × Bytes

def field (k : Nat) : Reader Bytes := fun bs => (bs.take k, bs.drop k)

def number (k : Nat) : Reader Nat := fun bs => (integer (bs.take k), bs.drop k)

theorem field_append {x : Bytes} {k : Nat} (he : x.length = k) (tail : Bytes) :
    field k (x ++ tail) = (x, tail) := by
  simp only [field, List.take_left' he, List.drop_left' he]

theorem number_append {x k : Nat} (small : x < 256^k) (tail : Bytes) :
    number k (be k x ++ tail) = (x, tail) := by
  simp only [number, List.take_left' (length_be _ _), List.drop_left' (length_be _ _),
    integer_be small]

def many {α : Type} (read : Reader α) : Nat → Bytes → List α → List α × Bytes
  | 0, bs, acc => (acc.reverse, bs)
  | count+1, bs, acc =>
    let next := read bs
    many read count next.2 (next.1 :: acc)

theorem many_flatMap {α : Type} (read : Reader α) (encode : α → Bytes)
    (xs : List α) (ok : ∀ x ∈ xs, ∀ tail, read (encode x ++ tail) = (x, tail))
    (tail : Bytes) (acc : List α) :
    many read xs.length (xs.flatMap encode ++ tail) acc = (acc.reverse ++ xs, tail) := by
  induction xs generalizing acc with
  | nil => simp [many]
  | cons x xs ih =>
    obtain ⟨here, rest⟩ := List.forall_mem_cons.mp ok
    simp only [List.flatMap_cons, List.append_assoc, List.length_cons, many, here, ih rest,
      List.reverse_cons, List.singleton_append]

end NetworkPQC.Octets
