import Std

/-! Fixed-width big-endian fields and left-aligned bit strings. -/

namespace NetworkPQC.Octets

abbrev Bytes := List UInt8

private def little : Nat → Nat → Bytes
  | 0, _ => []
  | k + 1, v => UInt8.ofNat v :: little k (v / 256)

def be (k v : Nat) : Bytes := (little k v).reverse

@[simp] theorem length_be (k v : Nat) : (be k v).length = k := by
  simp only [be, List.length_reverse]
  induction k generalizing v with
  | zero => rfl
  | succ k ih => simp [little, ih]

theorem byte_inj {a b : Nat} (ha : a < 256) (hb : b < 256)
    (e : UInt8.ofNat a = UInt8.ofNat b) : a = b := by
  have h := congrArg UInt8.toNat e
  simp only [UInt8.toNat_ofNat'] at h
  omega

/-- Injectivity is always stated with explicit range hypotheses. -/
theorem be_inj {k a b : Nat} (ha : a < 256 ^ k) (hb : b < 256 ^ k)
    (e : be k a = be k b) : a = b := by
  simp only [be, List.reverse_inj] at e
  induction k generalizing a b with
  | zero => simp at ha hb; omega
  | succ k ih =>
    simp only [little, List.cons.injEq] at e
    have h := congrArg UInt8.toNat e.1
    simp only [UInt8.toNat_ofNat'] at h
    rw [Nat.pow_succ] at ha hb
    have he := ih ((Nat.div_lt_iff_lt_mul (by decide : 0 < 256)).mpr ha)
      ((Nat.div_lt_iff_lt_mul (by decide : 0 < 256)).mpr hb) e.2
    omega

def value : List Bool → Nat
  | [] => 0
  | false :: bs => value bs
  | true :: bs => 2 ^ bs.length + value bs

theorem value_lt (xs : List Bool) : value xs < 2 ^ xs.length := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    cases x <;> simp only [value, List.length_cons, Nat.pow_succ] <;> omega

theorem value_inj {xs ys : List Bool} (hlen : xs.length = ys.length)
    (he : value xs = value ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hx := value_lt xs
      have hy := value_lt ys
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hv : value xs = value ys ∧ x = y := by
        rw [hlen] at hx
        cases x <;> cases y <;> simp only [value, hlen] at he <;> simp <;> omega
      rw [hv.2, ih hlen hv.1]

def octets (xs : List Bool) : Nat := (xs.length + 7) / 8

def pad (xs : List Bool) : List Bool :=
  xs ++ List.replicate (8 * octets xs - xs.length) false

def pack (xs : List Bool) : Bytes := be (octets xs) (value (pad xs))

@[simp] theorem length_pack (xs : List Bool) : (pack xs).length = (xs.length + 7) / 8 := by
  simp [pack, octets]

theorem pad_length (xs : List Bool) : (pad xs).length = 8 * octets xs := by
  simp only [pad, List.length_append, List.length_replicate, octets]
  omega

theorem pad_lt (xs : List Bool) : value (pad xs) < 256 ^ octets xs := by
  have h := value_lt (pad xs)
  rw [pad_length, Nat.pow_mul] at h
  exact h

theorem pack_inj {xs ys : List Bool} (hlen : xs.length = ys.length)
    (he : pack xs = pack ys) : xs = ys := by
  have h : octets xs = octets ys := by simp [octets, hlen]
  have hx := pad_lt xs
  unfold pack at he
  rw [h] at he hx
  have hv := be_inj hx (pad_lt ys) he
  have heq := value_inj (by rw [pad_length, pad_length, h]) hv
  exact List.append_inj_left heq hlen

end NetworkPQC.Octets
