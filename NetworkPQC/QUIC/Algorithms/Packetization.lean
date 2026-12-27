module

public import NetworkPQC.QUIC.Main

@[expose] public section

/-!
# QUIC datagram sizes and the inverse TLS byte budget

One datagram carries one packet at one encryption level. A fixed number of
bytes per datagram is reserved for transport framing and protection. The
chosen policy fills each datagram up to its limit and pads the last to
the applicable floor. This policy minimizes the count. Padding can make
other layouts with the same packet count use fewer bytes.
-/

namespace NetworkPQC.QUIC.Algorithms

structure Layout where
  usable : ℕ
  overhead : ℕ
  positive : 0 < usable
  supports : 1200 ≤ usable + overhead
  deriving Repr

namespace Layout

variable (d : Layout)

def limit := d.usable + d.overhead

theorem minimum : 1200 ≤ d.limit := d.supports

theorem pos : 0 < d.limit := Nat.lt_of_lt_of_le (by decide : 0 < 1200) d.minimum

/-- For a nonempty message, leave between 1 and usable bytes for
the final packet. Exact multiples do not cause an extra datagram. -/
def pack (floor : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => List.replicate (n / d.usable) d.limit ++
      [max floor (d.overhead + n % d.usable + 1)]

def wire (floor n : ℕ) := (d.pack floor n).sum

theorem wire_succ (floor n : ℕ) :
    d.wire floor (n+1) = n / d.usable * d.limit +
      max floor (d.overhead + n % d.usable + 1) := by
  simp [wire,pack,List.sum_replicate]

theorem count_iff (floor n k : ℕ) :
    (d.pack floor n).length ≤ k ↔ n ≤ k * d.usable := by
  cases n with
  | zero => simp [pack]
  | succ n =>
    simp only [pack,List.length_append,List.length_replicate,List.length_singleton]
    exact Nat.div_lt_iff_lt_mul d.positive

/-- Exact payload capacity under this packing policy. The residue can
carry a partial datagram only if it pays for both the floor and overhead. -/
def room (floor budget : ℕ) :=
  budget / d.limit * d.usable +
    if floor ≤ budget % d.limit then budget % d.limit - d.overhead else 0

theorem wire_le_iff {floor : ℕ} (ok : floor ≤ d.limit) (n budget : ℕ) :
    d.wire floor n ≤ budget ↔ n ≤ d.room floor budget := by
  cases n with
  | zero => simp [wire,pack]
  | succ n =>
    rw [wire_succ,room]
    have h := Nat.div_add_mod' n d.usable
    have r := Nat.mod_lt n d.positive
    have b := Nat.div_add_mod' budget d.limit
    have s := Nat.mod_lt budget d.pos
    have eq : d.limit = d.usable + d.overhead := rfl
    rcases Nat.lt_trichotomy (n / d.usable) (budget / d.limit) with less | same | more
    · have x := Nat.mul_le_mul_right d.limit (Nat.succ_le_of_lt less)
      have y := Nat.mul_le_mul_right d.usable (Nat.succ_le_of_lt less)
      rw [Nat.succ_mul] at x y
      omega
    · rw [same] at h ⊢
      split <;> omega
    · have x := Nat.mul_le_mul_right d.limit (Nat.succ_le_of_lt more)
      have y := Nat.mul_le_mul_right d.usable (Nat.succ_le_of_lt more)
      rw [Nat.succ_mul] at x y
      split <;> omega

theorem wire_mono {floor n m : ℕ} (ok : floor ≤ d.limit) (le : n ≤ m) :
    d.wire floor n ≤ d.wire floor m :=
  (d.wire_le_iff ok _ _).mpr (Nat.le_trans le ((d.wire_le_iff ok _ _).mp (Nat.le_refl _)))

/-- This threshold includes free space already paid for by padding. -/
theorem grows_iff {floor : ℕ} (ok : floor ≤ d.limit) (n m : ℕ) :
    d.wire floor n < d.wire floor m ↔ d.room floor (d.wire floor n) < m := by
  rw [← Nat.not_le, d.wire_le_iff ok, Nat.not_le]

end Layout

end NetworkPQC.QUIC.Algorithms
