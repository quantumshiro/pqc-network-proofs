module

public import NetworkPQC.IKEv2.Main

@[expose] public section

/-!
# An exact IKEv2 UDP fragmentation budget

One encrypted payload, no unencrypted payloads, AES-GCM with an 8-byte IV,
16-byte tag, no optional padding and one Pad Length octet. SK and SKF cost
4 and 8 bytes respectively in addition to the 28-byte IKE header.
The unit of a layout is the **inner plaintext** carried by each datagram.
We model byte counts for an ordered, complete partition, not receipt.
-/

namespace NetworkPQC.IKEv2.Algorithms

def sk : Nat := 28 + 4 + 8 + 16 + 1
def skf : Nat := 28 + 8 + 8 + 16 + 1

/-- One direction. Subtract IP, UDP, any non-ESP marker and other
encapsulation from the path ceiling before supplying `ikeBytes`.
The receiver budgets apply separately to each protected message. -/
structure Path where
  ikeBytes : Nat
  maxFragments : Nat
  maxInner : Nat
  deriving Repr, DecidableEq

namespace Path

/-- Ordinary UDP only. The caller supplies any tighter transport bound. -/
def budget (p : Path) : Nat := min p.ikeBytes (65535 - 8)

/-- A conservative profile that can also encode the original SK length. -/
def innerLimit (p : Path) : Nat := min p.maxInner (65535 - (sk - 28))

def plain (p : Path) := p.budget - sk
def chunk (p : Path) := p.budget - skf

/-- `both` records the two notifications in IKE_SA_INIT. -/
def slots (p : Path) (both : Bool) :=
  if both then min p.maxFragments 65535 else 0

def capacity (p : Path) (both : Bool) :=
  min p.innerLimit (max p.plain (p.slots both * p.chunk))

def Fits (p : Path) (both : Bool) (n : Nat) : Prop :=
  0 < n ∧ n ≤ p.capacity both

instance (p : Path) (both : Bool) (n : Nat) : Decidable (p.Fits both n) := by
  unfold Fits
  infer_instance

/-- An SK datagram, or a complete ordered sequence of at least two SKF
datagrams. Using fragments when a single SK fits is allowed here. -/
def Layout (p : Path) (both : Bool) (n : Nat) (xs : List Nat) : Prop :=
  0 < n ∧ n ≤ p.innerLimit ∧
    ((xs = [n] ∧ sk + n ≤ p.budget) ∨
      (both = true ∧ 2 ≤ xs.length ∧ xs.length ≤ p.maxFragments ∧
        xs.length ≤ 65535 ∧ xs.sum = n ∧ ∀ x ∈ xs, 0 < x ∧ skf + x ≤ p.budget))

variable {p : Path} {n : Nat} {both : Bool} {xs : List Nat}

private theorem sum_bound {c : Nat} (h : ∀ x ∈ xs, x ≤ c) :
    xs.sum ≤ xs.length * c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have tail := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have head := h x List.mem_cons_self
    rw [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem sum_copies (k c : Nat) : (List.replicate k c).sum = k * c := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.sum_cons, ih, Nat.succ_mul, Nat.add_comm]

theorem Layout.fits (h : p.Layout both n xs) : p.Fits both n := by
  obtain ⟨pos, inner, single | ⟨rfl, _, bound, field, total, limits⟩⟩ := h
  · refine ⟨pos, Nat.le_min.mpr ⟨inner, Nat.le_trans ?_ (Nat.le_max_left _ _)⟩⟩
    unfold plain
    omega
  · have sum : xs.sum ≤ xs.length * p.chunk := sum_bound (by
      intro x mem
      have hx := limits x mem
      unfold chunk
      omega)
    have count : xs.length ≤ p.slots true := Nat.le_min.mpr ⟨bound,field⟩
    exact ⟨pos, Nat.le_min.mpr ⟨inner, Nat.le_trans (total ▸ sum)
      (Nat.le_trans (Nat.mul_le_mul_right _ count) (Nat.le_max_right _ _))⟩⟩

/-- Quotient and remainder for `n - 1` leave a positive final chunk,
including when the message size is an exact multiple of the capacity. -/
def partition (p : Path) (n : Nat) : List Nat :=
  if n ≤ p.plain then [n] else
    List.replicate ((n - 1) / p.chunk) p.chunk ++ [(n - 1) % p.chunk + 1]

theorem Fits.partition (h : p.Fits both n) : p.Layout both n (p.partition n) := by
  obtain ⟨pos, bound⟩ := h
  obtain ⟨inner, space⟩ := Nat.le_min.mp bound
  refine ⟨pos, inner, ?_⟩
  by_cases single : n ≤ p.plain
  · left
    rw [Path.partition, ite_eq_left single]
    refine ⟨rfl, ?_⟩
    unfold plain at single
    omega
  have bytes : n ≤ p.slots both * p.chunk := by omega
  have usable : both = true := by
    cases both
    · simp [slots] at bytes
      omega
    · rfl
  have chunkPos : 0 < p.chunk := by
    apply Nat.pos_of_ne_zero; intro bad
    simp [bad] at bytes
    omega
  have two : 1 ≤ (n - 1) / p.chunk := by
    have small : p.chunk ≤ p.plain := by unfold chunk plain sk skf; omega
    have one : ¬(n - 1) / p.chunk < 1 := by
      rw [Nat.div_lt_iff_lt_mul chunkPos, Nat.one_mul]
      omega
    omega
  have count : (n - 1) / p.chunk < p.slots both :=
    (Nat.div_lt_iff_lt_mul chunkPos).mpr (by omega)
  rw [slots, ite_eq_left usable] at count
  right
  rw [Path.partition, ite_eq_right single, List.length_append, List.length_replicate]
  refine ⟨usable, ?_, ?_, ?_, ?_, ?_⟩
  · simp; omega
  · simp; omega
  · simp; omega
  · rw [List.sum_append, sum_copies, List.sum_cons, List.sum_nil, Nat.add_zero]
    have eq := Nat.div_add_mod' (n - 1) p.chunk
    omega
  · intro x mem
    have rem := Nat.mod_lt (n - 1) chunkPos
    simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at mem
    unfold chunk at *
    omega

/-- The arithmetic bound is exact over all legal partitions. -/
theorem fits_iff : p.Fits both n ↔ ∃ xs, p.Layout both n xs :=
  ⟨fun h => ⟨_, h.partition⟩, fun ⟨_, h⟩ => h.fits⟩

/-- The greedy partition is optimal, even allowing nonuniform chunks. -/
theorem Layout.minimal (h : p.Layout both n xs) : (p.partition n).length ≤ xs.length := by
  obtain ⟨pos, _, ⟨rfl, small⟩ | ⟨_, two, _, _, total, limits⟩⟩ := h
  · have single : n ≤ p.plain := by unfold plain; omega
    simp [partition, single]
  by_cases single : n ≤ p.plain
  · simp [partition, single]; omega
  have bytes : n ≤ xs.length * p.chunk := by
    rw [← total]
    apply sum_bound
    intro x mem
    have hx := limits x mem
    unfold chunk
    omega
  have chunkPos : 0 < p.chunk := by
    apply Nat.pos_of_ne_zero; intro bad
    simp [bad] at bytes
    omega
  have count : (n - 1) / p.chunk < xs.length :=
    (Nat.div_lt_iff_lt_mul chunkPos).mpr (by omega)
  simp [partition, single]
  omega

/-- Length of the greedy partition, computed without allocating it.
Check feasibility before interpreting this value as a packet count. -/
def count (p : Path) (n : Nat) : Nat :=
  if n ≤ p.plain then 1 else (n - 1) / p.chunk + 1

theorem count_eq : p.count n = (p.partition n).length := by
  by_cases single : n ≤ p.plain <;> simp [count, partition, single]

/-- A count is returned only for feasible messages. -/
def packets (p : Path) (both : Bool) (n : Nat) : Option Nat :=
  if p.Fits both n then some (p.count n) else none

theorem packets_iff {k : Nat} : p.packets both n = some k ↔
    (∃ xs, p.Layout both n xs ∧ xs.length = k) ∧
      ∀ xs, p.Layout both n xs → k ≤ xs.length := by
  rw [packets, count_eq]
  constructor
  · intro ok
    split at ok
    · rename_i fit
      cases ok
      exact ⟨⟨_, fit.partition, rfl⟩, fun _ h => h.minimal⟩
    · contradiction
  · rintro ⟨⟨xs, ok, rfl⟩, lower⟩
    rw [ite_eq_left ok.fits, Nat.le_antisymm ok.minimal (lower _ ok.fits.partition)]

/-- Invert the budget. A zero fragment allowance still permits SK.
For positive bodies, the required SKF payload space is ceil(n / slots). -/
def threshold (p : Path) (both : Bool) (n : Nat) : Nat :=
  if p.slots both = 0 then sk + n
  else min (sk + n) (skf + ((n - 1) / p.slots both + 1))

theorem threshold_iff (pos : 0 < n) : p.Fits both n ↔
    n ≤ p.innerLimit ∧ p.threshold both n ≤ p.budget := by
  unfold Fits capacity threshold
  rw [Nat.le_min]
  by_cases zero : p.slots both = 0
  · rw [ite_eq_left zero, zero, Nat.zero_mul]
    unfold plain
    omega
  rw [ite_eq_right zero, Nat.mul_comm]
  have more : n ≤ p.chunk * p.slots both ↔ (n - 1) / p.slots both < p.chunk := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero zero)]
    omega
  generalize (n - 1) / p.slots both = q at *
  unfold plain chunk at *
  omega

end Path
end NetworkPQC.IKEv2.Algorithms
