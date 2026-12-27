module

public import NetworkPQC.QUIC.Algorithms.Packetization

@[expose] public section

/-!
# Varying the distribution of CRYPTO data

Permit any datagram lengths with room for the fixed overhead and all
the bytes of this encryption level. Spare bytes can be padding. Keep
the minimum number of datagrams and derive both attainable extrema.
-/

namespace NetworkPQC.QUIC.Algorithms.Layout

private theorem bounded_sum {lo hi : ℕ} {xs : List ℕ}
    (valid : ∀ x ∈ xs, lo ≤ x ∧ x ≤ hi) :
    xs.length * lo ≤ xs.sum ∧ xs.sum ≤ xs.length * hi := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,hs⟩ := List.forall_mem_cons.mp valid
    have h := ih hs
    simp only [List.length_cons,List.sum_cons,Nat.succ_mul]
    omega

private theorem realize {lo hi : ℕ} (le : lo ≤ hi) (k b : ℕ)
    (l : k * lo ≤ b) (h : b ≤ k * hi) :
    ∃ xs : List ℕ, xs.length = k ∧ xs.sum = b ∧ ∀ x ∈ xs, lo ≤ x ∧ x ≤ hi := by
  induction k generalizing b with
  | zero =>
    simp only [Nat.zero_mul] at h
    exact ⟨[],rfl,by simp [show b = 0 by omega]⟩
  | succ k ih =>
    rw [Nat.succ_mul] at l h
    let x := min hi (b - k * lo)
    have span := Nat.mul_le_mul_left k le
    have bound : lo ≤ x ∧ x ≤ hi := by unfold x; omega
    obtain ⟨xs,len,total,range⟩ := ih (b-x) (by unfold x; omega) (by unfold x; omega)
    refine ⟨x :: xs,by simp [len],?_,List.forall_mem_cons.mpr ⟨bound,range⟩⟩
    rw [List.sum_cons,total]
    unfold x
    omega

variable (d : Layout)

/-- Size feasibility with a splittable byte stream and optional padding.
The model allows empty CRYPTO contributions in padded datagrams. -/
def Carries (floor n : ℕ) (xs : List ℕ) : Prop :=
  (∀ x ∈ xs, max floor d.overhead ≤ x ∧ x ≤ d.limit) ∧
    n + xs.length * d.overhead ≤ xs.sum

theorem pack_carries {floor : ℕ} (ok : floor ≤ d.limit) (n : ℕ) :
    d.Carries floor n (d.pack floor n) := by
  have eq : d.limit = d.usable + d.overhead := rfl
  cases n with
  | zero => simp [Carries,pack]
  | succ n =>
    have tail := Nat.mod_lt n d.positive
    constructor
    · intro p hp
      simp only [pack,List.mem_append,List.mem_replicate,List.mem_singleton] at hp
      rcases hp with ⟨_,rfl⟩ | rfl <;> omega
    · change _ ≤ d.wire floor (n+1)
      rw [wire_succ]
      have full : n / d.usable * d.limit =
          n / d.usable * d.usable + n / d.usable * d.overhead := Nat.mul_add _ _ _
      simp only [pack,List.length_append,List.length_replicate,List.length_singleton,
        Nat.succ_mul]
      have := Nat.div_add_mod' n d.usable
      omega

theorem count_minimal {floor n : ℕ} {xs : List ℕ} (h : d.Carries floor n xs) :
    (d.pack floor n).length ≤ xs.length := by
  have right := (bounded_sum h.1).2
  rw [limit,Nat.mul_add] at right
  exact (d.count_iff ..).mpr (by have := h.2; omega)

/-- Vary fragmentation and padding while preserving minimum datagram count. -/
def Minimal (floor n : ℕ) (xs : List ℕ) : Prop :=
  d.Carries floor n xs ∧ xs.length = (d.pack floor n).length

def low (floor n : ℕ) :=
  let k := (d.pack floor n).length
  max (k * floor) (n + k * d.overhead)

def high (floor n : ℕ) := (d.pack floor n).length * d.limit

variable {d} {floor n : ℕ} {xs : List ℕ}

theorem Minimal.bounds (a : d.Minimal floor n xs) :
    d.low floor n ≤ xs.sum ∧ xs.sum ≤ d.high floor n := by
  obtain ⟨⟨each,space⟩,len⟩ := a
  obtain ⟨l,u⟩ := bounded_sum each
  have h := Nat.mul_le_mul_left xs.length (Nat.le_max_left floor d.overhead)
  simp only [low,high,← len]
  omega

/-- The interval has no unattainable integer points. -/
theorem total_iff (ok : floor ≤ d.limit) (n b : ℕ) :
    (∃ xs, d.Minimal floor n xs ∧ xs.sum = b) ↔ d.low floor n ≤ b ∧ b ≤ d.high floor n := by
  constructor
  · rintro ⟨xs,h,rfl⟩
    exact h.bounds
  · rintro ⟨l,u⟩
    let k := (d.pack floor n).length
    have eq : d.limit = d.usable + d.overhead := rfl
    have lower : max (k * floor) (n + k * d.overhead) ≤ b := l
    have left : k * max floor d.overhead ≤ b := by
      rcases Nat.le_total floor d.overhead with a | a
      · rw [Nat.max_eq_right a]; omega
      · rw [Nat.max_eq_left a]; omega
    obtain ⟨xs,len,total,each⟩ := realize (by omega : max floor d.overhead ≤ d.limit) k b left u
    exact ⟨xs,⟨⟨each,by rw [len,total]; omega⟩,len⟩,total⟩

theorem low_le_high (ok : floor ≤ d.limit) (n : ℕ) : d.low floor n ≤ d.high floor n := by
  have h : d.Minimal floor n (d.pack floor n) := ⟨d.pack_carries ok n,rfl⟩
  exact Nat.le_trans h.bounds.1 h.bounds.2

theorem attain_low (ok : floor ≤ d.limit) (n : ℕ) :
    ∃ xs, d.Minimal floor n xs ∧ xs.sum = d.low floor n :=
  (total_iff ok n _).mpr ⟨Nat.le_refl _,low_le_high ok n⟩

theorem attain_high (ok : floor ≤ d.limit) (n : ℕ) :
    ∃ xs, d.Minimal floor n xs ∧ xs.sum = d.high floor n :=
  (total_iff ok n _).mpr ⟨low_le_high ok n,Nat.le_refl _⟩

end NetworkPQC.QUIC.Algorithms.Layout
