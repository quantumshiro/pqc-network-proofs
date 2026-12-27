module

public import NetworkPQC.TLS.Algorithms.Wire

@[expose] public section

/-!
# Record capacity for the two authentication messages

Model only application-independent handshake content, with no padding,
no other messages, a single encryption level and a 2^14 content limit.
Count plaintext fragments. This model does not run on top of QUIC.
-/

namespace NetworkPQC.TLS.Algorithms.Records

def pack : ℕ → List ℕ
  | 0 => []
  | n+1 => List.replicate (n / 16384) 16384 ++ [n % 16384 + 1]

def Carries (bytes : ℕ) (xs : List ℕ) : Prop :=
  xs.sum = bytes ∧ ∀ x ∈ xs, 0 < x ∧ x ≤ 16384

theorem carries_pack (n : ℕ) : Carries n (pack n) := by
  cases n with
  | zero => simp [Carries,pack]
  | succ n =>
    constructor
    · simp [pack,List.sum_replicate]
      have h := Nat.div_add_mod' n 16384
      omega
    · intro x mem
      simp only [pack,List.mem_append,List.mem_replicate,List.mem_singleton] at mem
      rcases mem with ⟨_,rfl⟩ | rfl <;> omega

theorem count_iff (n k : ℕ) : (pack n).length ≤ k ↔ n ≤ k * 16384 := by
  cases n with
  | zero => simp [pack]
  | succ n =>
    simp only [pack,List.length_append,List.length_replicate,List.length_singleton]
    exact Nat.div_lt_iff_lt_mul (by decide)

theorem minimal {n : ℕ} {xs : List ℕ} (h : Carries n xs) : (pack n).length ≤ xs.length := by
  rw [count_iff,← h.1]
  have each := h.2
  clear h
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨limit,tail⟩ := List.forall_mem_cons.mp each
    have rest := ih tail
    rw [List.sum_cons,List.length_cons]
    omega

theorem budget_iff (c : Chain) (k : ℕ) :
    (c.Encodable ∧ ∃ xs, Carries c.authBytes xs ∧ xs.length ≤ k) ↔
      c.fits (k * 16384) = true := by
  rw [Chain.fits_iff,← count_iff]
  exact and_congr Iff.rfl ⟨fun ⟨_,ok,size⟩ => Nat.le_trans (minimal ok) size,
    fun size => ⟨_,carries_pack _,size⟩⟩

end NetworkPQC.TLS.Algorithms.Records
