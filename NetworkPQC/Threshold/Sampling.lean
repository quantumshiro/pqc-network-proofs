module

public import NetworkPQC.Threshold.Adoption
public import NetworkPQC.Threshold.Counting

@[expose] public section

/-!
# Exact counts under one explicitly chosen random placement model

All tuples I, A, S, E with the prescribed sizes, S ⊆ A ⊆ I ⊆ U and
E ⊆ I have equal weight. A is the union of users, not a list of events.
We ask whether every member of P signs and every member of R enforces.
The two roles share an inventory, so multiplying marginal coverage
probabilities need not be correct.
-/

namespace NetworkPQC.Adoption.Sampling

open Finset Threshold.Topology

variable {V : Type} [DecidableEq V] {U P R : Finset V}

/-- Raw finite count, suitable for independent checks on small instances.
The product counts choices of S and E for fixed I and A. -/
def tally (U P R : Finset V) (x : Counts) : ℕ :=
  ∑ I ∈ U.powersetCard x.installed, ∑ A ∈ I.powersetCard x.users,
    ((A.powersetCard x.signers).filter (P ⊆ ·)).card *
    ((I.powersetCard x.required).filter (R ⊆ ·)).card

/-- `both` is |P ∪ R|, not the sum of the two role counts. -/
def hits (n p r both : ℕ) (x : Counts) : ℕ :=
  coveringCount n both x.installed *
    (coveringCount x.installed p x.users *
      (coveringCount x.users p x.signers * coveringCount x.installed r x.required))

def total (n : ℕ) (x : Counts) : ℕ :=
  n.choose x.installed * (x.installed.choose x.users *
    (x.users.choose x.signers * x.installed.choose x.required))

theorem miss (missing : ¬ P ⊆ U) (m : ℕ) :
    ((U.powersetCard m).filter (P ⊆ ·)).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro A ha
  obtain ⟨mem, sub⟩ := mem_filter.mp ha
  exact missing (Subset.trans sub (mem_powersetCard.mp mem).1)

theorem layer {m c : ℕ} (sub : P ⊆ U) (f : Finset V → ℕ)
    (skip : ∀ A ⊆ U, ¬ P ⊆ A → f A = 0)
    (includeAll : ∀ A ⊆ U, A.card = m → P ⊆ A → f A = c) :
    ∑ A ∈ U.powersetCard m, f A = coveringCount U.card P.card m * c := by
  rw [← count_containing sub, ← sum_filter_of_ne (p := (P ⊆ ·))]
  · apply sum_const_nat
    intro A h
    obtain ⟨mem,cover⟩ := mem_filter.mp h
    obtain ⟨au,size⟩ := mem_powersetCard.mp mem
    exact includeAll A au size cover
  · intro A h nz
    by_contra bad
    exact nz (skip A (mem_powersetCard.mp h).1 bad)

theorem tally_eq (p : P ⊆ U) (r : R ⊆ U) (x : Counts) :
    tally U P R x = hits U.card P.card R.card (P ∪ R).card x := by
  unfold tally hits
  apply layer (union_subset p r)
  · intro I _ incomplete
    apply sum_eq_zero
    intro A h
    by_cases ok : R ⊆ I
    · have missing : ¬ P ⊆ A := fun pa => incomplete
        (union_subset (Subset.trans pa (mem_powersetCard.mp h).1) ok)
      rw [miss missing, Nat.zero_mul]
    · rw [miss ok, Nat.mul_zero]
  · intro I _ size cover
    obtain ⟨pi,ri⟩ := union_subset_iff.mp cover
    rw [← size]
    apply layer pi
    · intro A _ missing
      rw [miss missing, Nat.zero_mul]
    · intro A _ ha pa
      rw [count_containing pa, count_containing ri, ha]

theorem tally_total (U : Finset V) (x : Counts) :
    tally U ∅ ∅ x = total U.card x := by
  rw [tally_eq (empty_subset U) (empty_subset U)]
  simp [hits, total, coveringCount]

/-- This formula has a strictly positive denominator for every realizable
inventory, including zero participation. -/
theorem total_pos {x : Counts} {n : ℕ} (ok : x.Possible n) : 0 < total n x := by
  obtain ⟨sa,ai,ei,iu⟩ := ok
  exact Nat.mul_pos (Nat.choose_pos iu) (Nat.mul_pos (Nat.choose_pos ai)
    (Nat.mul_pos (Nat.choose_pos sa) (Nat.choose_pos ei)))

/-- The users-only count cancels when the number of actual signers is
known. Clearing the denominator avoids any division or rounding. -/
theorem users_cancel (n p r both : ℕ) (x : Counts) :
    hits n p r both x * n.choose both * x.installed.choose p * x.installed.choose r =
      total n x * x.installed.choose both * x.signers.choose p * x.required.choose r := by
  have inventory := coverage_ratio n both x.installed
  have outer := coverage_ratio x.installed p x.users
  have inner := coverage_ratio x.users p x.signers
  have receivers := coverage_ratio x.installed r x.required
  unfold hits total
  calc
    _ = (coveringCount n both x.installed * n.choose both) *
        (coveringCount x.installed p x.users * x.installed.choose p) *
        coveringCount x.users p x.signers *
        (coveringCount x.installed r x.required * x.installed.choose r) := by ac_rfl
    _ = n.choose x.installed * x.installed.choose both * x.installed.choose x.users *
        (coveringCount x.users p x.signers * x.users.choose p) *
        (x.installed.choose x.required * x.required.choose r) := by
      rw [inventory, outer, receivers]
      ac_rfl
    _ = _ := by rw [inner]; ac_rfl

end NetworkPQC.Adoption.Sampling
