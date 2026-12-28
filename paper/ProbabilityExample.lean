import Comparisons
import Mathlib.Data.List.Permutation

/-!
# Six ASes, two order laws and correlated outages

The receiver (AS 6) is already covered by the policy inventory. This
supplement considers only the signer requirements of its one demand.
The deterministic loss budget applies to all signers. The separate
outage model puts mass only on losses among ASes 1 and 4.
-/

namespace Paper.ProbabilityExample

open Finset NetworkPQC.Adoption NetworkPQC.Threshold NetworkPQC.Threshold.Topology

set_option autoImplicit false

def base : Finset ℕ := {1,4}
def demand : List (List (List ℕ)) := [[[1,2],[1,3],[4]]]

private theorem covered_iff (D : Finset ℕ) :
    (∀ F ∈ demand.map family, Available F D) ↔
      4 ∈ D ∨ (1 ∈ D ∧ (2 ∈ D ∨ 3 ∈ D)) := by
  simp [demand, family, Available, insert_subset_iff]
  tauto

/-- Removing AS 4 is necessary to block the singleton candidate.
With that single loss spent, any candidate through AS 1 survives. -/
theorem oneLoss_iff (X : Finset ℕ) :
    Comparisons.works base 1 demand X = true ↔ 2 ∈ X ∨ 3 ∈ X := by
  rw [Comparisons.works, meetsAll_iff]
  constructor
  · intro ok
    have h := (covered_iff _).mp (ok {4} (by simp [base]) (by decide))
    simpa [base] using h
  · intro extra B _ small
    apply (covered_iff _).mpr
    by_cases lost : 4 ∈ B
    · have keep (v : ℕ) (ne : v ≠ 4) : v ∉ B :=
        fun hv => ne (card_le_one.mp small v hv 4 lost)
      simp [base, keep 1 (by decide), keep 2 (by decide), keep 3 (by decide), extra]
    · exact .inl (mem_sdiff.mpr ⟨by simp [base],lost⟩)

/-- AS 6 already enforces the receiver policy. It can independently have
the signing role among the extras, although no candidate requires it. -/
theorem receiver_iff (w : Survey ℕ) (X : Finset ℕ) (covered : 6 ∈ w.required)
    (active : w.signers = base ∪ X) :
    assess w {6} 1 demand = true ↔ 2 ∈ X ∨ 3 ∈ X := by
  rw [assess, Bool.and_eq_true, decide_eq_true_eq, singleton_subset_iff,
    and_iff_right covered, active]
  exact oneLoss_iff X

/-- After the actual outage, do not charge a second loss budget. -/
theorem actual_iff (X : Finset ℕ) {Z : Finset ℕ} (sub : Z ⊆ base) :
    meetsAll ((base ∪ X) \ Z) 0 demand = true ↔
      4 ∉ Z ∨ (1 ∉ Z ∧ (2 ∈ X ∨ 3 ∈ X)) := by
  have two : 2 ∉ Z := fun h => (by decide : 2 ∉ base) (sub h)
  have three : 3 ∉ Z := fun h => (by decide : 3 ∉ base) (sub h)
  rw [meetsAll_iff]
  simp only [Robust, covered_iff]
  simp [base, two, three]

def candidates : List ℕ := [2,3,5,6]
def orders := candidates.permutations'
def extra (m : ℕ) (o : List ℕ) := (o.take m).toFinset

theorem orders_exact :
    orders.Nodup ∧ orders.length = 24 ∧ ∀ o, o ∈ orders ↔ o.Perm candidates := by
  have perm := List.permutations_perm_permutations' candidates
  exact ⟨perm.nodup_iff.mp (List.nodup_permutations _ (by decide)), by decide +kernel,
    fun _ => List.mem_permutations'⟩

theorem equal_remainders :
    (candidates.map fun a => (orders.filter fun o => o.head? == some a).length) =
      [6,6,6,6] := by decide +kernel

theorem extra_spec {o : List ℕ} (ho : o ∈ orders) {m : ℕ} (hm : m ≤ 4) :
    extra m o ⊆ {2,3,5,6} ∧ (extra m o).card = m := by
  have perm := (orders_exact.2.2 o).mp ho
  constructor
  · intro v hv
    have mem := perm.subset (List.mem_of_mem_take (List.mem_toFinset.mp hv))
    simpa [candidates] using mem
  · have nd := perm.nodup_iff.mpr (by decide : candidates.Nodup)
    rw [extra, List.toFinset_card_of_nodup ((List.take_sublist m o).nodup nd),
      List.length_take, perm.length_eq]
    exact min_eq_left hm

inductive Law where
  | uniform | weighted
  deriving DecidableEq, Repr

/-- The six permutations sharing any first entry have equal weight. -/
def weight : Law → List ℕ → ℕ
  | .uniform, _ => 1
  | .weighted, 2 :: _ => 9
  | .weighted, 3 :: _ => 7
  | .weighted, _ => 2

def allWeight (w : Law) := (orders.map (weight w)).sum
def passingWeight (w : Law) (m : ℕ) :=
  (orders.map fun o =>
    if Comparisons.works base 1 demand (extra m o) then weight w o else 0).sum

theorem all_weights :
    allWeight .uniform = 24 ∧ allWeight .weighted = 120 := by decide +kernel

theorem passing_weights :
    (List.range 5).map (passingWeight .uniform) = [0,12,20,24,24] ∧
    (List.range 5).map (passingWeight .weighted) = [0,96,112,120,120] := by
  unfold passingWeight
  simp only [oneLoss_iff, extra, List.mem_toFinset]
  decide +kernel

def R (w : Law) (m : ℕ) : ℚ := passingWeight w m / (allWeight w : ℚ)

theorem robust_probabilities :
    (List.range 5).map (R .uniform) = [0,1/2,5/6,1,1] ∧
    (List.range 5).map (R .weighted) = [0,4/5,14/15,1,1] := by
  have ratios (w : Law) : (List.range 5).map (R w) =
      ((List.range 5).map (passingWeight w)).map fun n : ℕ => (n : ℚ) / allWeight w := by
    rw [List.map_map]
    rfl
  rw [ratios .uniform, ratios .weighted, passing_weights.1, passing_weights.2,
    all_weights.1, all_weights.2]
  decide +kernel

/-! Each AS has marginal loss probability 100 / 10,000. The probability of
losing both is q / 10,000. Independence gives q = 1 and simultaneous
loss of both whenever either fails gives q = 100. -/

def independent : ℕ := 1
def shared : ℕ := 100

def outages (q : ℕ) : List (Finset ℕ × ℕ) :=
  [(∅,9800+q), ({1},100-q), ({4},100-q), ({1,4},q)]

def lossWeight (q : ℕ) (Z : Finset ℕ) :=
  ((outages q).map fun e => if Z ⊆ e.1 then e.2 else 0).sum

theorem outage_marginals {q : ℕ} (hq : q ≤ 100) :
    lossWeight q ∅ = 10000 ∧ lossWeight q {1} = 100 ∧ lossWeight q {4} = 100 ∧
      lossWeight q {1,4} = q := by
  simp [lossWeight, outages, insert_subset_iff]
  omega

def conditionalWeight (X : Finset ℕ) (q : ℕ) :=
  ((outages q).map fun e => if meetsAll ((base ∪ X) \ e.1) 0 demand then e.2 else 0).sum

theorem conditional_eq (X : Finset ℕ) {q : ℕ} (hq : q ≤ 100) :
    conditionalWeight X q = 9900 + if Comparisons.works base 1 demand X then 100 - q else 0 := by
  have reduce :
      ((outages q).map fun e => if meetsAll ((base ∪ X) \ e.1) 0 demand then e.2 else 0) =
      ((outages q).map fun e =>
        if 4 ∉ e.1 ∨ (1 ∉ e.1 ∧ (2 ∈ X ∨ 3 ∈ X)) then e.2 else 0) := by
    apply List.map_congr_left
    intro e he
    have sub : e.1 ⊆ base := by
      simp [outages] at he
      rcases he with rfl|rfl|rfl|rfl <;> simp [base]
    simp only [actual_iff X sub]
  rw [conditionalWeight, reduce]
  by_cases ok : 2 ∈ X ∨ 3 ∈ X <;> simp [oneLoss_iff, outages, ok] <;> omega

/-- Product enumeration. The same outage law is used for every order,
which imposes independence between order and outage, even for shared losses. -/
def availableWeight (w : Law) (q m : ℕ) :=
  (orders.map fun o => weight w o * conditionalWeight (extra m o) q).sum

def jointWeight (w : Law) (q : ℕ) := allWeight w * lossWeight q ∅

theorem availableWeight_eq (w : Law) {q : ℕ} (hq : q ≤ 100) (m : ℕ) :
    availableWeight w q m = allWeight w * 9900 + passingWeight w m * (100-q) := by
  rw [availableWeight, allWeight, passingWeight, ← List.sum_map_mul_right,
    ← List.sum_map_mul_right, ← List.sum_map_add]
  congr 1
  apply List.map_congr_left
  intro o _
  rw [conditional_eq _ hq]
  split <;> simp [Nat.mul_add]

def A (w : Law) (q m : ℕ) : ℚ := availableWeight w q m / (jointWeight w q : ℚ)

private theorem ratio_eq (n d q : ℕ) (pos : (d : ℚ) ≠ 0) (hq : q ≤ 100) :
    ((d * 9900 + n * (100-q) : ℕ) : ℚ) / ((d * 10000 : ℕ) : ℚ) =
      (9900 + (n : ℚ) / d * (100 - (q : ℚ))) / 10000 := by
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hq, Nat.cast_ofNat]
  field_simp

theorem availability_formula (w : Law) {q : ℕ} (hq : q ≤ 100) (m : ℕ) :
    A w q m = (9900 + R w m * (100 - (q : ℚ))) / 10000 := by
  have pos : (allWeight w : ℚ) ≠ 0 := by cases w <;> decide +kernel
  rw [A, R, jointWeight, availableWeight_eq w hq, (outage_marginals hq).1]
  exact ratio_eq _ _ q pos hq

theorem availability_probabilities :
    (List.range 5).map (A .uniform independent) =
      [99/100,99495/100000,99825/100000,9999/10000,9999/10000] ∧
    (List.range 5).map (A .weighted independent) =
      [99/100,99792/100000,99924/100000,9999/10000,9999/10000] ∧
    ∀ w m, A w shared m = 99/100 := by
  have curve (w : Law) : (List.range 5).map (A w independent) =
      ((List.range 5).map (R w)).map fun r => (9900 + r * (100 - (independent : ℚ))) / 10000 := by
    rw [List.map_map]
    exact List.map_congr_left fun m _ => availability_formula w (by decide : independent ≤ 100) m
  rw [curve .uniform, curve .weighted, robust_probabilities.1, robust_probabilities.2]
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro w m
  rw [availability_formula w (by decide : shared ≤ 100)]
  simp only [shared, Nat.cast_ofNat, sub_self, mul_zero, add_zero]
  decide +kernel

/-- The first successful budgets are two extra signers for a uniform order,
one for a weighted order, and no admissible budget for common outages. -/
theorem target_iff {m : ℕ} (hm : m ≤ 4) :
    (9975/10000 ≤ A .uniform independent m ↔ 2 ≤ m) ∧
    (9975/10000 ≤ A .weighted independent m ↔ 1 ≤ m) ∧
    ∀ w, A w shared m < 9975/10000 := by
  have point (w : Law) : A w independent m =
      (((List.range 5).map (A w independent))[m]?).getD 0 := by
    have inside : m < (List.range 5).length := by rw [List.length_range]; omega
    rw [List.getElem?_map, List.getElem?_eq_getElem inside, List.getElem_range]
    rfl
  obtain ⟨u,v,both⟩ := availability_probabilities
  rw [point .uniform, point .weighted, u, v]
  refine ⟨?_, ?_, fun w => by rw [both]; decide +kernel⟩
  all_goals
    have cases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

end Paper.ProbabilityExample
