import NetworkPQC.Examples.Scenarios
import NetworkPQC.BGP.Demands
import NetworkPQC.Core.Queue
import NetworkPQC.Threshold.Counting
import NetworkPQC.Threshold.Reserves
import NetworkPQC.Threshold.Ballots
import NetworkPQC.Threshold.Search

/-!
# Boundary cases and placements

The examples are reductions in the kernel or specialisations of the
general theorems. The command-line calculator is not part of the proofs.
-/

namespace NetworkPQC.Examples.Thresholds

open BGP Deployment Placement Threshold Threshold.Topology

def full : Links Nat := fun _ _ => ⟨db, .pqOnly, true, true, 0⟩

def basic : Links Nat := fun _ _ => ⟨db, .pqOnly, true, false, 0⟩

def onPath : Finset ASN := {64496, 64497}
def offPath : Finset ASN := {64497, 64499}

/-- The same number of upgraded ASes and an identical receiving policy.
Only one placement preserves the path. Even the right placement cannot
compensate for the final session's short receive limit. -/
theorem same_count :
    onPath.card = offPath.card ∧
    service toy full signer .pqOnly v4 64498 ∅ [path] onPath = true ∧
    service toy full signer .pqOnly v4 64498 ∅ [path] offPath = false ∧
    service toy basic signer .pqOnly v4 64498 ∅ [path] onPath = false ∧
    service toy full signer .pqOnly v4 64498 {64496} [path] offPath = true := by decide

theorem repeated_as :
    (signers [{asn := 1, count := 5}, {asn := 1}, {asn := 2}]).card = 2 ∧
      (expand [{asn := 1, count := 5}, {asn := 1}, {asn := 2}]).length = 7 := by decide

def split : List (List Nat) := [[1,2],[3,4]]
def shared : List (List Nat) := [[1,2],[1,3]]

theorem route_bounds :
    fastSearch 4 split = 2 ∧ fastSearch 4 shared = 1 ∧
    canCut 1 split = false ∧ canCut 2 split = true ∧
    canCut 1 shared = true ∧ fastSearch 4 ([] : List (List Nat)) = 0 ∧
    fastSearch 4 [[], [1]] = 5 ∧ fastSearch 1000000 split = 2 ∧
    fastSearch 4 [[1, 1, 2], [2, 1]] = 1 := by decide

theorem direct_count :
    cutNumber {1,2,3,4} (family split) = 2 ∧
      cutNumber {1,2,3,4} (family shared) = 1 := by decide

theorem split_placement {m : ℕ} (hm : m ≤ 4) :
    (∀ D ⊆ ({1,2,3,4} : Finset Nat), m ≤ D.card → Available (family split) D) ↔
      3 ≤ m := by
  have h : ({1,2,3,4} : Finset Nat).card = 4 := by decide
  rw [placement_iff (U := {1,2,3,4}) (by decide) (by omega), h, direct_count.1]
  omega

/-- Each destination can be covered by two signers, but the two
destinations require at least three distinct signers together. -/
def crossed : List (List Nat) := [[1,3],[2,4]]

theorem multiple_destinations :
    least 4 (family split) = 2 ∧ least 4 (family crossed) = 2 ∧
    least 4 (plans [family split, family crossed]) = 3 ∧
    fastMinimumCut 4 [split, crossed] = 2 ∧
    fastMinimumCut 4 [split, crossed, shared] = 1 ∧
    fastMinimumCut 4 [split, []] = 0 := by decide

theorem random_example :
    coveringCount 10 3 7 = 35 ∧ Nat.choose 10 7 = 120 ∧
    coveringCount 10 3 2 = 0 ∧ coveringCount 10 0 3 = Nat.choose 10 3 := by decide

variable {V : Type} [DecidableEq V] {U D : Finset V}

/-- A large synthetic population; no enumeration of IDs is needed.
A planned roll-out needs only 18 of the million signers in the scenario.
Without controlling placement, 950006 are necessary for the same guarantee. -/
theorem large_routes {F : Family V}
    (population : U.card = 1000000) (sub : ∀ p ∈ F, p ⊆ U) (sep : Separate F)
    (routes : F.card = 50000) (width : ∀ p ∈ F, p.card = 3)
    {m : Nat} (size : m ≤ U.card) :
    ((∃ D ⊆ U, D.card ≤ m ∧ Robust D 5 (Available F)) ↔ 18 ≤ m) ∧
    ((∀ D ⊆ U, m ≤ D.card → Robust D 5 (Available F)) ↔ 950006 ≤ m) := by
  have nonempty : ∀ p ∈ F, p.Nonempty := fun p hp =>
    Finset.card_pos.mp (by rw [width p hp]; decide)
  rw [uniform_reserve_iff sub sep (by decide) width, separate_worst_iff sub size sep nonempty,
      routes, population]
  omega

/-- Every exact boundary is about a quantified family of certificates. -/
theorem voters (hu : U.card = 100) (hd : D ⊆ U) :
    (Robust D 5 (fun G => Meets U G 67) ↔ 39 ≤ D.card) ∧
    (Robust D 5 (fun G => Exclusive U G 67 67) ↔ 72 ≤ D.card) ∧
    (Protected U D 67 5 ↔ 72 ≤ D.card) := by
  rw [robust_meets_iff hd (by omega), robust_exclusive_iff hd (by omega) (by omega),
      protected_iff hd (by decide) (by omega), hu]
  unfold minPQ
  omega

theorem maintenance (hu : U.card = 100) (hd : D ⊆ U) (size : D.card = 80) (t : ℕ) :
    Robust D t (fun activeSet => Protected U activeSet 67 5) ↔ t ≤ 8 := by
  rw [Threshold.maintenance_iff hd (by decide) (by omega), size, hu]
  unfold minPQ
  omega

theorem handover (hu : U.card = 100) {m : ℕ} (hm : m ≤ 100) :
    (∀ A ⊆ U, m ≤ A.card → ∀ B ⊆ U, m ≤ B.card → Handover U A B 67 67 5) ↔
      86 ≤ m := by
  rw [arbitrary_handover_iff (by omega) (by omega) (by omega) (by omega)]
  omega

/-- A tight 3f+1 system at the full f-fault budget has no spare
classical-only identity under the conservative threat model. -/
theorem tight {f : ℕ} (hu : U.card = 3 * f + 1) (hd : D ⊆ U) :
    Protected U D (2 * f + 1) f ↔ D = U := by
  rw [protected_iff hd (by omega) (by omega)]
  unfold minPQ
  constructor
  · intro h
    exact Finset.eq_of_subset_of_card_le hd (by omega)
  · intro he
    rw [he]
    omega

theorem burst (k : ℕ) :
    Queue.debt 2000000 [k * 796068] ≤ 500000 ↔ k ≤ 3 := by
  have h := Queue.simultaneous_iff 2000000 500000 [] (work := 796068) (by decide) k
  simpa using h

namespace Backup

/-- No two routes are disjoint. Nevertheless the three routes together
can survive any one failure. -/
def triangle : Family Nat := {{1,2}, {1,3}, {2,3}}

theorem overlap :
    recommend (joint 1 [triangle]) = some {1,2,3} ∧
    recommend (joint 2 [triangle]) = none := by
  constructor
  · apply unique_recommend (U := {1,2,3}) <;> (try simp only [Robust, Available]) <;> decide
  · rw [recommend_none]
    intro h
    obtain ⟨p, hp⟩ := h
    have sub : ∀ G ∈ [triangle], ∀ p ∈ G, p ⊆ ({1,2,3} : Finset Nat) := by decide
    have hs := joint_subset sub p hp
    have impossible : ∀ A ∈ ({1,2,3} : Finset Nat).powerset,
        ¬Robust A 2 (fun S => ∀ G ∈ [triangle], Available G S) := by
      unfold Robust Available
      decide
    exact impossible p (Finset.mem_powerset.mpr hs) (joint_iff.mp ⟨p, hp, Finset.Subset.rfl⟩)

/-- Either destination separately could be served on many pairs.
Only one pair provides a shared minimum with one reserve. -/
def first : Family Nat := {{1}, {2}, {3}}
def second : Family Nat := {{2}, {3}, {4}}

theorem shared :
    recommend (joint 1 [first, second]) = some {2,3} ∧
    recommend (joint 2 [first, second]) = some {1,2,3,4} := by
  constructor <;> apply unique_recommend (U := {1,2,3,4}) <;>
    (try simp only [Robust, Available]) <;> decide

end Backup

namespace Votes

open Threshold.Ballots

def ids : Finset Nat := {1, 2, 3, 4}

def mode (id : Nat) : Phase :=
  if id = 1 then .legacy else if id = 2 then .dual else .pqOnly

def vote (id decision : Nat) (value old pq : Bool) : Ballot Nat :=
  ⟨id, decision, value, fun l => if l = .pq then pq else old⟩

def received : List (Ballot Nat) := [
  vote 1 7 true true false,
  vote 1 7 true true false,
  vote 2 7 true false true,
  vote 3 8 true true true,
  vote 4 7 false true true,
  vote 4 7 true false true,
  vote 5 7 true true true]

/-- Neither duplicate votes, a different decision/value, a failed dual
check nor a non-member can fill the missing third position. -/
theorem counted_once :
    enforced ids mode = {2,3,4} ∧ counted ids mode 7 true received = {1,4} ∧
    approve ids mode 7 true received 3 = false ∧
    approve ids mode 7 true (vote 2 7 true true true :: received) 3 = true := by decide

theorem no_spare_fault :
    Consistent ids mode mode 7 3 3 0 ∧ ¬Consistent ids mode mode 7 3 3 1 := by
  rw [fixed_iff mode 7 0 (by decide), fixed_iff mode 7 1 (by decide)]
  decide

end Votes

end NetworkPQC.Examples.Thresholds
