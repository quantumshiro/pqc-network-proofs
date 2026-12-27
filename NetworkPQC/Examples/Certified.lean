import NetworkPQC.BGP.Certified
import NetworkPQC.Examples.Waves

/-! Check a concrete optimal proposal at kernel reduction time. -/

namespace NetworkPQC.Examples.Certified

open BGP BGP.Waves Migration Migration.Certificate Examples.Waves

def population := [64496,64497,64498,64499,64500]

/-- First change the initial three ASes, then each remaining AS alone. -/
def proposal : Proposal where
  table := {
    time := fun x => x - 64498
    index := fun x => if x ≤ 64498 then x - 64496 else 0
    owner := fun n j => if n = 0 then 64496 + j else 64498 + n
  }
  width := 3
  witness := ⟨0,64497,[(64497,64496),(64497,64498)],[(64497,64496),(64497,64498)]⟩
  boundary := 1
  tree := [(64498,64497),(64497,64496)]

def links := workloads false false

theorem trusted : Trusted links journal :=
  ⟨discipline,fun _ member => workload_evidence false false member⟩

/-- Reduce membership using the public hash set laws. Internal
bucket storage and hashing primitives remain opaque to the kernel. -/
private theorem mem_advance {x : ℕ} {g : Std.HashSet (ℕ × ℕ)}
    {s : Std.HashSet ℕ} {a : ℕ × ℕ} :
    x ∈ advance g s a ↔ (a.1 ∈ s ∧ a ∈ g) ∧ a.2 = x ∨ x ∈ s := by
  unfold advance
  split <;> rename_i h <;> simp [h,Std.HashSet.mem_insert]

private theorem mem_scan_pair {x : ℕ} {g : Edges} {rs : List ℕ} {a b : ℕ × ℕ} :
    x ∈ scan g rs [a,b] ↔
      ((((a.1 ∈ rs ∧ a ∈ g) ∧ a.2 = b.1 ∨ b.1 ∈ rs) ∧ b ∈ g) ∧ b.2 = x ∨
        (a.1 ∈ rs ∧ a ∈ g) ∧ a.2 = x ∨ x ∈ rs) := by
  simp [scan,mem_advance]

theorem valid : verify population [64498] (links.map Feed.contract) proposal = true := by
  unfold links
  rw [contracts]
  simp only [verify,Bool.and_eq_true,inScope_iff,lowerBound,early,
    Bool.or_eq_true,List.all_eq_true,decide_eq_true_eq]
  have w : proposal.witness.outward = [(64497,64496),(64497,64498)] := rfl
  have r : proposal.witness.inward = [(64497,64496),(64497,64498)] := rfl
  have t : proposal.tree = [(64498,64497),(64497,64496)] := rfl
  simp only [w,r,t,mem_scan_pair,Std.HashSet.mem_ofList,Scoped]
  have positions : List.range proposal.width = [0,1,2] := by decide
  have positive : (proposal.width == 0) = false := by decide
  simp only [positive,Bool.false_eq_true,false_or,positions,population,List.forall_mem_cons,List.not_mem_nil,
    IsEmpty.forall_iff,forall_const,and_true]
  repeat' first | apply And.intro | decide +kernel

theorem result :
    Rollout links journal population.toFinset [64498].toFinset [64499,64500].toFinset
      3 3 false proposal.table.time proposal.boundary := by
  apply checked_rollout trusted valid (by decide)
  simp only [allows, fits,Bool.and_eq_true,conflicts_empty_iff]
  decide +kernel

theorem future (i : ℕ) (after : 1 ≤ i) :
    let D := prior population.toFinset proposal.table.time i
    ∃ f ∈ links, f.session.receiver = 64498 ∧ f.delivered D = true ∧
      Safe journal f.session (f.packet (f.send D)) ∧
      ∀ u, ¬FreshAt journal f.crypto f.db f.session u .pq →
        admit f.crypto (f.receive D) f.db f.session u = true → Safe journal f.session u := by
  have incoming : ∃ f ∈ links, f.session.receiver = 64498 :=
    ⟨oneHop 64497 1550 false,by simp [links,workloads],rfl⟩
  exact result.target_service (by decide) incoming after

theorem no_partial :
    ¬∃ time n, Rollout links journal population.toFinset [64498].toFinset
      [64499,64500].toFinset 5 5 true time n := by
  rw [← checked_rollout_iff trusted valid (by decide)]
  simp only [allows, fits,Bool.and_eq_true,conflicts_empty_iff,links,contracts]
  decide +kernel

end NetworkPQC.Examples.Certified
