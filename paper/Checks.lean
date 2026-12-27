import NetworkPQC.BGP.Algorithms.Line
import NetworkPQC.Examples.Algorithms
import NetworkPQC.PQC.Common
import NetworkPQC.Threshold.Topology

/-!
The two boundaries in the phase diagram. Every adjacent pair has the same
independent workload. No hypotheses on cryptographic strength are needed
to solve the *size and scheduling* problem below.
-/
namespace Paper
set_option maxRecDepth 16384
open NetworkPQC NetworkPQC.BGP NetworkPQC.BGP.Algorithms NetworkPQC.Migration NetworkPQC.PQC

def load8 (e : ℕ) : Work := ⟨64496, 64497, 8, e, true, true, none⟩
def plan (e n : ℕ) (h : SLHHash) :=
  (Line.feeds (load8 e) 64496 n).map (·.entry (.slh h .s128))

variable {e n k : ℕ} {h : SLHHash}

theorem bytes128 (h : SLHHash) : (Sig.slh h .s128).bytes = 7856 := by
  cases h <;> decide +kernel

/-- For n links and n+1 sites, characterize feasibility when at most k
sites can switch in any single atomic batch. -/
theorem atomic (pos : 0 < n) :
    (∃ t, Atomic (plan e n h) (Line.sites 64496 n) t ∧
        AtMost (Line.sites 64496 n) t k) ↔
      e ≤ 2411 ∧ (if e ≤ 1656 then 1 else n+1) ≤ k := by
  unfold plan
  rw [Line.work_iff pos]
  have hh : (load8 e).overlap (.slh h .s128) =
      (load8 e).paired (.slh h .s128) := rfl
  rw [hh, Work.single_bytes, Work.single_bytes, Work.paired_bytes, bytes128]
  simp [load8, initial, limit]
  split_ifs <;> omega

/-- Allowing arbitrary partial visibility removes the middle region. -/
theorem partialVisibility (pos : 0 < n) :
    (∃ t, Interleaved (plan e n h) (Line.sites 64496 n) t ∧
        AtMost (Line.sites 64496 n) t k) ↔ e ≤ 1656 ∧ 1 ≤ k := by
  unfold plan
  rw [Line.compiled, Line.partial_iff pos (Work.symmetric _ _),
      Work.before_iff, Work.after_iff, Work.bridge_iff]
  have hh : (load8 e).overlap (.slh h .s128) =
      (load8 e).paired (.slh h .s128) := rfl
  rw [hh, Work.single_bytes, Work.single_bytes, Work.paired_bytes, bytes128]
  simp [load8, initial, limit]
  omega

#print axioms atomic
#print axioms partialVisibility
end Paper
/-!
A cause may withdraw a set of profiles spanning multiple families.
F lists the eligible sets *left* by the scenarios in scope. A single
assignment must work for every scenario, possibly with a different target.
-/
namespace Paper.Survivors

open Finset NetworkPQC NetworkPQC.PQC NetworkPQC.PQC.Common
open NetworkPQC.Threshold.Topology

variable {A V : Type*} [DecidableEq A] [DecidableEq V]
  {U B : Finset A} {R : Finset V} {n : V → ℕ} {F : Finset (Finset A)}

def viable (F : Finset (Finset A)) (R : Finset V) (offer : V → Finset A) :=
  ∀ D ∈ F, (shared D R offer).Nonempty

/-- The minimum coordinated quota is a transversal number of *survivors*.
An empty survivor set makes the first conjunct false, even if the catalogue
is larger than the pool of eligible profiles. -/
theorem coordinated (sub : B ⊆ U) (inside : ∀ D ∈ F, D ⊆ B)
    (valid : ∀ v ∈ R, n v ≤ U.card) :
    (∃ offer, Counts U R n offer ∧ viable F R offer) ↔
      cutNumber B F ≤ B.card ∧ ∀ v ∈ R, cutNumber B F ≤ n v := by
  constructor
  · rintro ⟨offer, count, works⟩
    have hit : Cuts F (shared B R offer) := by
      intro D hd
      obtain ⟨a, ha⟩ := works D hd
      obtain ⟨mem, every⟩ := mem_filter.mp ha
      exact ⟨a, mem, mem_filter.mpr ⟨inside D hd mem, every⟩⟩
    have bound : cutNumber B F ≤ (shared B R offer).card := by
      apply min'_le
      exact mem_insert_of_mem (mem_image.mpr ⟨shared B R offer,
        mem_filter.mpr ⟨mem_powerset.mpr shared_subset, hit⟩, rfl⟩)
    refine ⟨bound.trans (card_le_card shared_subset), fun v hv => ?_⟩
    rw [← (count v hv).2]
    exact bound.trans (card_le_card (shared_role hv))
  · rintro ⟨possible, room⟩
    have att : cutNumber B F ∈ cutSizes B F := min'_mem _ _
    rcases mem_insert.mp att with eq | mem
    · omega
    obtain ⟨K, hk, size⟩ := mem_image.mp mem
    obtain ⟨kb, hit⟩ := mem_filter.mp hk
    obtain ⟨offer, count, cover⟩ := provision sub (mem_powerset.mp kb)
      (n := n) (fun v hv => ⟨size.le.trans (room v hv), valid v hv⟩)
    refine ⟨offer, count, fun D hd => ?_⟩
    obtain ⟨a, ha, hk⟩ := hit D hd
    exact ⟨a, mem_filter.mpr ⟨ha, (mem_filter.mp (cover hk)).2⟩⟩

/-- A guarantee using only counts must withstand the worst survivor set.
No independence assumption is made on participants or on causes. -/
theorem arbitrary (inside : ∀ D ∈ F, D ⊆ U) (valid : ∀ v ∈ R, n v ≤ U.card) :
    (∀ offer, Counts U R n offer → viable F R offer) ↔
      ∀ D ∈ F, gaps U R n < D.card := by
  constructor
  · intro h D hd
    obtain ⟨offer, count, exactSize⟩ := minimum_attained (inside D hd) valid
    have := card_pos.mpr (h offer count D hd)
    omega
  · intro h offer count D hd
    have := lower (inside D hd) count
    have := h D hd
    exact card_pos.mp (by omega)

open NetworkPQC.Examples.Algorithms

def ml : Finset Sig := {.ml44,.ml65,.ml87}
def slh : Finset Sig := {sha,shake}
def pool := ml ∪ slh
def mixed := insert ml (insert slh
  ((ml ×ˢ slh).image fun p => pool \ {p.1,p.2}))

set_option maxRecDepth 16384 in
theorem exampleCounts :
    pool = eligible false ∧ pool.card = 5 ∧ mixed.card = 8 ∧
    (∀ D ∈ mixed, D ⊆ pool ∧ 2 ≤ D.card) ∧ slh ∈ mixed ∧ slh.card = 2 ∧
    cutNumber pool mixed = 3 := by
  rw [eligible_exact.2.1]
  decide +kernel

theorem exampleCoordinated {d : ℕ} (hd : d ≤ 15) :
    (∃ offer, quotas d offer ∧ viable mixed eight.nodes offer) ↔ 3 ≤ d := by
  obtain ⟨eq, size, _, scope, _, _, cut⟩ := exampleCounts
  have sub : pool ⊆ catalog := eq ▸ filter_subset _ _
  unfold quotas
  rw [coordinated sub (fun D h => (scope D h).1) (fun _ _ => by rwa [eligible_exact.1]),
      cut, size]
  exact ⟨fun h => h.2 64496 (by decide), fun h => ⟨by decide, fun _ _ => h⟩⟩

theorem exampleArbitrary {d : ℕ} (hd : d ≤ 15) :
    (∀ offer, quotas d offer → viable mixed eight.nodes offer) ↔ d = 15 := by
  obtain ⟨eq, _, _, scope, mem, size, _⟩ := exampleCounts
  have sub : pool ⊆ catalog := eq ▸ filter_subset _ _
  have pop : eight.nodes.card = 3 := by decide
  unfold quotas
  rw [arbitrary (fun D h => Subset.trans (scope D h).1 sub)
    (fun _ _ => by rwa [eligible_exact.1])]
  simp only [gaps, sum_const, smul_eq_mul, eligible_exact.1, pop]
  constructor
  · intro h
    have := h slh mem
    omega
  · intro h D hd'
    have := (scope D hd').2
    omega

#print axioms coordinated
#print axioms arbitrary
#print axioms exampleCoordinated
#print axioms exampleArbitrary
end Paper.Survivors
