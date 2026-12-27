import NetworkPQC.BGP.Algorithms.Service
import NetworkPQC.PQC.Requirements

/-!
# What changes with the signature scheme?

The same three administrative endpoints and the same two independent
eight-segment workloads throughout. The endpoints change their policies.
Upstream signing readiness is held fixed. No network measurement is used.
-/

namespace NetworkPQC.Examples.Algorithms

open BGP BGP.Algorithms PQC Migration

def sha := Sig.slh .sha2 .s128
def shake := Sig.slh .shake .s128

def line (hops extra : ℕ) (src : Option Sig) : Scenario :=
  ⟨[⟨64496,64497,hops,extra,true,true,src⟩,⟨64497,64498,hops,extra,true,true,src⟩],
    [],{64496,64497,64498},{64498},∅,3,3⟩

def eight := line 8 2000 none

theorem eight_valid : eight.Valid := by unfold Scenario.Valid Scoped; decide +kernel

def needed (s : Scenario) (a : Sig) : Option ℕ :=
  if endpoints (s.tests a) then some (s.width a) else none

theorem needed_iff {s : Scenario} {a : Sig} {k : ℕ} (scope : s.Valid) :
    (∃ t, Atomic (s.tests a) s.nodes t ∧ AtMost s.nodes t k) ↔
      ∃ w, needed s a = some w ∧ w ≤ k := by
  rw [atomic_minimum (scope.scope a)]
  cases ok : endpoints (s.tests a) <;> simp [needed,ok,Scenario.width]

theorem eight_bytes :
    let w := Work.mk 64496 64497 8 2000 true true none
    w.single 72 = 2852 ∧ w.single sha.bytes = 65124 ∧ w.paired sha = 65879 ∧
      w.single Sig.ml87.bytes = 39292 ∧ w.paired .ml87 = 40047 := by decide +kernel

theorem batch_changes :
    needed eight .ml87 = some 1 ∧ needed eight sha = some 3 ∧
    needed eight shake = some 3 ∧ needed eight (.slh .sha2 .f128) = none ∧
    (eight.early .ml87).card = 1 ∧ eight.early sha = eight.nodes := by decide +kernel

theorem partial_changes :
    eight.Feasible .ml87 true ∧ eight.Feasible sha false ∧ ¬ eight.Feasible sha true := by
  simp only [← Scenario.fits_iff eight_valid]
  decide +kernel

/-- Preexisting PQ evidence can make a new PQ transition more demanding.
No conventional signature is present in this example. -/
theorem rollover :
    let w := Work.mk 64496 64497 8 0 true true (some .ml44)
    w.single Sig.ml44.bytes = 19636 ∧ w.single sha.bytes = 63124 ∧
    w.paired sha = 82663 ∧ needed (line 8 0 none) sha = some 1 ∧
    needed (line 8 0 (some .ml44)) sha = some 3 := by decide +kernel

/-- Keeping the old profile is a no-op on a link. Merely preserving
length does not have that effect. -/
theorem same_size_switch :
    let w := Work.mk 64496 64497 5 0 true true (some sha)
    sha.bytes = shake.bytes ∧ w.overlap sha = 39472 ∧ w.overlap shake = 78865 ∧
    needed (line 5 0 (some sha)) sha = some 1 ∧
    needed (line 5 0 (some sha)) shake = some 3 := by decide +kernel

/-- Only FIPS 204 and 205 profiles, by explicit policy. -/
def catalog := standards
def eligible (expose : Bool) := catalog.filter fun a => eight.fits a expose = true

theorem eligible_exact :
    catalog.card = 15 ∧ eligible false = {.ml44,.ml65,.ml87,sha,shake} ∧
      eligible true = {.ml44,.ml65,.ml87} := by decide +kernel

theorem eligible_iff (a : Sig) (expose : Bool) :
    a ∈ eligible expose ↔ a ∈ catalog ∧ eight.Feasible a expose := by
  rw [eligible,Finset.mem_filter,Scenario.fits_iff eight_valid]

open PQC.Common

/-- These roles are the three policy endpoints of the rollout example.
The signers and receivers along a real path are a different scope. -/
def quotas (d : ℕ) := Counts catalog eight.nodes (fun _ => d)

theorem names_exact {d f : ℕ} (hd : d ≤ 15) :
    (∀ offer, quotas d offer → Tolerates (shared (eligible false) eight.nodes offer) f) ↔
      f + 3 * (15 - d) < 5 := by
  have card : (eligible false).card = 5 := by rw [eligible_exact.2.1]; decide
  have n : eight.nodes.card = 3 := by decide
  unfold quotas
  rw [uniform_iff (B := eligible false) (U := catalog) (Finset.filter_subset _ _)
    (by rwa [eligible_exact.1]),eligible_exact.1,card,n]

theorem planned_family {d : ℕ} (hd : d ≤ 15) :
    (∃ offer, quotas d offer ∧ Diverse Sig.family 1
      (shared (eligible false) eight.nodes offer)) ↔ 2 ≤ d := by
  have card : ((eligible false).image Sig.family).card = 2 := by
    rw [eligible_exact.2.1]; decide
  unfold quotas
  rw [planned_groups_iff (B := eligible false) (U := catalog) (Finset.filter_subset _ _)
    (fun _ _ => by rwa [eligible_exact.1]),card]
  exact ⟨fun h => h.2 64496 (by decide),fun h => ⟨by decide,fun _ _ => h⟩⟩

theorem family_threshold {d : ℕ} (hd : d ≤ 15) :
    (∀ offer, quotas d offer → Diverse Sig.family 1
      (shared (eligible false) eight.nodes offer)) ↔ d = 15 := by
  have left : residual (eligible false) = 2 := by rw [eligible_exact.2.1]; decide +kernel
  have pop : eight.nodes.card = 3 := by decide
  unfold quotas
  rw [family_quota (B := eligible false) (U := catalog) (Finset.filter_subset _ _)
    (by rwa [eligible_exact.1]) (by rw [pop]; decide),left,pop,eligible_exact.1]
  rw [quota_iff (by decide)]
  omega

/-- Fourteen of fifteen at each endpoint is enough to guarantee a
spare name. It cannot guarantee a spare family. -/
theorem family_gap :
    (∀ offer, quotas 14 offer → Tolerates (shared (eligible false) eight.nodes offer) 1) ∧
    (∃ offer, quotas 14 offer ∧ ¬ Diverse Sig.family 1
      (shared (eligible false) eight.nodes offer)) := by
  refine ⟨(names_exact (by decide)).mpr (by decide),?_⟩
  by_contra! bad
  exact absurd ((family_threshold (d := 14) (by decide)).mp bad) (by decide)

/-- No amount of coordination can create a second eligible family when
every partial state must already be valid. -/
theorem partial_family (offer : ASN → Finset Sig) :
    ¬ Diverse Sig.family 1 (shared (eligible true) eight.nodes offer) := by
  intro h
  have bound := (diverse_iff.mp h).trans_le
    (Finset.card_le_card (Finset.image_mono Sig.family shared_subset))
  rw [eligible_exact.2.2] at bound
  exact absurd bound (by decide +kernel)

end NetworkPQC.Examples.Algorithms
