import NetworkPQC.BGP.Adoption
import NetworkPQC.Examples.Nonvacuity
import NetworkPQC.Examples.Thresholds
import NetworkPQC.Threshold.Participation

/-!
# Identical rates, different guarantees

Synthetic ASes from the documentation range. Repeated signature and
verification events are intentional. A policy is recorded per in-scope
inbound session. Another session may have a different policy.
-/

namespace NetworkPQC.Examples.Adoption

open NetworkPQC.Adoption BGP Deployment Placement Rollout Threshold

def population : Finset ASN := {64496,64497,64498,64499,64500}
def installed : Finset ASN := {64496,64497,64498,64499}

def covered : Survey ASN :=
  ⟨population, installed, [64496,64497,64497], [64498,64498],
    [(64496,.legacy),(64497,.pqOnly),(64497,.legacy),(64498,.pqOnly),
     (64499,.legacy),(64500,.legacy)]⟩

def missing : Survey ASN := {covered with signed := [64497,64499]}

def optional : Survey ASN :=
  {covered with policies :=
    [(64496,.legacy),(64497,.pqOnly),(64498,.pqOnly),(64498,.legacy),
     (64499,.legacy),(64500,.legacy)]}

theorem identical_rates :
    covered.Valid ∧ missing.Valid ∧ optional.Valid ∧
    covered.counts = ⟨4,3,2,1⟩ ∧ missing.counts = covered.counts ∧
    optional.counts = covered.counts ∧ covered.rates = some (4/5,3/5,1/5) ∧
    missing.rates = covered.rates ∧ optional.rates = covered.rates ∧
    covered.mixed = {64497} ∧ optional.mixed = {64498} := by decide +kernel

theorem idle_or_optional :
    let idle := {covered with signed := [], verified := []}
    let checking := {covered with policies := [(64498,.legacy)]}
    idle.rates = some (4/5,0,1/5) ∧ checking.rates = some (4/5,3/5,0) ∧
    ({covered with population := ∅} : Survey ASN).rates = none ∧
    ({covered with installed := {64497,64498}} : Survey ASN).rates = none := by decide +kernel

/-- The signer only answers on the two inputs actually present in history.
A permissive token generator would not meet the journal obligation. -/
def logged : Export.Signer Nat := fun l h m =>
  if l = .pq ∧ h.asn = 64496 ∧ m = ⟨64497,[{asn := 64496}],[],.pq,v4⟩ then some (inner .pq)
  else if l = .pq ∧ h.asn = 64497 ∧ m = ⟨64498,path,[inner .pq],.pq,v4⟩ then some (outer .pq)
  else none

theorem logged_records : Records history logged := by
  intro h m seg _ hs
  unfold logged at hs
  split at hs
  · rename_i a
    exact ⟨11, by rw [← Option.some.inj hs]; exact .inl ⟨a.2.1,rfl,rfl⟩,
      .inl ⟨rfl,a.2.2⟩⟩
  · split at hs
    · rename_i a
      exact ⟨12, by rw [← Option.some.inj hs]; exact .inr ⟨a.2.1,rfl,rfl⟩,
        .inr ⟨rfl,a.2.2⟩⟩
    · contradiction

def workload : Demand Nat Nat := ⟨64498,v4,.pqOnly,toy,Thresholds.full,logged,∅,[path]⟩

theorem trusted : Trusted history [workload] := by
  refine ⟨discipline_witness, ?_, ?_⟩
  · intro d h
    rw [List.mem_singleton.mp h]
    exact logged_records
  · intro d h src
    rw [List.mem_singleton.mp h]
    exact trust_witness

theorem same_rates_different_results :
    ProtectedService covered history [workload] 0 ∧
    Secured missing (targets [workload]) ∧ ¬ ProtectedService missing history [workload] 0 ∧
    workload.delivered optional.signers = true ∧ ¬ Secured optional (targets [workload]) := by
  simp only [← Rollout.service_iff trusted, ready_iff, secured_iff]
  decide

theorem mandatory_exact (p : Phase) : SecureImport p ↔ p.requires .pq = true := by
  constructor
  · intro h
    cases p with
    | legacy =>
      obtain ⟨-,trust,disc,auth,violation⟩ := baseline_not_pq_safe
      exact False.elim (violation (h noExports toy db edge oldOnly trust disc auth
        genuine_round_trip.2.2.1))
    | dual | pqOnly => rfl
  · exact fun hp => secure_import ((resists_iff _).mpr hp)

/-- The abstract trust condition is exact for the universal BGPsec
import contract. This does not say a given legacy session is under attack. -/
theorem secure_imports_iff (w : Survey ASN) (R : Finset ASN) :
    (∀ v ∈ R, v ∈ w.receivers ∧ ∀ p, (v,p) ∈ w.policies → SecureImport p) ↔
      R ⊆ w.required := by
  simp only [mandatory_exact, Finset.subset_iff, Survey.mem_required]

theorem targeted_example :
    Feasible ⟨3,3,2,1⟩ (targets [workload]) [workload.options] 0 ∧
    ¬Feasible ⟨5,2,2,1⟩ (targets [workload]) [workload.options] 0 ∧
    ¬Feasible ⟨5,5,5,5⟩ (targets [workload]) [workload.options] 1 := by
  refine ⟨by decide, by decide, ?_⟩
  rintro ⟨-,D,hd,-⟩
  have sub : ∀ G ∈ [workload.options], ∀ p ∈ G, p ⊆ population := by decide
  have live := Topology.joint_iff.mp (show Topology.Available
    (Topology.joint 1 [workload.options]) population from
    ⟨D,hd,Topology.joint_subset sub D hd⟩)
  have lost : ¬ Topology.Available workload.options (population \ {64496}) := by decide
  exact lost (live {64496} (by decide) (by decide) _ (by simp))

/-- No observations of traffic are needed to assert that a policy is
mandatory. This *cannot* imply that a usable path exists. -/
theorem without_traffic :
    let w := {covered with signed := [], verified := []}
    Secured w (targets [workload]) ∧ ¬ ProtectedService w history [workload] 0 := by
  simp only [← Rollout.service_iff trusted, ready_iff, secured_iff]
  decide

/-- Fixed-electorate certificates: the intersection of active and
mandatory identities must contain at least 72 of the 100 voters. -/
theorem voters {I U : Finset Nat} (iu : I ⊆ U) (hi : I.card = 90) (hu : U.card = 100)
    {s : ℕ} (hs : s ≤ 90) :
    ((∃ S ⊆ I, S.card = s ∧ ∃ E ⊆ I, E.card = 80 ∧ Participation.Both U S E 67 5) ↔
      72 ≤ s) ∧
    ((∀ S ⊆ I, S.card = s → ∀ E ⊆ I, E.card = 80 → Participation.Both U S E 67 5) ↔
      82 ≤ s) := by
  rw [Participation.planned_iff iu (by omega) (by omega) (by decide) (by omega),
      Participation.arbitrary_iff iu (by omega) (by omega) (by decide) (by omega)]
  omega

end NetworkPQC.Examples.Adoption
