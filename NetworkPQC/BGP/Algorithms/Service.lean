import NetworkPQC.BGP.Algorithms.Schedule
import NetworkPQC.PQC.Diversity

/-!
# Algorithm agreement, a migration checkpoint and a protected route

For each profile the operator supplies a fixed configuration of the
path. The plan and path are separate obligations. After withdrawal
there must exist a remaining profile with both a valid rollout and
a safely delivered advertisement on the chosen path. A new plan may
be chosen after learning which profiles were withdrawn.
-/

namespace NetworkPQC.BGP.Algorithms

open PQC PQC.Common Export Deployment Placement

variable {PK S : Type} {G : Type*} [DecidableEq G]

structure Configuration (PK S : Type) where
  world : World PK S
  crypto : Crypto PK S
  links : Links PK
  sign : Signer S

structure Campaign (PK S : Type) where
  catalog : Finset Sig
  plan : Scenario
  expose : Bool
  config : Sig → Configuration PK S
  net : Prefix
  dst : ASN
  path : Path

namespace Campaign

def roles (c : Campaign PK S) := insert c.dst (signers c.path)

/-- All roles enabled. A candidate must also pass the actual
protected-path test with its own signing tape, databases and sessions. -/
def candidates (c : Campaign PK S) : Finset Sig :=
  c.catalog.filter fun a =>
    let x := c.config a
    c.plan.fits a c.expose = true ∧
      protectedPath x.crypto x.links x.sign .pqOnly c.net c.dst c.path = true

def enabled (c : Campaign PK S) (offer : ASN → Finset Sig) (a : Sig) :=
  (signers c.path).filter (fun v => a ∈ offer v)

def Supported (c : Campaign PK S) (offer : ASN → Finset Sig) (a : Sig) :=
  let x := c.config a
  a ∈ c.catalog ∧ c.plan.Feasible a c.expose ∧ a ∈ offer c.dst ∧
    SafeService x.world x.crypto x.links x.sign .pqOnly c.net c.dst
      ∅ [c.path] (c.enabled offer a)

def AvailableAfter (c : Campaign PK S) (offer : ASN → Finset Sig)
    (group : Sig → G) (f : ℕ) :=
  ∀ X : Finset G, X.card ≤ f → ∃ a, c.Supported offer a ∧ group a ∉ X

structure Sound (c : Campaign PK S) : Prop where
  scope : c.plan.Valid
  discipline : ∀ a ∈ c.catalog, Disciplined (c.config a).world .pq
  records : ∀ a ∈ c.catalog, Records (c.config a).world (c.config a).sign
  origins : ∀ a ∈ c.catalog, ∀ src, Faithful (c.config a).world .pq
    (((c.config a).links src c.dst).db .pq)

variable {c : Campaign PK S} {offer : ASN → Finset Sig} {a : Sig}
  {group : Sig → G} {f : ℕ} {n : ASN → ℕ}

theorem sub : c.candidates ⊆ c.catalog := Finset.filter_subset _ _

theorem supported_iff (ok : c.Sound) :
    c.Supported offer a ↔ a ∈ shared c.candidates c.roles offer := by
  simp only [Supported,shared,candidates,Finset.mem_filter,roles,
    Finset.forall_mem_insert,and_assoc]
  by_cases ha : a ∈ c.catalog
  · have cover : signers c.path ⊆ c.enabled offer a ↔
        ∀ v ∈ signers c.path, a ∈ offer v :=
      ⟨fun h _ hv => (Finset.mem_filter.mp (h hv)).2,
        fun h v hv => Finset.mem_filter.mpr ⟨hv,h v hv⟩⟩
    simp only [ha, true_and,Scenario.fits_iff ok.scope,
      safe_service_iff (ok.discipline a ha) (ok.records a ha) (ok.origins a ha),
      service,Finset.empty_union,List.any_cons,List.any_nil,Bool.or_false,
      protectedPath_iff,cover,and_left_comm]
  · simp only [ha,false_and]

theorem available_iff (ok : c.Sound) :
    c.AvailableAfter offer group f ↔ Diverse group f (shared c.candidates c.roles offer) := by
  simp only [AvailableAfter,Diverse,without,Finset.Nonempty,Finset.mem_filter,supported_iff ok]

theorem planned_iff (ok : c.Sound) (valid : ∀ v ∈ c.roles, n v ≤ c.catalog.card) :
    (∃ offer, Counts c.catalog c.roles n offer ∧ c.AvailableAfter offer group f) ↔
      f < (c.candidates.image group).card ∧ ∀ v ∈ c.roles, f < n v := by
  simp only [available_iff ok]
  exact planned_groups_iff sub valid

theorem guaranteed_iff (ok : c.Sound) (valid : ∀ v ∈ c.roles, n v ≤ c.catalog.card) :
    (∀ offer, Counts c.catalog c.roles n offer → c.AvailableAfter offer group f) ↔
      ∀ X : Finset G, X.card ≤ f →
        gaps c.catalog c.roles n < (without group X c.candidates).card := by
  simp only [available_iff ok]
  exact guaranteed_groups_iff sub valid

theorem individual_iff (ok : c.Sound) (valid : ∀ v ∈ c.roles, n v ≤ c.catalog.card) :
    (∀ offer, Counts c.catalog c.roles n offer → c.AvailableAfter offer id f) ↔
      f + gaps c.catalog c.roles n < c.candidates.card := by
  simpa only [available_iff ok,diverse_iff,Finset.image_id,tolerates_iff] using
    (Common.guaranteed_iff (f := f) sub valid)

end Campaign

end NetworkPQC.BGP.Algorithms
