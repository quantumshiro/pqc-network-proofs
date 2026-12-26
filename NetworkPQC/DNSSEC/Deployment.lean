module

public import NetworkPQC.DNSSEC.Delegation
public import NetworkPQC.Threshold.Adoption

@[expose] public section

/-!
# From candidate DNSSEC chains to signer placement and outage tolerance

A site is an operational identity, supplied by the experimenter. Several
keys may belong to one site. Masking signatures models which new answers
could be produced with those sites active. It does not invalidate caches.
-/

namespace NetworkPQC.DNSSEC.Deployment

open Adoption Finset Threshold Threshold.Topology

abbrev Site := Key → Nat

variable (site : Site) (v : Validator) (active : Finset Nat)

def replay : Validator :=
  { v with verify := fun k m s => v.verify k m s && decide (site k ∈ active) }

def sitesFrom (k : Key) : List Delegation → Finset Nat
  | [] => {site k}
  | d :: ds => insert (site k) (insert (site (d.select .pq).ksk)
      (sitesFrom (d.select .pq).zsk ds))

def sites (r : Response) : Finset Nat :=
  sitesFrom site (r.root .pq) r.steps

theorem replay_step (z : Zone) (k : Key) (d : Delegation) :
    (replay site v active).step .pq z k d = true ↔
      v.step .pq z k d = true ∧ site k ∈ active ∧ site (d.select .pq).ksk ∈ active := by
  simp only [Validator.step_iff, Validator.check_iff, replay, Bool.and_eq_true,
    decide_eq_true_eq]
  tauto

theorem replay_walk (q : Query) (data : Nat) (sig : RRSIG)
    (z : Zone) (k : Key) (ds : List Delegation) :
    (replay site v active).walk .pq q data sig z k ds = true ↔
      v.walk .pq q data sig z k ds = true ∧ sitesFrom site k ds ⊆ active := by
  induction ds generalizing z k with
  | nil =>
    simp [Validator.walk, Validator.check, replay, sitesFrom, and_assoc]
  | cons d ds ih =>
    simp only [Validator.walk, Bool.and_eq_true, replay_step, ih, sitesFrom, insert_subset_iff]
    tauto

/-- Exact site requirement, counting each signer once even for shared keys. -/
theorem replay_iff (q : Query) (r : Response) :
    (replay site v active).evidence q r .pq = true ↔
      v.evidence q r .pq = true ∧ sites site r ⊆ active := by
  simp only [Validator.evidence, Bool.and_eq_true, replay_walk, sites, and_assoc]
  rfl

structure Demand where
  query : Query
  candidates : List Response

def family (d : Demand) : Family Nat :=
  ((d.candidates.filter fun r => v.evidence d.query r .pq).map (sites site)).toFinset

def CanServe (d : Demand) : Prop :=
  ∃ r ∈ d.candidates, (replay site v active).evidence d.query r .pq = true

theorem canServe_iff (d : Demand) :
    CanServe site v active d ↔ Available (family site v d) active := by
  simp only [CanServe, replay_iff, Available, family, List.mem_toFinset, List.mem_map,
    List.mem_filter]
  constructor
  · rintro ⟨r, hr, good, cover⟩
    exact ⟨_, ⟨r, ⟨hr, good⟩, rfl⟩, cover⟩
  · rintro ⟨_, ⟨r, ⟨hr, good⟩, rfl⟩, cover⟩
    exact ⟨r, hr, good, cover⟩

/-- Each target requires PQ on every in-scope policy. Availability here
means that the PQ lane can be supplied, as needed by the pqOnly phase.
A dual policy additionally needs a classical chain. -/
def Service (w : Survey Nat) (targets : Finset Nat) (ds : List Demand) (t : Nat) : Prop :=
  Secured w targets ∧ Robust w.signers t (fun live => ∀ d ∈ ds, CanServe site v live d)

variable {w : Survey Nat} {targets U : Finset Nat} {ds : List Demand} {t : Nat} {x : Counts}

theorem service_iff :
    Service site v w targets ds t ↔ Ready w targets (ds.map (family site v)) t := by
  simp only [Service, Ready, Robust, List.forall_mem_map, canServe_iff]

/-- Every response admitted under a surveyed target policy is authorized,
including responses outside the candidate list used for availability. -/
theorem target_sound {world : World} {i : Nat} {p : Phase} {q : Query} {r : Response}
    (h : Sound v world .pq) (ok : Service site v w targets ds t)
    (hi : i ∈ targets) (policy : (i, p) ∈ w.policies)
    (accepted : v.accepts p q r = true) : world.authorized q r.data :=
  h.pq_accept ((resists_iff p).mp ((ok.1 i hi).2 p policy)) accepted

/-- The surviving candidates have provenance, including after simultaneous losses. -/
theorem service_sound {world : World} {failures : Finset Nat} {d : Demand}
    (h : Sound v world .pq) (ok : Service site v w targets ds t)
    (loss : failures ⊆ w.signers) (size : failures.card ≤ t) (hd : d ∈ ds) :
    ∃ r ∈ d.candidates, sites site r ⊆ w.signers \ failures ∧ world.authorized d.query r.data := by
  obtain ⟨r, hr, pass⟩ := ok.2 failures loss size d hd
  obtain ⟨verified, available⟩ := (replay_iff ..).mp pass
  exact ⟨r, hr, available, h.evidence verified⟩

/-- Exact four-count region when the operator may place roles. Verification
history at the targets is required here, in addition to prospective service. -/
theorem planned_iff (pop : U.Nonempty) (ru : targets ⊆ U)
    (sub : ∀ G ∈ ds.map (family site v), ∀ path ∈ G, path ⊆ U)
    (ok : x.Possible U.card) :
    (∃ w : Survey Nat, w.Valid ∧ w.population = U ∧ w.counts = x ∧
      Service site v w targets ds t ∧ targets ⊆ w.verifiers) ↔
    Feasible x targets (ds.map (family site v)) t := by
  simp only [service_iff]
  exact Adoption.planned_iff pop ru sub ok

/-- For unknown role placement, a worst-case guarantee depends on the
smallest signer cut over the actual valid candidate chains. -/
theorem arbitrary_iff (nonempty : targets.Nonempty) (ru : targets ⊆ U)
    (sub : ∀ G ∈ ds.map (family site v), ∀ path ∈ G, path ⊆ U)
    (ok : x.Possible U.card) :
    (∀ w : Survey Nat, w.Valid → w.population = U → w.counts = x →
      Service site v w targets ds t) ↔
    x.required = U.card ∧ U.card - (x.signers - t) < minimumCut U (ds.map (family site v)) := by
  simp only [service_iff]
  exact Adoption.arbitrary_iff nonempty ru sub ok

end NetworkPQC.DNSSEC.Deployment
