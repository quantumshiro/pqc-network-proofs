module

public import NetworkPQC.Core.Adoption
public import NetworkPQC.Threshold.Backup
public import NetworkPQC.Threshold.Reserves

@[expose] public section

/-!
# Exact joint deployment region for a set of receiving nodes and route families

The rate of PQ *use* includes both roles. A node that only verifies cannot
be substituted for an active signer. The route part is a prospective replay
of a specified workload with exactly the observed signer set enabled, not a
claim that an arbitrary signature event was for a particular destination.
-/

namespace NetworkPQC.Adoption

open Finset Threshold Threshold.Topology

variable {V : Type} [LinearOrder V] {U I A S E R : Finset V}
  {fs : List (Family V)} {t : ℕ}

structure Counts where
  installed : ℕ
  users : ℕ
  signers : ℕ
  required : ℕ
  deriving DecidableEq, Repr

def Counts.Possible (x : Counts) (n : ℕ) : Prop :=
  x.signers ≤ x.users ∧ x.users ≤ x.installed ∧ x.required ≤ x.installed ∧ x.installed ≤ n

instance (x : Counts) (n : ℕ) : Decidable (x.Possible n) := by
  unfold Counts.Possible
  infer_instance

def Survey.counts (w : Survey V) : Counts :=
  ⟨w.installed.card, w.users.card, w.signers.card, w.required.card⟩

theorem Survey.possible {w : Survey V} (ok : w.Valid) :
    w.counts.Possible w.population.card :=
  ⟨card_le_card (show w.signers ⊆ w.users from subset_union_left), w.bounds ok⟩

/-- A canonical realization. Every user verifies, some also sign.
Each identity has a single policy, so this does not rely on mixed policies. -/
def realize (U I A S E : Finset V) : Survey V :=
  ⟨U, I, S.sort (· ≤ ·), A.sort (· ≤ ·),
    (U.sort (· ≤ ·)).map fun v => (v, if v ∈ E then .pqOnly else .legacy)⟩

theorem realize_facts (pop : U.Nonempty) (iu : I ⊆ U) (ai : A ⊆ I)
    (sa : S ⊆ A) (ei : E ⊆ I) :
    let w := realize U I A S E
    w.Valid ∧ w.users = A ∧ w.signers = S ∧ w.verifiers = A ∧ w.required = E := by
  intro w
  have ports (v : V) (p : Phase) :
      (v,p) ∈ w.policies ↔ v ∈ U ∧ (if v ∈ E then Phase.pqOnly else Phase.legacy) = p := by
    simp [w, realize]
  have rx : w.receivers = U := by
    ext v
    simp [w.mem_receivers, ports]
  have strong : w.someRequired = E := by
    ext v
    by_cases h : v ∈ E
    · simp [w.mem_someRequired, ports, h, iu (ei h), Phase.requires]
    · simp [w.mem_someRequired, ports, h, Phase.requires]
  have all : w.required = E := by
    ext v
    by_cases h : v ∈ E
    · simp [w.mem_required, rx, ports, h, iu (ei h), Phase.requires]
    · simp [w.mem_required, rx, ports, h, Phase.requires]
  have sign : w.signers = S := by simp [w, realize, Survey.signers]
  have check : w.verifiers = A := by simp [w, realize, Survey.verifiers]
  have used : w.users = A := by rw [Survey.users, sign, check, union_eq_right.mpr sa]
  exact ⟨⟨pop, iu, used ▸ ai, rx.subset, strong ▸ ei⟩, used, sign, check, all⟩

/-- The two independent goals. The safety part concerns every admission
in scope. The availability part requires at least one candidate per demand,
even after any t simultaneous losses of signing service. -/
def Ready (w : Survey V) (R : Finset V) (fs : List (Family V)) (t : ℕ) : Prop :=
  Secured w R ∧ Robust w.signers t (fun live => ∀ G ∈ fs, Available G live)

/-- Additionally require evidence that every target actually ran at least
one successful PQ verification in the observation window. -/
def Exercised (w : Survey V) (R : Finset V) (fs : List (Family V)) (t : ℕ) : Prop :=
  Ready w R fs t ∧ R ⊆ w.verifiers

theorem ready_iff (w : Survey V) :
    Ready w R fs t ↔ R ⊆ w.required ∧ Available (joint t fs) w.signers := by
  rw [Ready, secured_iff, joint_iff]

/-- Exact feasible region for coordinated placement. D is one *common*
reserve plan. A target can also be a signer for a different demand. -/
def Feasible (x : Counts) (R : Finset V) (fs : List (Family V)) (t : ℕ) : Prop :=
  R.card ≤ x.required ∧
    ∃ D ∈ joint t fs, D.card ≤ x.signers ∧ (D ∪ R).card ≤ x.users

instance (x : Counts) (R : Finset V) (fs : List (Family V)) (t : ℕ) :
    Decidable (Feasible x R fs t) := by unfold Feasible; infer_instance

variable {x : Counts}

theorem planned_iff (pop : U.Nonempty) (ru : R ⊆ U)
    (sub : ∀ G ∈ fs, ∀ p ∈ G, p ⊆ U) (ok : x.Possible U.card) :
    (∃ w : Survey V, w.Valid ∧ w.population = U ∧ w.counts = x ∧ Exercised w R fs t) ↔
      Feasible x R fs t := by
  constructor
  · rintro ⟨w, -, -, rfl, ready, verified⟩
    obtain ⟨enforce, D, hd, ds⟩ := (ready_iff w).mp ready
    exact ⟨card_le_card enforce, D, hd, card_le_card ds,
      card_le_card (union_subset (Subset.trans ds subset_union_left)
        (Subset.trans verified subset_union_right))⟩
  · rintro ⟨size, D, hd, small, both⟩
    obtain ⟨sa, ai, ei, iu⟩ := ok
    obtain ⟨A, da, au, ha⟩ := exists_subsuperset_card_eq
      (union_subset (joint_subset sub D hd) ru) both (ai.trans iu)
    obtain ⟨I, ai', iu', hi⟩ := exists_subsuperset_card_eq au (ha.le.trans ai) iu
    have ra := Subset.trans (show R ⊆ D ∪ R from subset_union_right) da
    obtain ⟨E, re, ei', he⟩ := exists_subsuperset_card_eq (Subset.trans ra ai') size
      (ei.trans hi.ge)
    obtain ⟨S, ds, sa', hs⟩ := exists_subsuperset_card_eq
      (Subset.trans subset_union_left da) small (sa.trans ha.ge)
    obtain ⟨valid, users, signers, checks, required⟩ := realize_facts pop iu' ai' sa' ei'
    refine ⟨realize U I A S E, valid, rfl, ?_, (ready_iff _).mpr ?_, checks.symm ▸ ra⟩
    · rw [Survey.counts, users, signers, required]
      change Counts.mk I.card _ _ _ = x
      rw [hi, ha, hs, he]
    · rw [required, signers]
      exact ⟨re, D, hd, ds⟩

/-- Every admissible enforcement placement can be realized while keeping
all three adoption rates AND the active signer count fixed. -/
theorem place_required (pop : U.Nonempty) (ok : x.Possible U.card)
    (eu : E ⊆ U) (size : E.card = x.required) :
    ∃ w : Survey V, w.Valid ∧ w.population = U ∧ w.counts = x ∧ w.required = E := by
  obtain ⟨sa,ai,ei,iu⟩ := ok
  obtain ⟨I,ei',iu',hi⟩ := exists_subsuperset_card_eq eu (size.le.trans ei) iu
  obtain ⟨A,ai',ha⟩ := exists_subset_card_eq (ai.trans hi.ge)
  obtain ⟨S,sa',hs⟩ := exists_subset_card_eq (sa.trans ha.ge)
  obtain ⟨valid, users, signers, -, required⟩ := realize_facts pop iu' ai' sa' ei'
  refine ⟨realize U I A S E, valid, rfl, ?_, required⟩
  rw [Survey.counts, users, signers, required]
  change Counts.mk I.card _ _ _ = x
  rw [hi, ha, hs, size]

theorem targeted_security_iff (pop : U.Nonempty) (ru : R ⊆ U) (ok : x.Possible U.card) :
    (∃ w : Survey V, w.Valid ∧ w.population = U ∧ w.counts = x ∧ Secured w R) ↔
    R.card ≤ x.required := by
  constructor
  · rintro ⟨w, -, -, rfl, h⟩
    exact card_le_card ((secured_iff w R).mp h)
  · intro le
    obtain ⟨E,re,eu,size⟩ := exists_subsuperset_card_eq ru le (ok.2.2.1.trans ok.2.2.2)
    obtain ⟨w,valid,pu,hx,eq⟩ := place_required pop ok eu size
    exact ⟨w, valid, pu, hx, (secured_iff w R).mpr (by rw [eq]; exact re)⟩

theorem arbitrary_security_iff (nonempty : R.Nonempty) (ru : R ⊆ U)
    (ok : x.Possible U.card) :
    (∀ w : Survey V, w.Valid → w.population = U → w.counts = x → Secured w R) ↔
    x.required = U.card := by
  constructor
  · intro all
    obtain ⟨v,hv⟩ := nonempty
    by_contra ne
    have size : x.required ≤ (U.erase v).card := by
      rw [card_erase_of_mem (ru hv)]
      have := ok.2.2.1.trans ok.2.2.2
      omega
    obtain ⟨E, subE, ce⟩ := exists_subset_card_eq size
    obtain ⟨w,valid,pu,hx,eq⟩ :=
      place_required ⟨v, ru hv⟩ ok (Subset.trans subE (erase_subset v U)) ce
    have h := (secured_iff w R).mp (all w valid pu hx)
    rw [eq] at h
    exact notMem_erase _ _ (subE (h hv))
  · rintro enforce w valid rfl rfl
    have req := Subset.trans (Subset.trans w.required_subset valid.2.2.2.2) valid.2.1
    rw [secured_iff, eq_of_subset_of_card_le req enforce.ge]
    exact ru

/-- Targeted enforcement but arbitrary signing locations. This separates
the two different placement quantifiers in the all-placements result. -/
theorem known_receivers_iff {w : Survey V} {s : ℕ} (guarded : Secured w R)
    (sub : ∀ G ∈ fs, ∀ p ∈ G, p ⊆ U) (hs : s ≤ U.card) :
    (∀ D ⊆ U, s ≤ D.card → Secured w R ∧
        Robust D t (fun live => ∀ G ∈ fs, Available G live)) ↔
      U.card - (s - t) < minimumCut U fs := by
  simp only [guarded, true_and]
  rw [after_loss_iff hs]
  exact all_placements_iff sub ((Nat.sub_le ..).trans hs)

/-- Every placement of the prescribed number of actual signers is realizable
when the other rates are fixed but the identities are unknown. -/
theorem place_signers (pop : U.Nonempty) (ok : x.Possible U.card)
    (su : S ⊆ U) (size : S.card = x.signers) :
    ∃ w : Survey V, w.Valid ∧ w.population = U ∧ w.counts = x ∧ w.signers = S := by
  obtain ⟨sa,ai,ei,iu⟩ := ok
  obtain ⟨A,sA,aU,ca⟩ := exists_subsuperset_card_eq su (size.le.trans sa) (ai.trans iu)
  obtain ⟨I,aI,iU,ci⟩ := exists_subsuperset_card_eq aU (ca.le.trans ai) iu
  obtain ⟨E,eI,ce⟩ := exists_subset_card_eq (ei.trans ci.ge)
  obtain ⟨valid,ua,ss,-,ee⟩ := realize_facts pop iU aI sA eI
  refine ⟨realize U I A S E,valid,rfl,?_,ss⟩
  rw [Survey.counts, ua, ss, ee]
  change Counts.mk I.card _ _ _ = x
  rw [ci, ca, size, ce]

/-- Equivalence using exact counts, including for receiver sets smaller
than the population. The guarantee is over all placements with these counts.
Verification history is not a precondition for *prospective* readiness. -/
theorem arbitrary_iff (nonempty : R.Nonempty) (ru : R ⊆ U)
    (sub : ∀ G ∈ fs, ∀ p ∈ G, p ⊆ U) (ok : x.Possible U.card) :
    (∀ w : Survey V, w.Valid → w.population = U → w.counts = x → Ready w R fs t) ↔
    x.required = U.card ∧ U.card - (x.signers - t) < minimumCut U fs := by
  have su := ok.1.trans (ok.2.1.trans ok.2.2.2)
  have all :
      (∀ D ⊆ U, x.signers ≤ D.card → Robust D t (fun live => ∀ G ∈ fs, Available G live)) ↔
        U.card - (x.signers - t) < minimumCut U fs := by
    rw [after_loss_iff su]
    exact all_placements_iff sub ((Nat.sub_le ..).trans su)
  rw [← all, ← arbitrary_security_iff nonempty ru ok]
  constructor
  · intro h
    refine ⟨fun w valid pu count => (h w valid pu count).1, ?_⟩
    intro D dU size
    obtain ⟨S,sd,cs⟩ := exists_subset_card_eq size
    obtain ⟨w,valid,pu,count,ss⟩ := place_signers (nonempty.mono ru) ok (Subset.trans sd dU) cs
    exact joint_iff.mp (available_mono (Subset.trans ss.subset sd)
      ((ready_iff w).mp (h w valid pu count)).2)
  · rintro ⟨enforce,every⟩ w valid rfl rfl
    have sig : w.signers ⊆ w.population :=
      Subset.trans subset_union_left (Subset.trans valid.2.2.1 valid.2.1)
    exact ⟨enforce w valid rfl rfl,every _ sig le_rfl⟩

end NetworkPQC.Adoption
