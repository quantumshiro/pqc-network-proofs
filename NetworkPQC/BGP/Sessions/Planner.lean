import NetworkPQC.BGP.Sessions.Cutover

/-!
# Minimum simultaneous policy changes before sending PQ-only routes

The operator selects a set of receiver-side changes once. All targets
must be protected, and each request must retain some path after every
allowed signing outage. The surviving route can vary with the outage.
This is an exact finite search for small inventories.
-/

namespace NetworkPQC.BGP.Sessions

open Adoption Placement Rollout Threshold Threshold.Topology Finset

/-- Enumerate only outages of size at most t. Sorting fixes iteration
order, including for the empty set of failures. -/
def outages (S : Finset ASN) (t : ℕ) : List (Finset ASN) :=
  let fs := (range (min t S.card + 1)).biUnion fun k => powersetCard k S
  ((fs.image (fun H => H.sort (· ≤ ·))).sort (· ≤ ·)).map List.toFinset

theorem mem_outages {S H : Finset ASN} {t : ℕ} :
    H ∈ outages S t ↔ H ⊆ S ∧ H.card ≤ t := by
  simp only [outages, List.mem_map, mem_sort, mem_image, mem_biUnion, mem_range, mem_powersetCard]
  constructor
  · rintro ⟨_,⟨D,⟨k,size,sub,card⟩,rfl⟩,rfl⟩
    rw [sort_toFinset]
    exact ⟨sub,by omega⟩
  · rintro ⟨sub,size⟩
    exact ⟨_,⟨H,⟨H.card,Nat.lt_succ_of_le (le_min size (card_le_card sub)),sub,rfl⟩,rfl⟩,
      sort_toFinset ..⟩

namespace Book

variable {PK S : Type} (b : Book PK) {w : Survey ASN} {ds : List (Demand PK S)}
  {world : World PK S} {X U : Finset Port} {t m : ℕ}

/-- Administrative scope may be restricted to any subset of these ports. -/
def pool (w : Survey ASN) : Finset Port :=
  b.ports.toFinset.filter fun e => e.dst ∈ w.installed ∧ b.policy e ≠ .pqOnly

theorem release_valid (valid : (b.survey w).Valid) (within : X ⊆ b.pool w) :
    ((b.release X).survey w).Valid := by
  refine ⟨valid.1,valid.2.1,valid.2.2.1,?_,?_⟩
  · intro v hv
    exact valid.2.2.2.1 ((b.mem_receivers w v).mpr
      (((b.release X).mem_receivers w v).mp hv))
  · intro v hv
    obtain ⟨p,hp,req⟩ := Survey.mem_someRequired _ |>.mp hv
    obtain ⟨e,mem,eq⟩ := List.mem_map.mp hp
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    by_cases change : e ∈ X
    · exact (mem_filter.mp (within change)).2.1
    · refine valid.2.2.2.2 ((Survey.mem_someRequired _).mpr
        ⟨b.policy e,List.mem_map.mpr ⟨e,mem,rfl⟩,?_⟩)
      simpa [release,change] using req

/-- At fixed measurements, moving any chosen dual ports to PQ-only
preserves all three adoption rates exactly. -/
theorem relax_rates (valid : (b.survey w).Valid) (scope : X ⊆ b.pool w)
    (permitted : ∀ e ∈ X, e ∈ b.ports → (b.policy e).requires .pq = true) :
    ((b.release X).survey w).rates = (b.survey w).rates := by
  rw [Survey.rates, ite_eq_left (b.release_valid valid scope), Survey.rates, ite_eq_left valid,
    b.relax_required permitted]
  rfl

/-- The first family requires removal of *all* target exceptions. If a
target has no registered port, the family is empty. Other families are
per-outage, per-request alternatives. -/
def duties (w : Survey ASN) (ds : List (Demand PK S)) (t : ℕ) : List (Family Port) :=
  (if targets ds ⊆ (b.survey w).receivers then {b.exceptions (targets ds)} else ∅) ::
    (outages w.signers t).flatMap fun H => ds.map fun d => b.routes d (w.signers \ H)

theorem duties_iff :
    Available (plans (b.duties w ds t)) X ↔
      (b.release X).recheck w (ds.map retire) t = true := by
  rw [plans_iff, duties, List.forall_mem_cons, List.forall_mem_flatMap,
    recheck_iff, retire_targets, release_required_iff]
  apply and_congr
  · split <;> simp_all [Available]
  · simp only [List.forall_mem_map, mem_outages, Robust, routes_iff, and_imp]

/-- Pick the changes once for all demands and outages. U is the set of
ports that may be changed. A shared change is counted once. -/
def options (w : Survey ASN) (ds : List (Demand PK S)) (t : ℕ) (U : Finset Port) :
    Family Port := (plans (b.duties w ds t)).filter (· ⊆ U)

theorem options_iff (scope : X ⊆ U) :
    Available (b.options w ds t U) X ↔
      (b.release X).recheck w (ds.map retire) t = true := by
  rw [← b.duties_iff]
  constructor
  · rintro ⟨Y,hy,sub⟩
    exact ⟨Y,(mem_filter.mp hy).1,sub⟩
  · rintro ⟨Y,hy,sub⟩
    exact ⟨Y,mem_filter.mpr ⟨hy,Subset.trans sub scope⟩,sub⟩

/-- A sharp count-only guarantee. Quantification is over the currently
permitted session changes, not over arbitrary AS populations. -/
theorem arbitrary_changes_iff (limit : m ≤ U.card) :
    (∀ X ⊆ U, m ≤ X.card → (b.release X).recheck w (ds.map retire) t = true) ↔
    U.card - m < cutNumber U (b.options w ds t U) := by
  rw [← placement_iff (F := b.options w ds t U) (fun _ h => (mem_filter.mp h).2) limit]
  exact forall_congr' fun _ => forall_congr' fun sub =>
    imp_congr_right fun _ => (b.options_iff sub).symm

/-- With coordinated choice, the least cardinality of a joint plan is
the threshold. U.card + 1 is the sentinel for impossibility. -/
theorem planned_changes_iff (limit : m ≤ U.card) :
    (∃ X ⊆ U, X.card ≤ m ∧ (b.release X).recheck w (ds.map retire) t = true) ↔
    least U.card (b.options w ds t U) ≤ m := by
  rw [least_iff limit, ← Topology.planned_iff (F := b.options w ds t U) (U := U) (fun _ h => (mem_filter.mp h).2)]
  exact exists_congr fun _ => and_congr_right fun sub => and_congr Iff.rfl (b.options_iff sub).symm

private def key (e : Port) : List ℕ := [e.src,e.dst,e.afi.width]

private theorem key_injective : Function.Injective key := by
  rintro ⟨s,d,a⟩ ⟨s',d',a'⟩ same
  cases a <;> cases a' <;> simp_all [key,AFI.width]

local instance : LinearOrder Port := LinearOrder.lift' key key_injective

/-- Deterministically break ties by sender, receiver and AFI. -/
def suggest (w : Survey ASN) (ds : List (Demand PK S)) (t : ℕ) (U : Finset Port) :
    Option (Finset Port) :=
  recommend (b.options w ds t U)

theorem suggest_spec (ok : b.suggest w ds t U = some X) :
    X ⊆ U ∧ (b.release X).recheck w (ds.map retire) t = true ∧
    ∀ Y ⊆ U, (b.release Y).recheck w (ds.map retire) t = true → X.card ≤ Y.card := by
  obtain ⟨mem,small⟩ := recommend_spec ok
  have sub : X ⊆ U := (mem_filter.mp mem).2
  refine ⟨sub,(b.options_iff sub).mp ⟨X,mem,Subset.rfl⟩,?_⟩
  intro Y permit service
  obtain ⟨D,hd,cover⟩ := (b.options_iff permit).mpr service
  exact (small _ hd).trans (card_le_card cover)

theorem suggest_none :
    b.suggest w ds t U = none ↔
      ¬∃ X ⊆ U, (b.release X).recheck w (ds.map retire) t = true := by
  rw [suggest,recommend_none]
  constructor
  · rintro no ⟨Y,permit,service⟩
    obtain ⟨D,hd,_⟩ := (b.options_iff permit).mpr service
    exact no ⟨D,hd⟩
  · rintro no ⟨X,mem⟩
    have sub : X ⊆ U := (mem_filter.mp mem).2
    exact no ⟨X,sub,(b.options_iff sub).mp ⟨X,mem,Subset.rfl⟩⟩

theorem retire_trust (trust : b.TrustedPorts world ds) (X : Finset Port) :
    (b.release X).TrustedPorts world (ds.map retire) := by
  refine ⟨trust.discipline,?_,?_⟩
  · intro d hd
    obtain ⟨orig,mem,rfl⟩ := List.mem_map.mp hd
    exact trust.signatures orig mem
  · intro d hd
    obtain ⟨orig,mem,rfl⟩ := List.mem_map.mp hd
    exact trust.origins orig mem

/-- Independent specification of the post-change state. -/
def ProtectedAfter (w : Survey ASN) (world : World PK S) (ds : List (Demand PK S))
    (t : ℕ) (X : Finset Port) : Prop :=
  ((b.release X).survey w).Valid ∧
    ProtectedService ((b.release X).survey w) world
      ((ds.map retire).map (b.release X).bind) t

theorem protected_after_iff (trust : b.TrustedPorts world ds)
    (valid : (b.survey w).Valid) (scope : X ⊆ b.pool w) :
    b.ProtectedAfter w world ds t X ↔ (b.release X).recheck w (ds.map retire) t = true := by
  rw [ProtectedAfter, and_iff_right (b.release_valid valid scope),
    (b.release X).protected_iff (b.retire_trust trust X)]

theorem planned_protection_iff (trust : b.TrustedPorts world ds)
    (valid : (b.survey w).Valid) (scope : U ⊆ b.pool w) (limit : m ≤ U.card) :
    (∃ X ⊆ U, X.card ≤ m ∧ b.ProtectedAfter w world ds t X) ↔
      least U.card (b.options w ds t U) ≤ m := by
  rw [← b.planned_changes_iff limit]
  exact exists_congr fun _ => and_congr_right fun sub =>
    and_congr Iff.rfl (b.protected_after_iff trust valid (Subset.trans sub scope))

theorem arbitrary_protection_iff (trust : b.TrustedPorts world ds)
    (valid : (b.survey w).Valid) (scope : U ⊆ b.pool w) (limit : m ≤ U.card) :
    (∀ X ⊆ U, m ≤ X.card → b.ProtectedAfter w world ds t X) ↔
      U.card - m < cutNumber U (b.options w ds t U) := by
  rw [← b.arbitrary_changes_iff limit]
  exact forall_congr' fun _ => forall_congr' fun sub =>
    imp_congr_right fun _ => b.protected_after_iff trust valid (Subset.trans sub scope)

/-- A suggested cutover stays within installed receivers and supplies
the independently specified route-provenance property at each demand. -/
theorem suggest_protected (trust : b.TrustedPorts world ds)
    (valid : (b.survey w).Valid) (scope : U ⊆ b.pool w)
    (ok : b.suggest w ds t U = some X) :
    ((b.release X).survey w).Valid ∧
      ProtectedService ((b.release X).survey w) world
        ((ds.map retire).map (b.release X).bind) t := by
  obtain ⟨sub,good,_⟩ := b.suggest_spec ok
  exact (b.protected_after_iff trust valid (Subset.trans sub scope)).mpr good

/-- Admission after the suggested change protects arbitrary updates
at the same receiver and AFI, with the same PQ trust assumptions. -/
theorem suggest_inbound {d : Demand PK S} {src : ASN} {u : Update S}
    (trust : b.TrustedPorts world ds) (ok : b.suggest w ds t U = some X)
    (hd : d ∈ ds) (afi : u.nlri.afi = d.net.afi)
    (auth : ¬FreshAt world d.verifier (b.db ⟨src,d.receiver,u.nlri.afi⟩)
      (b.session ⟨src,d.receiver,u.nlri.afi⟩) u .pq)
    (accept : admit d.verifier ((b.release X).policy ⟨src,d.receiver,u.nlri.afi⟩)
      (b.db ⟨src,d.receiver,u.nlri.afi⟩) (b.session ⟨src,d.receiver,u.nlri.afi⟩) u = true) :
    Safe world (b.session ⟨src,d.receiver,u.nlri.afi⟩) u :=
  (b.release X).rechecked_inbound (d := retire d) (src := src)
    (b.retire_trust trust X) (b.suggest_spec ok).2.1 (List.mem_map.mpr ⟨d,hd,rfl⟩)
    afi auth accept

end Book

end NetworkPQC.BGP.Sessions
