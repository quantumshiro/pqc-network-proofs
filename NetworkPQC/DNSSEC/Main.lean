module

public import NetworkPQC.DNSSEC.Delegation
public import NetworkPQC.DNSSEC.Deployment
public import NetworkPQC.DNSSEC.Transport
public import NetworkPQC.DNSSEC.Cache
public import NetworkPQC.DNSSEC.Examples

@[expose] public section

/-!
# End-to-end policy for a cache-first validating resolver

The cache is rechecked against the current policy. On a miss the resolver
can use a supplied candidate if its exchanges, signatures and signers are
available. All results below concern positive answers.
-/

namespace NetworkPQC.DNSSEC

open Adoption Cache Deployment Transport

abbrev Traffic := Query → Response → List Exchange

/-- Filtering before planning includes both transport and phase-specific
checks, in particular the classical requirement of the dual phase. -/
def usable (v : Validator) (p : Phase) (traffic : Traffic) (d : Demand) : Demand :=
  let delivered := deliverable traffic d
  { delivered with candidates := delivered.candidates.filter (v.accepts p d.query) }

/-- A resolver tries the current cache entry first. The second branch
models the set of all results attainable by a fresh lookup on a miss. -/
def Resolves (site : Site) (v : Validator) (p : Phase) (traffic : Traffic)
    (live : Finset Nat) (c : Snapshot) (d : Demand) (data : Nat) : Prop :=
  if c.recheck v p d.query then data = c.response.data
  else ∃ r ∈ d.candidates, complete (traffic d.query r) true = true ∧
    sites site r ⊆ live ∧ v.accepts p d.query r = true ∧ data = r.data

/-- Under a PQ-sound authority model, a surveyed target with sufficient
fresh candidates can resolve after any allowed outage. Every possible
result, cached or fresh, is authorized at validation time. -/
theorem migration {v : Validator} {world : World} {w : Survey Nat} {i t : Nat}
    {targets failures : Finset Nat} {site : Site} {traffic : Traffic}
    {ds : List Demand} {d : Demand} {p : Phase} (c : Snapshot)
    (h : Sound v world .pq)
    (service : Service site v w targets (ds.map (usable v p traffic)) t)
    (target : i ∈ targets) (policy : (i, p) ∈ w.policies)
    (loss : failures ⊆ w.signers) (size : failures.card ≤ t) (member : d ∈ ds) :
    let possible := Resolves site v p traffic (w.signers \ failures) c d
    (∃ data, possible data) ∧ ∀ data, possible data → world.authorized d.query data := by
  have strict := (resists_iff p).mp ((service.1 i target).2 p policy)
  cases hit : c.recheck v p d.query with
  | true =>
    simp only [Resolves, hit, ite_true]
    exact ⟨⟨_, rfl⟩, fun _ eq => eq.symm ▸ recheck_sound h strict hit⟩
  | false =>
    simp only [Resolves, hit, Bool.false_eq_true, ite_false]
    constructor
    · obtain ⟨r, selected, pass⟩ := service.2 failures loss size (usable v p traffic d)
        (List.mem_map.mpr ⟨d, member, rfl⟩)
      simp only [usable, deliverable, List.mem_filter] at selected
      exact ⟨r.data, r, selected.1.1, selected.1.2, ((replay_iff ..).mp pass).2, selected.2, rfl⟩
    · rintro _ ⟨r, _, _, _, accepted, rfl⟩
      exact h.pq_accept strict accepted

namespace Examples

/-- A bad old decision is rejected. A viable TCP retry and active
authorities make the authorized data available on a fresh lookup. -/
theorem migration_example :
    let possible := Resolves node (validator 10) .pqOnly (fun _ _ => traffic 4096)
      ((survey 1).signers \ ∅) (cached (answer 7)) demand
    (∃ data, possible data) ∧ ∀ data, possible data → data = 42 := by
  have service : Service node (validator 10) (survey 1) {3}
      ([demand].map (usable (validator 10) .pqOnly (fun _ _ => traffic 4096))) 0 :=
    zero_loss_service
  exact migration (cached (answer 7)) (pq_sound 10) service (i := 3)
    (by decide) (by decide) (Finset.empty_subset _) (by decide) (by simp)

end Examples

end NetworkPQC.DNSSEC
