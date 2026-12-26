module

public import NetworkPQC.TLS.Deployment

@[expose] public section

/-!
# Effect of changing local acceptance after selection

Capabilities, offers, retry budgets and the server preference list stay
fixed. Changing the offer or coordinating server selection is a different
experiment (see Client.coordinated_strict_iff).
-/

namespace NetworkPQC.TLS.Deployment

open Finset

variable {V : Type} [DecidableEq V] (U : Finset V) (w : V → Attempt) (E : Finset V)

def rollout (w : V → Attempt) (E : Finset V) (v : V) : Attempt :=
  { w v with policy := if v ∈ E then strict else optional }

theorem rollout_iff (v : V) (x : Profile) :
    (rollout w E v).result = some x ↔
      (rollout w ∅ v).result = some x ∧ (v ∈ E → x.Protected) := by
  by_cases h : v ∈ E <;> simp [Attempt.result, rollout, h, Client.strict_run_iff]

/-- Merely rejecting unprotected profiles cannot add protected sessions. -/
theorem covered_rollout : covered U (rollout w E) = covered U (rollout w ∅) := by
  ext v
  rw [mem_covered, mem_covered]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨x, hx, ok⟩
    exact ⟨x, ((rollout_iff w E v x).mp hx).1, ok⟩
  · rintro ⟨x, hx, ok⟩
    exact ⟨x, (rollout_iff w E v x).mpr ⟨hx, fun _ => ok⟩, ok⟩

theorem available_rollout :
    available U (rollout w E) =
      available U (rollout w ∅) \ (E \ covered U (rollout w ∅)) := by
  ext v
  simp only [available, mem_sdiff, mem_filter, Option.isSome_iff_exists, mem_covered]
  constructor
  · rintro ⟨hv, x, done⟩
    obtain ⟨old, protect⟩ := (rollout_iff w E v x).mp done
    exact ⟨⟨hv, x, old⟩, fun h => h.2 ⟨hv, x, old, protect h.1⟩⟩
  · rintro ⟨⟨hv, x, old⟩, h⟩
    refine ⟨hv, x, (rollout_iff w E v x).mpr ⟨old, fun hvE => ?_⟩⟩
    obtain ⟨_, y, hy, good⟩ := by_contra fun no => h ⟨hvE, no⟩
    have eq := Option.some.inj (old.symm.trans hy)
    exact eq.symm ▸ good

/-- Initially successful sessions outside the joint guarantee. -/
def exposed (U : Finset V) (w : V → Attempt) :=
  available U (rollout w ∅) \ covered U (rollout w ∅)

theorem loss_rollout :
    available U (rollout w ∅) \ available U (rollout w E) = exposed U w ∩ E := by
  rw [available_rollout U w E]
  ext v
  simp only [mem_sdiff, exposed, mem_inter]
  tauto

theorem all_successes_protected_iff :
    available U (rollout w E) ⊆ covered U (rollout w E) ↔ exposed U w ⊆ E := by
  rw [available_rollout U w E, covered_rollout U w E]
  simp only [subset_iff, mem_sdiff, exposed]
  constructor
  · intro all v hv
    exact by_contra fun no => hv.2 (all ⟨hv.1, fun h => no h.1⟩)
  · intro all v hv
    exact by_contra fun no => hv.2 ⟨all ⟨hv.1, no⟩, no⟩

/-- Equal numbers of strict clients may have different effects on
availability. Here I is the pool of clients eligible for enforcement. -/
theorem loss_range_iff {V : Type} [LinearOrder V]
    (U : Finset V) (w : V → Attempt) (I : Finset V) (e loss : ℕ) :
    (∃ E ⊆ I, E.card = e ∧
      (available U (rollout w ∅) \ available U (rollout w E)).card = loss) ↔
      e + (exposed U w ∩ I).card - I.card ≤ loss ∧
        loss ≤ min e (exposed U w ∩ I).card := by
  rw [← Adoption.Coverage.attainable_iff (show exposed U w ∩ I ⊆ I from inter_subset_right)]
  have replace (E : Finset V) (he : E ⊆ I) :
      available U (rollout w ∅) \ available U (rollout w E) = exposed U w ∩ I ∩ E := by
    rw [loss_rollout U w E, inter_assoc, inter_eq_right.mpr he]
  constructor
  · rintro ⟨E, he, count, size⟩
    exact ⟨E, he, count, by rwa [← replace E he]⟩
  · rintro ⟨E, he, count, size⟩
    exact ⟨E, he, count, by rwa [replace E he]⟩

end NetworkPQC.TLS.Deployment
