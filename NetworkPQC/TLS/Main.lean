module

public import NetworkPQC.TLS.Handshake
public import NetworkPQC.TLS.Deployment
public import NetworkPQC.TLS.Rollout
public import NetworkPQC.TLS.Examples

@[expose] public section

namespace NetworkPQC.TLS

open Deployment Finset

/-- If only the final acceptance rule changes, enforcing both properties
and preserving every previously reachable service is possible exactly
when every prior success already had both guarantees. -/
theorem preserve_and_protect_iff {V : Type} [DecidableEq V] (U : Finset V)
    (w : V → Attempt) (E : Finset V) :
    (available U (rollout w E) = available U (rollout w ∅) ∧
      available U (rollout w E) ⊆ covered U (rollout w E)) ↔
      exposed U w = ∅ := by
  constructor
  · rintro ⟨eq, safe⟩
    rw [covered_rollout U w E, eq] at safe
    exact sdiff_eq_empty_iff_subset.mpr safe
  · intro clean
    refine ⟨?_, (all_successes_protected_iff U w E).mpr (by rw [clean]; exact empty_subset _)⟩
    have loss := loss_rollout U w E
    rw [clean, empty_inter] at loss
    apply Subset.antisymm _ (sdiff_eq_empty_iff_subset.mp loss)
    rw [available_rollout U w E]
    exact sdiff_subset

/-- With a strict client and unknown server preference, successful
connection in every ordering implies both conditions on every compatible
profile. In particular no weak or over-budget first choice is allowed. -/
theorem strict_availability_iff (c : Client) (s : List Profile) :
    (∀ order, s.Perm order → (c.run strict order).isSome = true) ↔
      (∃ x ∈ s, c.compatible x = true) ∧
      ∀ x ∈ s, c.compatible x = true → c.timely x = true ∧ x.Protected := by
  have eq := c.all_orders_iff strict s
  simp only [Client.strict_run_iff, strict_iff, and_assoc, and_self] at eq
  simp only [Option.isSome_iff_exists, Client.strict_run_iff]
  exact eq

end NetworkPQC.TLS
