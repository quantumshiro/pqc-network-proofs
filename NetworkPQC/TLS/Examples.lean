module

public import NetworkPQC.TLS.Rollout

@[expose] public section

namespace NetworkPQC.TLS.Examples

open Deployment

def classic : Profile := ⟨.classical, [.classical], .classical⟩
def keyOnly : Profile := ⟨.hybrid, [.classical], .classical⟩
def authOnly : Profile := ⟨.classical, [.pq], .pq⟩
def complete : Profile := ⟨.hybrid, [.pq, .pq], .pq⟩
def mixed : Profile := ⟨.hybrid, [.classical, .pq], .pq⟩

def ready : Client :=
  ⟨[.hybrid, .classical], [.hybrid, .classical], [.pq, .classical], none, false⟩

def delayed : Client := { ready with shares := [.classical] }

/-- Servicing two requests separately does not give joint protection
on either one, even if the same client is used twice. -/
theorem split_sessions :
    ready.run optional [keyOnly] = some keyOnly ∧
    ready.run optional [authOnly] = some authOnly ∧
    keyOnly.Confidential ∧ ¬ keyOnly.Authenticated ∧
    authOnly.Authenticated ∧ ¬ authOnly.Confidential := by
  simp only [Profile.confidential_iff, Profile.authenticated_iff]
  decide

theorem classical_issuer :
    ready.run optional [mixed] = some mixed ∧ mixed.proof = .pq ∧
    ¬ mixed.Authenticated ∧ ready.run strict [mixed] = none := by
  rw [Profile.authenticated_iff]
  decide

def partialAuth : Attempt := ⟨fun _ => true, ready, optional, [mixed]⟩

/-- Every client uses a hybrid group and actually verifies PQ signatures.
None can derive authentication through the classical issuer. -/
theorem all_active_none_covered (U : Finset ℕ) :
    partialAuth.Valid ∧
    users U (fun _ => partialAuth) .key = U ∧
    authActivity U (fun _ => partialAuth) = U ∧
    covered U (fun _ => partialAuth) = ∅ := by
  have valid : partialAuth.Valid := by decide
  have key : partialAuth.used .key = true := by decide
  have active : partialAuth.checkedPQ = true := by decide
  have auth : partialAuth.used .auth = false := by decide
  simp [covered, users, authActivity, valid, key, active, auth]

theorem separate_certificate_schemes :
    ({ready with certSignatures := some [.classical]} : Client).run strict [complete] = none ∧
    ready.run strict [complete] = some complete := by decide

theorem retry_boundary :
    delayed.run optional [classic] = some classic ∧
    delayed.run optional [complete, classic] = none ∧
    ({delayed with retryBudget := true} : Client).run strict [complete, classic] =
      some complete := by decide

theorem local_vs_coordinated :
    ready.run optional [classic, complete] = some classic ∧
    ready.run strict [classic, complete] = none ∧
    ready.coordinated strict [classic, complete] = some complete ∧
    ready.run strict [complete, classic] = some complete := by decide

/-- Adding a classical compatibility profile ahead of a protected
one keeps the service reachable but loses the joint guarantee. -/
theorem preference_change :
    ready.run optional [complete] = some complete ∧ complete.Protected ∧
    ready.run optional [classic, complete] = some classic ∧ ¬ classic.Protected := by
  simp only [Profile.protected_iff]
  decide

def population : Finset ℕ := {0, 1, 2, 3}

def fleet : ℕ → Attempt
  | 0 => ⟨fun _ => true, ready, optional, [keyOnly]⟩
  | 1 => ⟨fun _ => true, ready, optional, [authOnly]⟩
  | 2 => ⟨fun _ => true, ready, strict, [complete]⟩
  | _ => ⟨fun _ => true, ready, strict, [classic]⟩

theorem fleet_sets :
    users population fleet .key = {0, 2} ∧ users population fleet .auth = {1, 2} ∧
    required population fleet .key = {2, 3} ∧ required population fleet .auth = {2, 3} ∧
    available population fleet = {0, 1, 2} ∧ covered population fleet = {2} := by decide

theorem fleet_rates :
    rates population fleet .key = some (1, 1/2, 1/2) ∧
    rates population fleet .auth = some (1, 1/2, 1/2) := by decide +kernel

theorem equal_sizes_different_loss :
    available population (rollout fleet {0}) = {1, 2, 3} ∧
    available population (rollout fleet {2}) = population ∧
    exposed population fleet = {0, 1, 3} := by decide

theorem hundred_clients (U : Finset ℕ) (size : U.card = 100) (k : ℕ) :
    (∃ w : ℕ → Attempt, (∀ v ∈ U, (w v).Valid) ∧
      (users U w .key).card = 80 ∧ (users U w .auth).card = 75 ∧
      (covered U w).card = k) ↔ 55 ≤ k ∧ k ≤ 75 := by
  rw [attainable_iff (by omega), size]
  simp

end NetworkPQC.TLS.Examples
