module

public import NetworkPQC.Core.Policy
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Rat.Defs

@[expose] public section

/-!
# Measuring PQ adoption in one fixed population and observation window

An inventory is evidence of implementation. The event lists contain
successful PQ operations only (one entry per event). A receiver is counted
as enforcing only when at least one inbound policy is in scope and every
such policy requires PQ evidence. The policy inventory must cover the
chosen scope, including sessions on which no message arrived.
-/

namespace NetworkPQC.Adoption

open Finset

variable {V : Type} [DecidableEq V]

structure Survey (V : Type) where
  population : Finset V
  installed : Finset V
  signed : List V
  verified : List V
  policies : List (V × Phase)

namespace Survey

variable (w : Survey V)

def signers := w.signed.toFinset
def verifiers := w.verified.toFinset
def users := w.signers ∪ w.verifiers

def receivers := (w.policies.map Prod.fst).toFinset

def someRequired :=
  ((w.policies.filter fun x => x.2.requires .pq).map Prod.fst).toFinset

def exceptions :=
  ((w.policies.filter fun x => !x.2.requires .pq).map Prod.fst).toFinset

def required := w.receivers \ w.exceptions

def mixed := w.someRequired ∩ w.exceptions

/-- Invalid inventories are rejected, never silently projected to the population. -/
def Valid : Prop :=
  w.population.Nonempty ∧ w.installed ⊆ w.population ∧ w.users ⊆ w.installed ∧
    w.receivers ⊆ w.population ∧ w.someRequired ⊆ w.installed

instance : Decidable w.Valid := by unfold Valid; infer_instance

theorem mem_users {v : V} : v ∈ w.users ↔ v ∈ w.signed ∨ v ∈ w.verified := by
  simp [users, signers, verifiers]

theorem mem_receivers {v : V} : v ∈ w.receivers ↔ ∃ p, (v,p) ∈ w.policies := by
  simp [receivers]

theorem mem_someRequired {v : V} :
    v ∈ w.someRequired ↔ ∃ p, (v,p) ∈ w.policies ∧ p.requires .pq = true := by
  simp [someRequired]

theorem mem_exceptions {v : V} :
    v ∈ w.exceptions ↔ ∃ p, (v,p) ∈ w.policies ∧ p.requires .pq = false := by
  simp [exceptions]

theorem mem_required {v : V} :
    v ∈ w.required ↔ v ∈ w.receivers ∧
      ∀ p, (v,p) ∈ w.policies → p.requires .pq = true := by
  simp [required, mem_exceptions]

theorem mem_mixed {v : V} :
    v ∈ w.mixed ↔ v ∈ w.someRequired ∧ v ∉ w.required := by
  rw [mixed, mem_inter, required, mem_sdiff]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨a, fun h => h.2 b⟩
  · rintro ⟨a,b⟩
    obtain ⟨p,hp,-⟩ := (w.mem_someRequired).mp a
    exact ⟨a, by_contra fun h => b ⟨w.mem_receivers.mpr ⟨p,hp⟩, h⟩⟩

theorem required_subset : w.required ⊆ w.someRequired := by
  intro v hv
  obtain ⟨seen, all⟩ := w.mem_required.mp hv
  obtain ⟨p,hp⟩ := w.mem_receivers.mp seen
  exact w.mem_someRequired.mpr ⟨p, hp, all p hp⟩

/-- Numerators use the same denominator. No order between use and
enforcement is assumed. -/
theorem bounds (h : w.Valid) :
    w.users.card ≤ w.installed.card ∧ w.required.card ≤ w.installed.card ∧
    w.installed.card ≤ w.population.card :=
  ⟨card_le_card h.2.2.1,
    card_le_card (Subset.trans w.required_subset h.2.2.2.2), card_le_card h.2.1⟩

/-- Only valid, nonempty populations have reported fractions. -/
def rates : Option (ℚ × ℚ × ℚ) :=
  if w.Valid then some (w.installed.card / (w.population.card : ℚ),
    w.users.card / (w.population.card : ℚ), w.required.card / (w.population.card : ℚ))
  else none

theorem has_rates : w.rates.isSome = true ↔ w.Valid := by
  by_cases h : w.Valid <;> simp [rates, h]

/-- Sound positive observations, no negative observations. Every integer
between the lower and upper bounds can occur, including both endpoints. -/
theorem partial_log_iff (h : w.Valid) (k : ℕ) :
    (∃ actual, w.users ⊆ actual ∧ actual ⊆ w.installed ∧ actual.card = k) ↔
    w.users.card ≤ k ∧ k ≤ w.installed.card := by
  constructor
  · rintro ⟨_, a, b, rfl⟩
    exact ⟨card_le_card a, card_le_card b⟩
  · exact fun ⟨a,b⟩ => exists_subsuperset_card_eq h.2.2.1 a b

end Survey

/-- A conservative threat model. The only trusted lane is PQ. A passing
classical check is allowed to give no information about the desired claim. -/
def Resists (p : Phase) : Prop :=
  ∀ (evidence : Lane → Bool) (claim : Prop),
    (evidence .pq = true → claim) → p.passes evidence = true → claim

theorem resists_iff (p : Phase) : Resists p ↔ p.requires .pq = true := by
  constructor
  · intro h
    exact h p.requires _ id ((Phase.passes_iff _ _).mpr fun _ need => need)
  · exact fun need _ _ reliable ok => reliable ((Phase.passes_iff _ _).mp ok .pq need)

/-- Requiring a nonempty policy inventory per target rules out a vacuous
guarantee for an unobserved or unconfigured receiver. -/
def Secured (w : Survey V) (targets : Finset V) : Prop :=
  ∀ v ∈ targets, v ∈ w.receivers ∧ ∀ p, (v,p) ∈ w.policies → Resists p

theorem secured_iff (w : Survey V) (targets : Finset V) :
    Secured w targets ↔ targets ⊆ w.required := by
  simp only [Secured, Finset.subset_iff, Survey.mem_required, resists_iff]

end NetworkPQC.Adoption
