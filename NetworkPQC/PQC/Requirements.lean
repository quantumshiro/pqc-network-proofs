module

public import NetworkPQC.PQC.Diversity

@[expose] public section

/-!
# Computing uniform offer quotas for a nonempty population

A zero residual budget means no level of deployment can work.
For a positive residual b, strictly fewer than b omissions can be
tolerated. The maximum number per participant is ⌊(b - 1) / r⌋.
-/

namespace NetworkPQC.PQC

open Finset Common

def standards : Finset Sig := (Sig.all.filter fun a => !a.draft).toFinset

theorem mem_standards {a : Sig} : a ∈ standards ↔ a.draft = false := by
  simp [standards,Sig.mem_all a]

def quota (total roles residual : ℕ) : Option ℕ :=
  if residual = 0 then none else some (total - (residual - 1) / roles)

def enough (q : Option ℕ) (d : ℕ) := ∃ m, q = some m ∧ m ≤ d

theorem quota_iff {total roles residual d : ℕ} (hr : 0 < roles) :
    enough (quota total roles residual) d ↔ roles * (total - d) < residual := by
  by_cases h : residual = 0
  · simp [enough,quota,h]
  simp [enough,quota,h]
  have bound : total - d ≤ (residual - 1) / roles ↔ (total - d) * roles ≤ residual - 1 :=
    Nat.le_div_iff_mul_le hr
  rw [Nat.mul_comm (total - d)] at bound
  generalize (residual - 1) / roles = q at *
  omega

/-- Minimum number remaining after at most one family is removed. -/
def residual (B : Finset Sig) :=
  min (without Sig.family {.ml} B).card
    (min (without Sig.family {.slh} B).card (without Sig.family {.fn} B).card)

theorem residual_iff {B : Finset Sig} {k : ℕ} :
    k < residual B ↔
      ∀ X : Finset Family, X.card ≤ 1 → k < (without Sig.family X B).card := by
  rw [residual,lt_min_iff,lt_min_iff]
  constructor
  · rintro ⟨ml,slh,fn⟩ X small
    rcases Nat.eq_zero_or_pos X.card with empty | nonempty
    · rw [card_eq_zero.mp empty]
      have sub : without Sig.family {.ml} B ⊆ without Sig.family ∅ B := by
        intro a ha
        exact mem_filter.mpr ⟨(mem_filter.mp ha).1,notMem_empty _⟩
      exact ml.trans_le (card_le_card sub)
    obtain ⟨g,rfl⟩ := card_eq_one.mp (by omega : X.card = 1)
    cases g
    · exact ml
    · exact slh
    · exact fn
  · intro h
    have single (g : Family) := h {g} (le_of_eq (card_singleton g))
    exact ⟨single .ml,single .slh,single .fn⟩

variable {V : Type*} [DecidableEq V] {R : Finset V} {U B : Finset Sig} {d f : ℕ}

theorem names_quota (sub : B ⊆ U) (valid : d ≤ U.card) (pos : 0 < R.card) :
    (∀ offer, Counts U R (fun _ => d) offer → Tolerates (shared B R offer) f) ↔
      enough (quota U.card R.card (B.card - f)) d := by
  rw [uniform_iff sub valid,quota_iff pos]
  omega

theorem family_quota (sub : B ⊆ U) (valid : d ≤ U.card) (pos : 0 < R.card) :
    (∀ offer, Counts U R (fun _ => d) offer → Diverse Sig.family 1 (shared B R offer)) ↔
      enough (quota U.card R.card (residual B)) d := by
  rw [guaranteed_groups_iff sub (fun _ _ => valid),quota_iff pos,← residual_iff,
    gaps,sum_const_nat (m := U.card - d) (fun _ _ => rfl)]

end NetworkPQC.PQC
