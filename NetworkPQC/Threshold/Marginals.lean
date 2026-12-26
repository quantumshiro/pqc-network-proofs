module

public import NetworkPQC.Threshold.Change

@[expose] public section

/-!
# What follows from exactly three rates?

The denominator is fixed and counts are exact (not rounded percentages).
Only the union of signers and verifiers is reported as "users". In
particular the window may contain verifications of earlier signatures.
-/

namespace NetworkPQC.Adoption

open Finset Threshold Threshold.Topology

variable {V : Type} [LinearOrder V] {U R : Finset V}
  {fs : List (Family V)} {t i a e : ℕ}

def Margins (w : Survey V) (U : Finset V) (i a e : ℕ) : Prop :=
  w.Valid ∧ w.population = U ∧ w.installed.card = i ∧ w.users.card = a ∧ w.required.card = e

/-- Sharp best case from only implementation, use and enforcement.
Recipients and signers can overlap and are counted only once. -/
theorem three_planned_iff (pop : U.Nonempty) (ru : R ⊆ U)
    (sub : ∀ G ∈ fs, ∀ p ∈ G, p ⊆ U) (ai : a ≤ i) (ei : e ≤ i) (iu : i ≤ U.card) :
    (∃ w : Survey V, Margins w U i a e ∧ Exercised w R fs t) ↔
      R.card ≤ e ∧ ∃ D ∈ joint t fs, (D ∪ R).card ≤ a := by
  constructor
  · rintro ⟨w,⟨valid,rfl,rfl,rfl,rfl⟩,goal⟩
    obtain ⟨enough,D,hd,-,size⟩ :=
      (planned_iff pop ru sub (Survey.possible valid)).mp ⟨w,valid,rfl,rfl,goal⟩
    exact ⟨enough,D,hd,size⟩
  · rintro ⟨enough,D,hd,size⟩
    have ok : (Counts.mk i a a e).Possible U.card := ⟨le_rfl,ai,ei,iu⟩
    obtain ⟨w,valid,pu,count,goal⟩ := (planned_iff (t := t) pop ru sub ok).mpr
      ⟨enough,D,hd,(card_le_card subset_union_left).trans size,size⟩
    simp only [Survey.counts, Counts.mk.injEq] at count
    exact ⟨w,⟨valid,pu,count.1,count.2.1,count.2.2.2⟩,goal⟩

/-- A universal guarantee from the three rates requires a path with
no variable signer for *each* demand: the signer set can be empty,
even when the use rate is 100%. This is not a requirement to remove
signatures. Fixed, provisioned signers have already been subtracted. -/
theorem three_arbitrary_iff (nonempty : R.Nonempty) (ru : R ⊆ U)
    (sub : ∀ G ∈ fs, ∀ p ∈ G, p ⊆ U) (ai : a ≤ i) (ei : e ≤ i) (iu : i ≤ U.card) :
    (∀ w : Survey V, Margins w U i a e → Ready w R fs t) ↔
      e = U.card ∧ ∀ G ∈ fs, ∅ ∈ G := by
  constructor
  · intro every
    have ok : (Counts.mk i a 0 e).Possible U.card := ⟨Nat.zero_le _,ai,ei,iu⟩
    have claim := (arbitrary_iff (t := t) nonempty ru sub ok).mp (by
      intro w valid pu count
      simp only [Survey.counts, Counts.mk.injEq] at count
      exact every w ⟨valid,pu,count.1,count.2.1,count.2.2.2⟩)
    have cut : U.card - 0 < minimumCut U fs := by simpa using claim.2
    refine ⟨claim.1, ?_⟩
    intro G hg
    obtain ⟨D,hd,empty⟩ := (all_placements_iff sub (Nat.zero_le U.card)).mpr cut
      ∅ (empty_subset _) (Nat.zero_le _) G hg
    rwa [subset_empty.mp empty] at hd
  · rintro ⟨enforce,allFixed⟩ w ⟨valid,rfl,_,_,size⟩
    have req := Subset.trans (Subset.trans w.required_subset valid.2.2.2.2) valid.2.1
    have eq := eq_of_subset_of_card_le req (size.trans enforce).ge
    exact ⟨(secured_iff _ _).mpr (by rw [eq]; exact ru),
      fun _ _ _ G hg => ⟨∅,allFixed G hg,empty_subset _⟩⟩

end NetworkPQC.Adoption
