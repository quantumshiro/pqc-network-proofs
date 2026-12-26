module

public import NetworkPQC.Threshold.Adoption

@[expose] public section

/-!
# Guarantees and regressions when the deployment changes

The threshold for avoiding untrusted admissions is independent of
whether a usable path exists. A receiving site can retain the first
property while losing the second. Changes are measured on fixed targets.
-/

namespace NetworkPQC.Adoption

open Finset Threshold Threshold.Topology

variable {V : Type} [LinearOrder V] {U R S : Finset V}
  {fs gs : List (Family V)} {t : ℕ} {before after : Survey V}

/-- Extra identities alone do not cause a regression. A changing workload
is allowed when each previously feasible path still has a substitute that
uses a subset of its active signers. -/
theorem ready_mono (signers : before.signers ⊆ after.signers)
    (policy : before.required ⊆ after.required)
    (preserve : ∀ G ∈ gs, ∃ F ∈ fs, ∀ p ∈ F, ∃ q ∈ G, q ⊆ p)
    (old : Ready before R fs t) : Ready after R gs t := by
  refine ⟨(secured_iff _ _).mpr (Subset.trans ((secured_iff _ _).mp old.1) policy), ?_⟩
  intro B _ size G hg
  obtain ⟨F, hf, replace⟩ := preserve G hg
  obtain ⟨p,hp,sub⟩ := old.2 (B ∩ before.signers) inter_subset_right
    ((card_le_card inter_subset_left).trans size) F hf
  obtain ⟨q,hq,qp⟩ := replace p hp
  refine ⟨q,hq,fun v hv => ?_⟩
  obtain ⟨active,ok⟩ := mem_sdiff.mp (sub (qp hv))
  exact mem_sdiff.mpr ⟨signers active, fun h => ok (mem_inter.mpr ⟨h,active⟩)⟩

/-- A constructive diagnostic, including t = 0. A missing demand yields
an explicit loss set intersecting every candidate that was still covered. -/
theorem regression_iff (old : Ready before R fs t) :
    ¬ Ready after R gs t ↔
      (∃ v ∈ R, v ∈ before.required ∧ v ∉ after.required) ∨
      ∃ G ∈ gs, ∃ B ⊆ after.signers, B.card ≤ t ∧
        Cuts (G.filter (· ⊆ after.signers)) B := by
  rw [Ready, secured_iff, not_and_or]
  apply or_congr
  · constructor
    · intro h
      obtain ⟨v,hv,missing⟩ := not_subset.mp h
      exact ⟨v, hv, (secured_iff _ _).mp old.1 hv, missing⟩
    · rintro ⟨v,hv,-,lost⟩ sub
      exact lost (sub hv)
  · constructor
    · intro fail
      unfold Robust at fail
      push Not at fail
      obtain ⟨B,hb,small,G,hg,none⟩ := fail
      refine ⟨G,hg,B,hb,small,?_⟩
      apply (missing_iff (fun _ h => (mem_filter.mp h).2)).mp
      rintro ⟨p,hp,cover⟩
      exact none p (mem_filter.mp hp).1 cover
    · rintro ⟨G,hg,B,hb,small,cut⟩ all
      obtain ⟨p,hp,cover⟩ := all B hb small G hg
      obtain ⟨v,hv,bad⟩ := cut p (mem_filter.mpr ⟨hp,Subset.trans cover sdiff_subset⟩)
      exact (mem_sdiff.mp (cover hv)).2 bad

/-- A concrete choice rule for a single prefix. Protected routes have
priority. The second route is admitted only when fallback is allowed.
This is a policy experiment, not a claim about all BGP implementations. -/
inductive Choice where
  | protectedRoute
  | legacyRoute
  | unavailable
  deriving DecidableEq, Repr

def chooseRoute (protectedOK mandatory backupOK : Bool) : Choice :=
  if protectedOK then .protectedRoute
  else if !mandatory && backupOK then .legacyRoute else .unavailable

theorem loses_protection (p e b : Bool) :
    chooseRoute p e b = .legacyRoute ↔ p = false ∧ e = false ∧ b = true := by
  cases p <;> cases e <;> cases b <;> decide

theorem loses_service (p e b : Bool) :
    chooseRoute p e b = .unavailable ↔ p = false ∧ (e = true ∨ b = false) := by
  cases p <;> cases e <;> cases b <;> decide

/-- With a still-usable legacy route, activating mandatory checks reduces
overall availability exactly if no viable protected alternative is covered. -/
theorem tightening_iff {F : Family V} (sub : ∀ p ∈ F, p ⊆ U) (su : S ⊆ U) :
    (chooseRoute (decide (Available F S)) false true ≠ .unavailable ∧
     chooseRoute (decide (Available F S)) true true = .unavailable) ↔ Cuts F (U \ S) := by
  rw [← missing_iff sub, Finset.sdiff_sdiff_eq_self su, Ne, loses_service, loses_service]
  simp

end NetworkPQC.Adoption
