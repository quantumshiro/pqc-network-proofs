module

public import NetworkPQC.Threshold.Handover

@[expose] public section

/-!
# Required versus participating identities in a fixed electorate

E is the set of voter IDs for which a verifier insists on PQ evidence,
S the IDs available to sign with PQ for this workload, I the supporting
inventory. Safety quantifies over all permitted certificates, even if an
idle voter were to return. Liveness here means enough participating honest
mandatory voters, not consensus termination. This is not BGP route selection.
-/

namespace NetworkPQC.Threshold.Participation

open Finset

variable {V : Type*} [DecidableEq V] {U I S E : Finset V} {s e q f : ℕ}

def Both (U S E : Finset V) (q f : ℕ) : Prop :=
  Robust E f (fun good => Exclusive U good q q ∧ Enough (S ∩ good) q)

theorem both_iff (eu : E ⊆ U) (pos : 0 < q) (hq : q ≤ U.card) :
    Both U S E q f ↔
      2 * (U.card - q) + f + 1 ≤ E.card ∧ q + f ≤ (S ∩ E).card := by
  have split : Both U S E q f ↔
      Robust E f (fun G => Exclusive U G q q) ∧ Robust (S ∩ E) f (fun G => Enough G q) := by
    constructor
    · intro h
      refine ⟨fun b hb size => (h b hb size).1, ?_⟩
      intro b hb size
      have eq : (S ∩ E) \ b = S ∩ (E \ b) := by ext; simp [and_assoc]
      rw [eq]
      exact (h b (Subset.trans hb inter_subset_right) size).2
    · rintro ⟨safety,live⟩ b hb size
      refine ⟨safety b hb size, ?_⟩
      have eq : S ∩ (E \ b) = (S ∩ E) \ (S ∩ b) := by
        ext; simp only [mem_inter, mem_sdiff]; tauto
      rw [eq]
      exact live _ (inter_subset_inter Subset.rfl hb)
        ((card_le_card inter_subset_right).trans size)
  rw [split, robust_exclusive_iff eu hq hq, robust_enough_iff pos]
  omega

/-- Exact feasibility when the signers and the enforced IDs can be chosen
together within one inventory. -/
theorem planned_iff (iu : I ⊆ U) (hs : s ≤ I.card) (he : e ≤ I.card)
    (pos : 0 < q) (hq : q ≤ U.card) :
    (∃ S ⊆ I, S.card = s ∧ ∃ E ⊆ I, E.card = e ∧ Both U S E q f) ↔
    2 * (U.card - q) + f + 1 ≤ e ∧ q + f ≤ min s e := by
  constructor
  · rintro ⟨S,_,rfl,E,ei,rfl,h⟩
    obtain ⟨safe,live⟩ := (both_iff (Subset.trans ei iu) pos hq).mp h
    exact ⟨safe, live.trans (le_min (card_le_card inter_subset_left)
      (card_le_card inter_subset_right))⟩
  · rintro ⟨safe,live⟩
    obtain ⟨C,ci,cc⟩ := exists_subset_card_eq (live.trans ((min_le_left _ _).trans hs))
    obtain ⟨S,cs,si,ss⟩ := exists_subsuperset_card_eq ci
      (cc.le.trans (live.trans (min_le_left _ _))) hs
    obtain ⟨E,ce,ei,ee⟩ := exists_subsuperset_card_eq ci
      (cc.le.trans (live.trans (min_le_right _ _))) he
    exact ⟨S,si,ss,E,ei,ee,(both_iff (Subset.trans ei iu) pos hq).mpr
      ⟨safe.trans ee.ge, cc.ge.trans (card_le_card (subset_inter cs ce))⟩⟩

/-- If only the two marginal counts within the inventory are known, the
smallest possible overlap is max(0, s+e-|I|). This bound is sharp. -/
theorem arbitrary_iff (iu : I ⊆ U) (hs : s ≤ I.card) (he : e ≤ I.card)
    (pos : 0 < q) (hq : q ≤ U.card) :
    (∀ S ⊆ I, S.card = s → ∀ E ⊆ I, E.card = e → Both U S E q f) ↔
    2 * (U.card - q) + f + 1 ≤ e ∧ I.card + (q + f) ≤ s + e := by
  rw [← common_iff hs he (show 0 < q + f by omega)]
  constructor
  · intro all
    constructor
    · obtain ⟨S,si,ss⟩ := exists_subset_card_eq hs
      obtain ⟨E,ei,ee⟩ := exists_subset_card_eq he
      exact ((both_iff (Subset.trans ei iu) pos hq).mp (all S si ss E ei ee)).1.trans ee.le
    · intro S si ss E ei ee
      obtain ⟨A,as',aa⟩ := exists_subset_card_eq ss
      obtain ⟨B,be,bb⟩ := exists_subset_card_eq ee
      have h := (both_iff (Subset.trans be (Subset.trans ei iu)) pos hq).mp
        (all A (Subset.trans as' si) aa B (Subset.trans be ei) bb)
      exact h.2.trans (card_le_card (inter_subset_inter as' be))
  · rintro ⟨safe,live⟩ S si ss E ei ee
    exact (both_iff (Subset.trans ei iu) pos hq).mpr
      ⟨safe.trans ee.ge, live S si ss.ge E ei ee.ge⟩

end NetworkPQC.Threshold.Participation
