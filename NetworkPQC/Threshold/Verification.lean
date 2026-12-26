module

public import NetworkPQC.Threshold.Adoption

@[expose] public section

/-!
# Exact sign and verify marginals

If the number of distinct successful verifiers is reported as well,
the overlap is forced. Reassigning verifications freely, as in the
four-count planning problem, can then overestimate attainable service.
-/

namespace NetworkPQC.Adoption

open Finset Threshold Threshold.Topology

variable {V : Type} [LinearOrder V] {U A D R : Finset V}
  {fs : List (Family V)} {t s v : ℕ} {x : Counts}

theorem Survey.overlap (w : Survey V) :
    w.users.card + (w.signers ∩ w.verifiers).card = w.signers.card + w.verifiers.card :=
  card_union_add_card_inter _ _

/-- T consists of users who will only sign. First fill those positions
from the required signers outside R, then add other users if needed. -/
theorem assign_roles (da : D ⊆ A) (ra : R ⊆ A) (sa : s ≤ A.card) (va : v ≤ A.card)
    (ds : D.card ≤ s) (rv : R.card ≤ v)
    (common : A.card + (D ∩ R).card ≤ s + v) :
    ∃ S W : Finset V, D ⊆ S ∧ R ⊆ W ∧ S.card = s ∧ W.card = v ∧ S ∪ W = A := by
  have enough : A.card - v ≤ (A \ R).card := by
    rw [card_sdiff_of_subset ra]
    omega
  have pick : ∃ T ⊆ A \ R, T.card = A.card - v ∧ (T ∪ D).card ≤ s := by
    by_cases h : A.card - v ≤ (D \ R).card
    · obtain ⟨T,sub,sz⟩ := exists_subset_card_eq h
      refine ⟨T,Subset.trans sub (sdiff_subset_sdiff da Subset.rfl),sz,?_⟩
      rwa [union_eq_right.mpr (Subset.trans sub sdiff_subset)]
    · obtain ⟨T,sub,inside,sz⟩ := exists_subsuperset_card_eq
        (sdiff_subset_sdiff da (show R ⊆ R from Subset.rfl)) (le_of_not_ge h) enough
      have small : T ∪ D ⊆ T ∪ (D ∩ R) := by
        intro id hid
        rcases mem_union.mp hid with a | b
        · exact mem_union_left _ a
        by_cases hr : id ∈ R
        · exact mem_union_right _ (mem_inter.mpr ⟨b,hr⟩)
        · exact mem_union_left _ (sub (mem_sdiff.mpr ⟨b,hr⟩))
      exact ⟨T,inside,sz,(card_le_card small).trans ((card_union_le _ _).trans (by omega))⟩
  obtain ⟨T,sub,sz,hs⟩ := pick
  have ta := Subset.trans sub (show A \ R ⊆ A from sdiff_subset)
  obtain ⟨S,both,inside,cs⟩ := exists_subsuperset_card_eq (union_subset ta da) hs sa
  refine ⟨S,A \ T,Subset.trans subset_union_right both,?_,cs,?_,?_⟩
  · intro id hr
    exact mem_sdiff.mpr ⟨ra hr,fun h => (mem_sdiff.mp (sub h)).2 hr⟩
  · rw [card_sdiff_of_subset ta, sz]
    omega
  · apply Subset.antisymm (union_subset inside sdiff_subset)
    intro id h
    by_cases ht : id ∈ T
    · exact mem_union_left _ (both (mem_union_left _ ht))
    · exact mem_union_right _ (mem_sdiff.mpr ⟨h,ht⟩)

/-- v is the number of distinct verifiers. The last inequality budgets
exactly the nodes that must carry both roles. -/
def WithVerifiers (x : Counts) (v : ℕ) (R : Finset V) (fs : List (Family V)) (t : ℕ) : Prop :=
  v ≤ x.users ∧ R.card ≤ x.required ∧ R.card ≤ v ∧
    ∃ D ∈ joint t fs, D.card ≤ x.signers ∧ (D ∪ R).card ≤ x.users ∧
      x.users + (D ∩ R).card ≤ x.signers + v

instance (x : Counts) (v : ℕ) (R : Finset V) (fs : List (Family V)) (t : ℕ) :
    Decidable (WithVerifiers x v R fs t) := by unfold WithVerifiers; infer_instance

theorem with_verifiers_iff (pop : U.Nonempty) (ru : R ⊆ U)
    (sub : ∀ G ∈ fs, ∀ p ∈ G, p ⊆ U) (ok : x.Possible U.card) :
    (∃ w : Survey V, w.Valid ∧ w.population = U ∧ w.counts = x ∧
      w.verifiers.card = v ∧ Exercised w R fs t) ↔ WithVerifiers x v R fs t := by
  constructor
  · rintro ⟨w, -, -, rfl, rfl, ready, verified⟩
    obtain ⟨enforce,D,hd,ds⟩ := (ready_iff w).mp ready
    exact ⟨card_le_card (show w.verifiers ⊆ w.users from subset_union_right), card_le_card enforce, card_le_card verified,
      D, hd, card_le_card ds, card_le_card (union_subset (Subset.trans ds subset_union_left)
        (Subset.trans verified subset_union_right)),
      (Nat.add_le_add_left (card_le_card (inter_subset_inter ds verified)) _).trans w.overlap.le⟩
  · rintro ⟨va,size,rv,D,hd,small,both,common⟩
    obtain ⟨sa,ai,ei,iu⟩ := ok
    obtain ⟨A,da,au,ha⟩ := exists_subsuperset_card_eq
      (union_subset (joint_subset sub D hd) ru) both (ai.trans iu)
    have ra := Subset.trans (show R ⊆ D ∪ R from subset_union_right) da
    obtain ⟨S,W,ds,rw',cs,cw,sw⟩ := assign_roles (Subset.trans subset_union_left da) ra
      (sa.trans ha.ge) (va.trans ha.ge) small rv (by rwa [ha])
    obtain ⟨I,ai',iu',hi⟩ := exists_subsuperset_card_eq au (ha.le.trans ai) iu
    obtain ⟨E,re,ei',he⟩ := exists_subsuperset_card_eq (Subset.trans ra ai') size (ei.trans hi.ge)
    have sa' : S ⊆ A := sw ▸ subset_union_left
    let w := realize U I A S E
    obtain ⟨valid,_,signers,_,required⟩ := realize_facts pop iu' ai' sa' ei'
    let z : Survey V := { w with verified := W.sort (· ≤ ·) }
    have sZ : z.signers = S := signers
    have vZ : z.verifiers = W := by simp [z,Survey.verifiers]
    have eZ : z.required = E := required
    have aZ : z.users = A := by rw [Survey.users,sZ,vZ,sw]
    refine ⟨z,⟨pop,iu',by rw [aZ]; exact ai',valid.2.2.2⟩,rfl,?_,vZ ▸ cw,
      (ready_iff _).mpr ?_,by rwa [vZ]⟩
    · rw [Survey.counts,aZ,sZ,eZ]
      change Counts.mk I.card _ _ _ = x
      rw [hi,ha,cs,he]
    · rw [sZ,eZ]
      exact ⟨re,D,hd,ds⟩

end NetworkPQC.Adoption
