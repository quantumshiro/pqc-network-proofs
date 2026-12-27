module

public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# Common usable algorithms under partial adoption

U is the catalogue of considered algorithms. B ⊆ U is the subset that
fits all independent constraints such as bytes and local policy. Each
required participant v offers n(v) algorithms from U. The names can be
correlated arbitrarily. We prove the entire attainable range of common
names, then quantify over the removal of up to f algorithm identities.
-/

namespace NetworkPQC.PQC.Common

open Finset

variable {A V : Type*} [DecidableEq A] [DecidableEq V]
  {U B K : Finset A} {R : Finset V} {n : V → ℕ} {offer : V → Finset A}
  {k f : ℕ}

def shared (B : Finset A) (R : Finset V) (offer : V → Finset A) :=
  B.filter fun a => ∀ v ∈ R, a ∈ offer v

def Counts (U : Finset A) (R : Finset V) (n : V → ℕ) (offer : V → Finset A) :=
  ∀ v ∈ R, offer v ⊆ U ∧ (offer v).card = n v

/-- Total number of missing participant-algorithm pairs. -/
def gaps (U : Finset A) (R : Finset V) (n : V → ℕ) :=
  ∑ v ∈ R, (U.card - n v)

omit [DecidableEq V] in
theorem shared_subset : shared B R offer ⊆ B := filter_subset _ _

omit [DecidableEq V] in
theorem shared_role {v : V} (hv : v ∈ R) : shared B R offer ⊆ offer v :=
  fun _ ha => (mem_filter.mp ha).2 v hv

theorem shared_insert {v : V} (fresh : v ∉ R) (S : Finset A) :
    shared B (insert v R) (Function.update offer v S) =
      shared (B ∩ S) R offer := by
  ext a
  simp only [shared,mem_filter,mem_inter,forall_mem_insert,Function.update_self]
  have ne (i : V) (hi : i ∈ R) : i ≠ v := fun eq => fresh (eq ▸ hi)
  simp only [and_assoc]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun i => forall_congr' fun hi => by rw [Function.update_of_ne (ne i hi)]

theorem lower (sub : B ⊆ U) (count : Counts U R n offer) :
    B.card ≤ (shared B R offer).card + gaps U R n := by
  induction R using Finset.induction_on generalizing B with
  | empty => simp [shared,gaps]
  | @insert v R fresh ih =>
    obtain ⟨inside,size⟩ := count v (mem_insert_self _ _)
    have rest := ih (B := B ∩ offer v) (Subset.trans inter_subset_left sub)
      (fun i hi => count i (mem_insert_of_mem hi))
    have eq : shared B (insert v R) offer = shared (B ∩ offer v) R offer := by
      simpa using (shared_insert (B := B) (offer := offer) fresh (offer v))
    have missed : B \ offer v ⊆ U \ offer v := sdiff_subset_sdiff sub Subset.rfl
    have bound := card_le_card missed
    rw [card_sdiff_of_subset inside,size] at bound
    have split := card_sdiff_add_card_inter B (offer v)
    rw [eq,gaps,sum_insert fresh]
    unfold gaps at rest
    omega

/-- Every specified subset K satisfying the two counting constraints
can be realized as the exact common set. Allocate omissions among
B ∖ K first, then fill out each participant's offer to its stated size. -/
theorem realize (sub : B ⊆ U) (kb : K ⊆ B)
    (sizes : ∀ v ∈ R, K.card ≤ n v ∧ n v ≤ U.card)
    (cover : B.card ≤ K.card + gaps U R n) :
    ∃ offer, Counts U R n offer ∧ shared B R offer = K := by
  induction R using Finset.induction_on generalizing B with
  | empty =>
    have eq := eq_of_subset_of_card_le kb (by simpa [gaps] using cover)
    exact ⟨fun _ => ∅,by simp [Counts],by simp [shared,eq]⟩
  | @insert v R fresh ih =>
    obtain ⟨enough,cap⟩ := sizes v (mem_insert_self _ _)
    obtain ⟨T,dis,tcard⟩ := exists_subset_card_eq
      (min_le_right (U.card - n v) (B \ K).card)
    have tb : T ⊆ B := Subset.trans dis sdiff_subset
    have ku : K ⊆ U \ T := by
      intro a ha
      exact mem_sdiff.mpr ⟨sub (kb ha),fun h => (mem_sdiff.mp (dis h)).2 ha⟩
    have room : n v ≤ (U \ T).card := by
      rw [card_sdiff_of_subset (Subset.trans tb sub)]
      omega
    obtain ⟨S,ks,su,sc⟩ := exists_subsuperset_card_eq ku enough room
    have remaining : B ∩ S ⊆ B \ T := by
      intro a ha
      exact mem_sdiff.mpr ⟨(mem_inter.mp ha).1,
        (mem_sdiff.mp (su (mem_inter.mp ha).2)).2⟩
    have bound := card_le_card remaining
    rw [card_sdiff_of_subset tb] at bound
    rw [card_sdiff_of_subset kb] at tcard
    rw [gaps,sum_insert fresh] at cover
    obtain ⟨offer,counts,exactly⟩ := ih (B := B ∩ S)
      (Subset.trans inter_subset_left sub) (subset_inter kb ks)
      (fun i hi => sizes i (mem_insert_of_mem hi)) (by unfold gaps; omega)
    refine ⟨Function.update offer v S,?_,(shared_insert fresh S).trans exactly⟩
    intro i hi
    rcases mem_insert.mp hi with rfl | h
    · rw [Function.update_self]
      exact ⟨Subset.trans su sdiff_subset,sc⟩
    · rw [Function.update_of_ne (show i ≠ v from fun eq => fresh (eq ▸ h))]
      exact counts i h

theorem attainable_iff (sub : B ⊆ U) (valid : ∀ v ∈ R, n v ≤ U.card) :
    (∃ offer, Counts U R n offer ∧ (shared B R offer).card = k) ↔
      B.card ≤ k + gaps U R n ∧ k ≤ B.card ∧ ∀ v ∈ R, k ≤ n v := by
  constructor
  · rintro ⟨offer,count,rfl⟩
    refine ⟨lower sub count,card_le_card shared_subset,fun v hv => ?_⟩
    rw [← (count v hv).2]
    exact card_le_card (shared_role hv)
  · rintro ⟨missing,small,cap⟩
    obtain ⟨K,kb,size⟩ := exists_subset_card_eq small
    obtain ⟨offer,count,eq⟩ := realize sub kb
      (fun v hv => ⟨size.le.trans (cap v hv),valid v hv⟩) (by rwa [size])
    exact ⟨offer,count,by rwa [eq]⟩


/-- Every participant can be provisioned with at least this particular
common core. The remaining choices can be made independently. -/
theorem provision (sub : B ⊆ U) (kb : K ⊆ B)
    (sizes : ∀ v ∈ R, K.card ≤ n v ∧ n v ≤ U.card) :
    ∃ offer, Counts U R n offer ∧ K ⊆ shared B R offer := by
  have available (v : V) (hv : v ∈ R) :=
    exists_subsuperset_card_eq (Subset.trans kb sub) (sizes v hv).1 (sizes v hv).2
  let S := fun v => if h : v ∈ R then (available v h).choose else ∅
  have spec (v : V) (hv : v ∈ R) : K ⊆ S v ∧ S v ⊆ U ∧ (S v).card = n v := by
    simp only [S,dite_eq_left hv]
    exact (available v hv).choose_spec
  exact ⟨S,fun v hv => (spec v hv).2,fun _ ha =>
    mem_filter.mpr ⟨kb ha,fun v hv => (spec v hv).1 ha⟩⟩

/-- The lower bound is attained, including when the participant quotas
force no common algorithm at all. -/
theorem minimum_attained (sub : B ⊆ U) (valid : ∀ v ∈ R, n v ≤ U.card) :
    ∃ offer, Counts U R n offer ∧ (shared B R offer).card = B.card - gaps U R n := by
  obtain ⟨S,h,_⟩ := provision sub (empty_subset B) (n := n)
    (fun v hv => ⟨Nat.zero_le _,valid v hv⟩)
  refine (attainable_iff sub valid).mpr ⟨by omega,by omega,fun v hv => ?_⟩
  have ub := card_le_card (shared_role (offer := S) (B := B) hv)
  rw [(h v hv).2] at ub
  have := lower sub h
  omega

/-- Withdraw at most f named algorithms globally. Names need not be
independent and this does not model the removal of entire families. -/
def Tolerates (C : Finset A) (f : ℕ) :=
  ∀ X : Finset A, X.card ≤ f → (C \ X).Nonempty

theorem tolerates_iff : Tolerates B f ↔ f < B.card := by
  constructor
  · intro h
    exact Nat.lt_of_not_ge fun le => by simpa using h B le
  · intro lt X small
    have := le_card_sdiff X B
    exact card_pos.mp (by omega)

/-- With coordination the smallest quota and the candidate set suffice. -/
theorem planned_iff (sub : B ⊆ U) (valid : ∀ v ∈ R, n v ≤ U.card) :
    (∃ offer, Counts U R n offer ∧ Tolerates (shared B R offer) f) ↔
      f < B.card ∧ ∀ v ∈ R, f < n v := by
  constructor
  · rintro ⟨S,h,ok⟩
    have lt := tolerates_iff.mp ok
    refine ⟨lt.trans_le (card_le_card shared_subset),fun v hv => ?_⟩
    rw [← (h v hv).2]
    exact lt.trans_le (card_le_card (shared_role hv))
  · rintro ⟨enough,room⟩
    obtain ⟨K,kb,size⟩ := exists_subset_card_eq (Nat.succ_le_of_lt enough)
    obtain ⟨S,h,ok⟩ := provision sub kb
      (fun v hv => ⟨size.le.trans (room v hv),valid v hv⟩)
    exact ⟨S,h,tolerates_iff.mpr (size.ge.trans (card_le_card ok))⟩

/-- With only the counts known, the condition has to work for every
arrangement. If it fails there is a compatible arrangement that fails. -/
theorem guaranteed_iff (sub : B ⊆ U) (valid : ∀ v ∈ R, n v ≤ U.card) :
    (∀ offer, Counts U R n offer → Tolerates (shared B R offer) f) ↔
      f + gaps U R n < B.card := by
  constructor
  · intro h
    obtain ⟨S,count,size⟩ := minimum_attained sub valid
    have := tolerates_iff.mp (h S count)
    omega
  · intro lt S h
    have := lower sub h
    exact tolerates_iff.mpr (by omega)

theorem uniform_iff {d : ℕ} (sub : B ⊆ U) (valid : d ≤ U.card) :
    (∀ offer, Counts U R (fun _ => d) offer → Tolerates (shared B R offer) f) ↔
      f + R.card * (U.card - d) < B.card := by
  rw [guaranteed_iff sub (fun _ _ => valid),gaps,sum_const_nat (m := U.card - d)
    (fun _ _ => rfl)]

end NetworkPQC.PQC.Common
