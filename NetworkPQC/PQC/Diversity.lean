module

public import NetworkPQC.PQC.Common
public import NetworkPQC.PQC.Signature

@[expose] public section

/-!
# Coordinating alternatives across withdrawal groups

A policy change or provider outage can withdraw a whole group together.
Group membership is an explicit input to the theorems. No probabilistic
independence is assumed. Equality of a group never substitutes for
equality of the algorithm chosen.
-/

namespace NetworkPQC.PQC

inductive Family where
  | ml | slh | fn
  deriving DecidableEq, Repr

def Sig.family : Sig → Family
  | .ml44 | .ml65 | .ml87 => .ml
  | .slh _ _ => .slh
  | .fn512 | .fn1024 => .fn

namespace Common

open Finset

variable {A V G : Type*} [DecidableEq A] [DecidableEq V] [DecidableEq G]
  {U B : Finset A} {R : Finset V} {n : V → ℕ} {f : ℕ} {group : A → G}

def without (group : A → G) (X : Finset G) (B : Finset A) :=
  B.filter (fun a => group a ∉ X)

def Diverse (group : A → G) (f : ℕ) (B : Finset A) :=
  ∀ X : Finset G, X.card ≤ f → (without group X B).Nonempty

omit [DecidableEq A] in
theorem diverse_iff : Diverse group f B ↔ f < (B.image group).card := by
  rw [← tolerates_iff]
  constructor
  · intro h X hx
    obtain ⟨a,ha⟩ := h X hx
    obtain ⟨hb,keep⟩ := mem_filter.mp ha
    exact ⟨group a,mem_sdiff.mpr ⟨mem_image_of_mem _ hb,keep⟩⟩
  · intro h X hx
    obtain ⟨g,hg⟩ := h X hx
    obtain ⟨inside,keep⟩ := mem_sdiff.mp hg
    obtain ⟨a,ha,rfl⟩ := mem_image.mp inside
    exact ⟨a,mem_filter.mpr ⟨ha,keep⟩⟩

theorem planned_groups_iff (sub : B ⊆ U) (valid : ∀ v ∈ R, n v ≤ U.card) :
    (∃ offer, Counts U R n offer ∧ Diverse group f (shared B R offer)) ↔
      f < (B.image group).card ∧ ∀ v ∈ R, f < n v := by
  constructor
  · rintro ⟨offer,counts,ok⟩
    have lt := diverse_iff.mp ok
    refine ⟨lt.trans_le (card_le_card (image_mono group shared_subset)),fun v hv => ?_⟩
    rw [← (counts v hv).2]
    exact (lt.trans_le card_image_le).trans_le (card_le_card (shared_role hv))
  · rintro ⟨lb,room⟩
    obtain ⟨L,inside,size⟩ := exists_subset_card_eq (Nat.succ_le_of_lt lb)
    have rep (g : L) := mem_image.mp (inside g.property)
    let K := L.attach.image fun g => (rep g).choose
    have subK : K ⊆ B := by
      intro a ha
      obtain ⟨g,_,rfl⟩ := mem_image.mp ha
      exact (rep g).choose_spec.1
    have bound : K.card ≤ f + 1 := card_image_le.trans (card_attach.trans size).le
    obtain ⟨offer,counts,core⟩ := provision sub subK
      (fun v hv => ⟨bound.trans (room v hv),valid v hv⟩)
    refine ⟨offer,counts,diverse_iff.mpr ?_⟩
    have all : L ⊆ (shared B R offer).image group := by
      intro g hg
      let i : L := ⟨g,hg⟩
      have pick : (rep i).choose ∈ K := mem_image_of_mem _ (mem_attach L i)
      exact mem_image.mpr ⟨_,core pick,(rep i).choose_spec.2⟩
    exact size.ge.trans (card_le_card all)

theorem guaranteed_groups_iff (sub : B ⊆ U) (valid : ∀ v ∈ R, n v ≤ U.card) :
    (∀ offer, Counts U R n offer → Diverse group f (shared B R offer)) ↔
      ∀ X : Finset G, X.card ≤ f → gaps U R n < (without group X B).card := by
  have fixed (X : Finset G) :
      (∀ offer, Counts U R n offer → (without group X (shared B R offer)).Nonempty) ↔
        gaps U R n < (without group X B).card := by
    have small : without group X B ⊆ U := Subset.trans (filter_subset _ _) sub
    have eq (offer : V → Finset A) : without group X (shared B R offer) =
        shared (without group X B) R offer := by
      ext
      simp only [without,shared,mem_filter,and_assoc,and_left_comm,and_comm]
    simpa only [eq,tolerates_iff,Nat.zero_add,card_pos] using
      (guaranteed_iff (f := 0) small valid)
  exact ⟨fun h X hx => (fixed X).mp (fun S c => h S c X hx),
    fun h S c X hx => (fixed X).mpr (h X hx) S c⟩

end Common

end NetworkPQC.PQC
