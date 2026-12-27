module

public import NetworkPQC.SSH.Negotiation
public import Mathlib.Data.Finset.Prod

@[expose] public section

/-!
# SSH algorithm compatibility across client and server populations

One fixed effective proposal per endpoint, including a single composite
host-key choice. A profile is eligible when that host algorithm and at
least one of two distinct hybrid key exchanges are offered. Count client
and server roles separately. Success here means KEXINIT compatibility
under a restricted client offer, before the trust and signature checks.
-/

namespace NetworkPQC.SSH.Fleet

open Finset

inductive Kind where
  | unavailable
  | mlOnly
  | snOnly
  | both
  deriving DecidableEq, Repr

def classify : Bool → Bool → Kind
  | true,true => .both
  | true,false => .mlOnly
  | false,true => .snOnly
  | false,false => .unavailable

def ml (a : Offer) : Prop := a.advertises ⟨.mlkem768x25519,.mldsa44Ed25519⟩
def sn (a : Offer) : Prop := a.advertises ⟨.sntrup761x25519,.mldsa44Ed25519⟩

instance (a : Offer) : Decidable (ml a) := by unfold ml Offer.advertises; infer_instance
instance (a : Offer) : Decidable (sn a) := by unfold sn Offer.advertises; infer_instance

def kind (a : Offer) := classify (decide (ml a)) (decide (sn a))

def canMatch (a b : Offer) := ((a.restricted hardened).choose b).isSome

theorem canMatch_iff (a b : Offer) :
    canMatch a b = true ↔ (ml a ∧ ml b) ∨ (sn a ∧ sn b) := by
  rw [canMatch,Offer.trimmed_iff]
  constructor
  · rintro ⟨⟨k,h⟩,x,y,pass⟩
    cases k <;> cases h <;> simp [hardened_iff,Kex.hybrid,Host.composite] at pass
    · exact Or.inl ⟨x,y⟩
    · exact Or.inr ⟨x,y⟩
  · rintro (⟨x,y⟩|⟨x,y⟩)
    · exact ⟨⟨.mlkem768x25519,.mldsa44Ed25519⟩,x,y,rfl⟩
    · exact ⟨⟨.sntrup761x25519,.mldsa44Ed25519⟩,x,y,rfl⟩

theorem kinds_iff (a b : Offer) :
    canMatch a b = true ↔ kind a ≠ .unavailable ∧ kind b ≠ .unavailable ∧
      ¬ ((kind a = .mlOnly ∧ kind b = .snOnly) ∨ (kind a = .snOnly ∧ kind b = .mlOnly)) := by
  have table (x y u v : Bool) :
      ((x = true ∧ u = true) ∨ (y = true ∧ v = true)) ↔
        classify x y ≠ .unavailable ∧ classify u v ≠ .unavailable ∧
          ¬ ((classify x y = .mlOnly ∧ classify u v = .snOnly) ∨
            (classify x y = .snOnly ∧ classify u v = .mlOnly)) := by
    cases x <;> cases y <;> cases u <;> cases v <;> decide
  simp only [canMatch_iff,kind,← table,decide_eq_true_eq]

variable {C S : Type} [DecidableEq C] [DecidableEq S]

def group (U : Finset C) (c : C → Offer) (k : Kind) : Finset C :=
  U.filter fun i => kind (c i) = k

def eligible (U : Finset C) (c : C → Offer) : Finset C :=
  U.filter fun i => kind (c i) ≠ .unavailable

def pairs (U : Finset C) (V : Finset S) (c : C → Offer) (s : S → Offer) :=
  (U ×ˢ V).filter fun p => canMatch (c p.1) (s p.2)

variable (U : Finset C) (V : Finset S) (c : C → Offer) (s : S → Offer)

omit [DecidableEq C] in
theorem apart : Disjoint (group U c .mlOnly) (group U c .snOnly) := by
  rw [Finset.disjoint_left]
  intro i a b
  exact Kind.noConfusion ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2)

omit [DecidableEq C] [DecidableEq S] in
theorem sub_eligible {k : Kind} (h : k ≠ .unavailable) :
    group U c k ⊆ eligible U c := by
  intro i hi
  obtain ⟨hi,eq⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,by rwa [eq]⟩

theorem pairs_eq :
    pairs U V c s =
    (eligible U c ×ˢ eligible V s) \
      ((group U c .mlOnly ×ˢ group V s .snOnly) ∪
       (group U c .snOnly ×ˢ group V s .mlOnly)) := by
  ext ⟨i,j⟩
  simp only [pairs,eligible,group,mem_filter,mem_product,mem_sdiff,mem_union,kinds_iff]
  grind

/-- The two missing rectangles are disjoint. This identity holds even
when one side is empty or an endpoint lacks the composite host method. -/
theorem pair_count :
    (pairs U V c s).card +
      (group U c .mlOnly).card * (group V s .snOnly).card +
      (group U c .snOnly).card * (group V s .mlOnly).card =
        (eligible U c).card * (eligible V s).card := by
  have d := Finset.disjoint_product.mpr
    (Or.inl (apart U c) : Disjoint (group U c .mlOnly) (group U c .snOnly) ∨
      Disjoint (group V s .snOnly) (group V s .mlOnly))
  rw [pairs_eq,Nat.add_assoc,← card_product,← card_product,← card_product,
    ← card_union_of_disjoint d]
  exact card_sdiff_add_card_eq_card (union_subset
    (product_subset_product (sub_eligible _ _ (by decide)) (sub_eligible _ _ (by decide)))
    (product_subset_product (sub_eligible _ _ (by decide)) (sub_eligible _ _ (by decide))))

end NetworkPQC.SSH.Fleet
