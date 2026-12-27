module

public import NetworkPQC.SSH.Algorithms.Coverage

@[expose] public section

/-!
# Sharp KEX payload targets

An exact common sntrup name is sufficient to attain the lower envelope.
An additional common ML-KEM/X25519 name attains the one-group reserve.
Other available exact names and their priorities are unrestricted.
-/

namespace NetworkPQC.SSH.Algorithms

def target (budget : Lengths) : Plan := ⟨budget,∅⟩

theorem usable_iff (g : Plan) (m : Method) :
    g.usable m = true ↔ m.hybrid = true ∧ m.group ∉ g.withdrawn ∧
      (m.payload .mldsa44Ed25519).init ≤ g.budget.init ∧
      (m.payload .mldsa44Ed25519).reply ≤ g.budget.reply := by
  simp [Plan.usable,and_assoc]

namespace Menu

def shared (c s : Menu) (m : Method) : Prop := m ∈ c.methods ∧ m ∈ s.methods

variable {c s : Menu} {g : Plan} {m : Method}

theorem mem_common : m ∈ c.common s g ↔ c.shared s m ∧ g.usable m = true := by
  simp [common,shared,and_assoc]

theorem one_group_iff (c s : Menu) (g : Plan) :
    (∀ X : Finset Group, X.card ≤ 1 → ((c.restrict (g.remove X)).choose s).isSome = true) ↔
      c.compatibleHost s ∧
      Group.mlkem ∈ (c.common s g).image Method.group ∧
      Group.sntrup ∈ (c.common s g).image Method.group := by
  have sub : (c.common s g).image Method.group ⊆ ({.mlkem,.sntrup} : Finset Group) := by
    intro x hx
    obtain ⟨k,mem,rfl⟩ := Finset.mem_image.mp hx
    have hybrid := ((usable_iff _ _).mp (mem_common.mp mem).2).1
    rw [Method.hybrid,decide_eq_true_eq] at hybrid
    cases eq : k.group <;> simp_all
  rw [survives_iff]
  refine and_congr Iff.rfl ?_
  have two : ({.mlkem,.sntrup} : Finset Group).card = 2 := by decide
  constructor
  · intro enough
    rw [Finset.eq_of_subset_of_card_le sub (two.le.trans enough)]
    simp
  · rintro ⟨ml,sn⟩
    have sup : ({.mlkem,.sntrup} : Finset Group) ⊆ (c.common s g).image Method.group := by
      simp [Finset.insert_subset_iff,ml,sn]
    rw [Finset.Subset.antisymm sub sup,two]
    decide

theorem minimum_iff (sn : c.shared s (.base .sntrup761x25519)) (b : Lengths) :
    ((c.restrict (target b)).choose s).isSome = true ↔
      c.compatibleHost s ∧ 1195 ≤ b.init ∧ 4966 ≤ b.reply := by
  rw [available_iff]
  refine and_congr Iff.rfl ?_
  constructor
  · rintro ⟨k,mem⟩
    obtain ⟨hybrid,_,i,r⟩ := (usable_iff _ _).mp (mem_common.mp mem).2
    have lower : 1195 ≤ (k.payload .mldsa44Ed25519).init ∧
        4966 ≤ (k.payload .mldsa44Ed25519).reply := by
      revert hybrid
      rcases k with (_|_|_)|_|_|_ <;> decide +kernel
    exact ⟨lower.1.trans i,lower.2.trans r⟩
  · rintro ⟨i,r⟩
    exact ⟨_,mem_common.mpr ⟨sn,(usable_iff _ _).mpr ⟨rfl,by simp [target],i,r⟩⟩⟩

/-- With both exact X25519 hybrids in common, withdrawing any one KEM
family costs precisely 26 more INIT and 49 more REPLY payload bytes. -/
theorem reserve_iff (sn : c.shared s (.base .sntrup761x25519))
    (ml : c.shared s (.base .mlkem768x25519)) (b : Lengths) :
    (∀ X : Finset Group, X.card ≤ 1 →
      ((c.restrict ((target b).remove X)).choose s).isSome = true) ↔
      c.compatibleHost s ∧ 1221 ≤ b.init ∧ 5015 ≤ b.reply := by
  rw [one_group_iff]
  refine and_congr Iff.rfl ?_
  constructor
  · rintro ⟨present,_⟩
    obtain ⟨k,mem,eq⟩ := Finset.mem_image.mp present
    obtain ⟨_,_,i,r⟩ := (usable_iff _ _).mp (mem_common.mp mem).2
    have lower : 1221 ≤ (k.payload .mldsa44Ed25519).init ∧
        5015 ≤ (k.payload .mldsa44Ed25519).reply := by
      revert eq
      rcases k with (_|_|_)|_|_|_ <;> decide +kernel
    exact ⟨lower.1.trans i,lower.2.trans r⟩
  · rintro ⟨i,r⟩
    have useML : (target b).usable (.base .mlkem768x25519) = true :=
      (usable_iff _ _).mpr ⟨rfl,by simp [target],i,r⟩
    have useSN : (target b).usable (.base .sntrup761x25519) = true :=
      (usable_iff _ _).mpr ⟨rfl,by simp [target],(by decide : 1195 ≤ 1221).trans i,
        (by decide : 4966 ≤ 5015).trans r⟩
    exact ⟨Finset.mem_image_of_mem Method.group (mem_common.mpr ⟨ml,useML⟩),
      Finset.mem_image_of_mem Method.group (mem_common.mpr ⟨sn,useSN⟩)⟩

end Menu

end NetworkPQC.SSH.Algorithms
