module

public import NetworkPQC.Threshold.KnownSigners
public import NetworkPQC.Threshold.Counting

@[expose] public section

/-!
# Exact counts of signer completions

Keep the observed signers fixed. Count the placements of exactly m
additional signing identities that tolerate every allowed outage.
Group completions by their intersection with the unconfirmed identities
appearing on candidate paths, then count the unused positions by a
binomial coefficient. No distribution of placements or outages is assumed.
-/

namespace NetworkPQC.Adoption.KnownSigners

open Finset Threshold Threshold.Topology

variable {V : Type} [LinearOrder V] {U P X I S : Finset V}
  {Q : Finset V → Bool} {m t : ℕ} {ds : List (List (List V))}

/-- An exact count of m-element subsets with a prescribed intersection.
We must reject |X| > m before using natural subtraction. -/
def extensions (offPath m used : ℕ) : ℕ :=
  if used ≤ m then offPath.choose (m - used) else 0

theorem fiber (pu : P ⊆ U) (xp : X ⊆ P) :
    ((U.powersetCard m).filter (fun D => D ∩ P = X)).card =
      extensions (U \ P).card m X.card := by
  unfold extensions
  split
  · next le =>
      rw [← card_powersetCard]
      refine card_bij' (fun D _ => D \ P) (fun Y _ => Y ∪ X) ?_ ?_ ?_ ?_
      · intro D hD
        obtain ⟨mem,eq⟩ := mem_filter.mp hD
        obtain ⟨du,size⟩ := mem_powersetCard.mp mem
        have cut : D \ P = D \ X := by
          rw [← eq]
          ext v
          simp only [mem_sdiff,mem_inter]
          tauto
        have sub : X ⊆ D := eq ▸ inter_subset_left
        exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff du Subset.rfl,
          by rw [cut,card_sdiff_of_subset sub,size]⟩
      · intro Y hY
        obtain ⟨yu,size⟩ := mem_powersetCard.mp hY
        have sep : Disjoint Y X := disjoint_left.mpr
          fun _ a b => (mem_sdiff.mp (yu a)).2 (xp b)
        refine mem_filter.mpr ⟨mem_powersetCard.mpr
          ⟨union_subset (Subset.trans yu sdiff_subset) (Subset.trans xp pu),?_⟩,?_⟩
        · rw [card_union_of_disjoint sep,size,Nat.sub_add_cancel le]
        · ext v
          constructor
          · intro h
            obtain ⟨a,b⟩ := mem_inter.mp h
            exact (mem_union.mp a).resolve_left (fun y => (mem_sdiff.mp (yu y)).2 b)
          · exact fun h => mem_inter.mpr ⟨mem_union_right Y h,xp h⟩
      · intro D hD
        rw [← (mem_filter.mp hD).2]
        ext v
        simp only [mem_union,mem_inter,mem_sdiff]
        tauto
      · intro Y hY
        have yu := (mem_powersetCard.mp hY).1
        ext v
        constructor
        · intro h
          obtain ⟨a,b⟩ := mem_sdiff.mp h
          exact (mem_union.mp a).resolve_right (fun x => b (xp x))
        · exact fun h => mem_sdiff.mpr ⟨mem_union_left X h,(mem_sdiff.mp (yu h)).2⟩
  · next tooBig =>
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro D h
      obtain ⟨member,rfl⟩ := mem_filter.mp h
      exact tooBig ((card_le_card inter_subset_left).trans_eq (mem_powersetCard.mp member).2)

/-- A family of successful m-sets can be counted via any sufficient
subset P of the eligible IDs. The parts are disjoint even when paths overlap. -/
theorem sum_extensions (pu : P ⊆ U)
    (depends : ∀ D ⊆ U, Q D = Q (D ∩ P)) :
    ((U.powersetCard m).filter (fun D => Q D)).card =
      ∑ X ∈ P.powerset.filter (fun X => Q X), extensions (U \ P).card m X.card := by
  let A := (U.powersetCard m).filter fun D => Q D
  let B := P.powerset.filter fun X => Q X
  have maps : ∀ D ∈ A, D ∩ P ∈ B := by
    intro D h
    obtain ⟨member,ok⟩ := mem_filter.mp h
    rw [depends D (mem_powersetCard.mp member).1] at ok
    exact mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,ok⟩
  rw [card_eq_sum_card_fiberwise (f := fun D => D ∩ P) maps]
  apply sum_congr rfl
  intro X hX
  obtain ⟨mem,ok⟩ := mem_filter.mp hX
  rw [← fiber pu (mem_powerset.mp mem)]
  apply congrArg Finset.card
  ext D
  simp only [A,mem_filter]
  constructor
  · exact fun ⟨⟨hd,_⟩,eq⟩ => ⟨hd,eq⟩
  · rintro ⟨hd,eq⟩
    exact ⟨⟨hd,by rw [depends D (mem_powersetCard.mp hd).1,eq]; exact ok⟩,eq⟩

theorem relevant_subset : relevant I S ds ⊆ I \ S :=
  fun _ h => mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp h).1).2,(mem_sdiff.mp h).2⟩

/-- Project a completion to its relevant additions. All candidate sets
that it covers remain covered, including after an arbitrary outage. -/
theorem only_relevant (xu : X ⊆ I \ S) :
    meetsAll (S ∪ X) t ds = meetsAll (S ∪ (X ∩ relevant I S ds)) t ds := by
  have sub : S ∪ (X ∩ relevant I S ds) ⊆ S ∪ X :=
    union_subset subset_union_left (Subset.trans inter_subset_left subset_union_right)
  apply Bool.eq_iff_iff.mpr
  refine ⟨fun ok => meetsAll_iff.mpr ?_,meetsAll_mono sub⟩
  intro B hb size G hg
  obtain ⟨p,hp,live⟩ := meetsAll_iff.mp ok B (Subset.trans hb sub) size G hg
  refine ⟨p,hp,fun v hv => ?_⟩
  obtain ⟨present,good⟩ := mem_sdiff.mp (live hv)
  refine mem_sdiff.mpr ⟨?_,good⟩
  rcases mem_union.mp present with old | new
  · exact mem_union_left _ old
  obtain ⟨ps,member,rfl⟩ := List.mem_map.mp hg
  obtain ⟨path,used,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
  have occurs : v ∈ ds.flatten.flatten.toFinset :=
    List.mem_toFinset.mpr (List.mem_flatten.mpr
      ⟨path,List.mem_flatten.mpr ⟨ps,member,used⟩,List.mem_toFinset.mp hv⟩)
  obtain ⟨eligible,unknown⟩ := mem_sdiff.mp (xu new)
  exact mem_union_right _ (mem_inter.mpr ⟨new,mem_sdiff.mpr
    ⟨mem_inter.mpr ⟨occurs,eligible⟩,unknown⟩⟩)

/-- Reference implementation. This enumerates every size-m set of extra signers. -/
def totalPassing (I S : Finset V) (t : ℕ) (ds : List (List (List V))) (m : ℕ) :=
  (((I \ S).powersetCard m).filter fun X => meetsAll (S ∪ X) t ds).card

theorem total_eq :
    totalPassing I S t ds m =
      ∑ X ∈ choices I S t ds,
        extensions ((I \ S) \ relevant I S ds).card m X.card :=
  sum_extensions relevant_subset (fun _ sub => only_relevant sub)

/-- Compute a binomial coefficient by exact divisions along one row. -/
def binom (n k : ℕ) : ℕ :=
  (List.range k).foldl (fun a i => a * (n-i) / (i+1)) 1

theorem binom_eq (n k : ℕ) : binom n k = n.choose k := by
  induction k with
  | zero => simp [binom]
  | succ k ih =>
    unfold binom at *
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,ih,
      ← Nat.choose_succ_right_eq,Nat.mul_div_cancel _ (Nat.succ_pos k)]

def ways (n k : ℕ) : ℕ :=
  if k ≤ n then binom n (min k (n-k)) else 0

theorem ways_eq (n k : ℕ) : ways n k = n.choose k := by
  unfold ways
  split
  · next le =>
      rw [binom_eq]
      rcases min_choice k (n-k) with eq | eq
      · rw [eq]
      · rw [eq,Nat.choose_symm le]
  · next gt => exact (Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge gt)).symm

/-- Group the choices by the number of relevant identities used. At
most |P|+1 binomial coefficients are needed, independent of the number
of placements on the rest of the population. -/
def countPassing (I S : Finset V) (t : ℕ) (ds : List (List (List V))) (m : ℕ) : ℕ :=
  let P := relevant I S ds
  let C := choices I S t ds
  let offPath := (I \ S).card - P.card
  ∑ j ∈ range (P.card+1),
    (C.filter (fun X => X.card = j)).card * (if j ≤ m then ways offPath (m-j) else 0)

theorem countPassing_eq :
    countPassing I S t ds m = totalPassing I S t ds m := by
  rw [total_eq]
  let P := relevant I S ds
  let C := choices I S t ds
  have within : ∀ X ∈ C, X.card ∈ range (P.card+1) := by
    intro X hx
    exact mem_range.mpr (Nat.lt_succ_of_le (card_le_card (mem_powerset.mp (mem_filter.mp hx).1)))
  rw [← sum_fiberwise_of_maps_to (g := Finset.card) within]
  apply sum_congr rfl
  intro j _
  rw [sum_const_nat (m := if j ≤ m then ways ((I \ S).card - P.card) (m-j) else 0)]
  intro X hx
  rw [(mem_filter.mp hx).2,extensions,card_sdiff_of_subset relevant_subset,ways_eq]

/-- A positive numerator is exactly the coordinated threshold. -/
theorem positive_iff (si : S ⊆ I) (hm : S.card + m ≤ I.card) :
    0 < countPassing I S t ds m ↔ Chosen I S m t ds := by
  rw [countPassing_eq,totalPassing,card_pos]
  constructor
  · rintro ⟨X,hX⟩
    obtain ⟨mem,ok⟩ := mem_filter.mp hX
    obtain ⟨sub,size⟩ := mem_powersetCard.mp mem
    refine ⟨S ∪ X,subset_union_left,union_subset si (Subset.trans sub sdiff_subset),
      ?_,meetsAll_iff.mp ok⟩
    exact (card_union_le ..).trans (by rw [size])
  · rintro ⟨D,sd,di,bound,ok⟩
    obtain ⟨Y,dy,yi,size⟩ := exists_subsuperset_card_eq di bound hm
    have sy := Subset.trans sd dy
    refine ⟨Y \ S,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset_sdiff yi Subset.rfl,?_⟩,?_⟩⟩
    · rw [card_sdiff_of_subset sy,size]; omega
    · rw [Finset.union_sdiff_of_subset sy]
      exact meetsAll_mono dy (meetsAll_iff.mpr ok)

/-- A full numerator is exactly the guarantee for all completions. -/
theorem full_iff (si : S ⊆ I) :
    countPassing I S t ds m = ways (I \ S).card m ↔ All I S m t ds := by
  rw [countPassing_eq,totalPassing,ways_eq,← card_powersetCard,exact_iff]
  constructor
  · intro eq D sd di size
    have all := eq_of_subset_of_card_le (filter_subset _ _) eq.ge
    have member : D \ S ∈ (I \ S).powersetCard m := mem_powersetCard.mpr
      ⟨sdiff_subset_sdiff di Subset.rfl,by rw [card_sdiff_of_subset sd,← size]; omega⟩
    have ok := (mem_filter.mp (all.ge member)).2
    rw [Finset.union_sdiff_of_subset sd] at ok
    exact meetsAll_iff.mp ok
  · intro every
    apply congrArg Finset.card
    apply filter_true_of_mem
    intro X hx
    obtain ⟨xi,size⟩ := mem_powersetCard.mp hx
    have disj : Disjoint S X := disjoint_left.mpr fun _ a b => (mem_sdiff.mp (xi b)).2 a
    exact meetsAll_iff.mpr (every (S ∪ X) subset_union_left
      (union_subset si (Subset.trans xi sdiff_subset)) (by rw [card_union_of_disjoint disj,size]))


/-- The denominators and both rows of the six-AS figure, recomputed in
the kernel for zero through four additional signers. -/
theorem figure_counts :
    let pool : Finset ℕ := {1,2,3,4,5,6}
    let requests := [[[1,2],[1,3],[4]]]
    let counts := List.range 5
    counts.map (ways 4) = [1,4,6,4,1] ∧
    counts.map (countPassing pool {1,4} 1 requests) = [0,2,5,4,1] ∧
    counts.map (countPassing pool {2,4} 1 requests) = [0,1,3,3,1] := by
  decide +kernel

end NetworkPQC.Adoption.KnownSigners
