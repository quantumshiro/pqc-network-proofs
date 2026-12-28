import Strata
import Mathlib.Data.List.Permutation

/-!
# Reusing one random rollout order at every quota

The draw is a permutation of the entire eligible group. A stage reads a
prefix of that draw. Its marginal law is the fixed-quota law from Strata,
and the sets at increasing quotas are nested for every realization.
-/

namespace Paper.Prefixes

open Finset Paper.Probability Paper.Strata
set_option autoImplicit false

variable {V : Type} [LinearOrder V] {G H X : Finset V} {o : List V} {k l : ℕ}

/-- Sorting merely supplies a starting list for enumeration. -/
def orders (G : Finset V) : Finset (List V) :=
  (G.sort (· ≤ ·)).permutations'.toFinset

theorem mem_orders : o ∈ orders G ↔ o.Nodup ∧ o.toFinset = G := by
  rw [orders, List.mem_toFinset, List.mem_permutations']
  have sorted := G.sort_nodup (· ≤ ·)
  constructor
  · intro perm
    refine ⟨perm.nodup_iff.mpr sorted, ?_⟩
    ext v
    rw [List.mem_toFinset, perm.mem_iff, mem_sort]
  · rintro ⟨nd,eq⟩
    apply (List.perm_ext_iff_of_nodup nd sorted).mpr
    intro v
    rw [mem_sort, ← eq, List.mem_toFinset]

theorem order_length (ho : o ∈ orders G) : o.length = G.card := by
  obtain ⟨nd,eq⟩ := mem_orders.mp ho
  rw [← eq, List.toFinset_card_of_nodup nd]

theorem orders_card (G : Finset V) : (orders G).card = G.card.factorial := by
  have perm := List.permutations_perm_permutations' (G.sort (· ≤ ·))
  have nd := perm.nodup_iff.mp (List.nodup_permutations _ (G.sort_nodup (· ≤ ·)))
  rw [orders, List.toFinset_card_of_nodup nd, ← perm.length_eq,
    List.length_permutations, length_sort]

def orderLaw (G : Finset V) : Law (List V) :=
  Law.uniform (orders G) (card_pos.mp (by rw [orders_card]; exact Nat.factorial_pos _))

def pick (k : ℕ) (o : List V) : Finset V := (o.take k).toFinset

theorem pick_mono {i j : ℕ} (step : i ≤ j) (o : List V) : pick i o ⊆ pick j o := by
  intro v hv
  apply List.mem_toFinset.mpr
  apply (List.take_prefix i (o.take j)).subset
  rw [List.take_take, min_eq_left step]
  exact List.mem_toFinset.mp hv

theorem pick_mem (hk : k ≤ G.card) (ho : o ∈ orders G) :
    pick k o ∈ G.powersetCard k := by
  obtain ⟨nd,eq⟩ := mem_orders.mp ho
  apply mem_powersetCard.mpr
  constructor
  · intro v hv
    rw [← eq, List.mem_toFinset]
    exact List.mem_of_mem_take (List.mem_toFinset.mp hv)
  · rw [pick, List.toFinset_card_of_nodup ((List.take_sublist k o).nodup nd),
      List.length_take, order_length ho, min_eq_left hk]

private theorem split_order (k : ℕ) (ho : o ∈ orders G) :
    (o.take k, o.drop k) ∈ orders (pick k o) ×ˢ orders (G \ pick k o) := by
  obtain ⟨nd,eq⟩ := mem_orders.mp ho
  have parts : (o.take k ++ o.drop k).Nodup := by rwa [List.take_append_drop]
  obtain ⟨front,back,apart⟩ := List.nodup_append.mp parts
  have disj : Disjoint (o.take k).toFinset (o.drop k).toFinset :=
    disjoint_left.mpr fun v a b => apart v (List.mem_toFinset.mp a) v (List.mem_toFinset.mp b) rfl
  have union : (o.take k).toFinset ∪ (o.drop k).toFinset = G := by
    rw [← List.toFinset_append, List.take_append_drop, eq]
  refine mem_product.mpr ⟨mem_orders.mpr ⟨front,rfl⟩,mem_orders.mpr ⟨back,?_⟩⟩
  rw [pick, ← union, union_sdiff_cancel_left disj]

private theorem join_order {u v : List V} (sub : X ⊆ G)
    (hu : u ∈ orders X) (hv : v ∈ orders (G \ X)) : u ++ v ∈ orders G := by
  obtain ⟨ndu,left⟩ := mem_orders.mp hu
  obtain ⟨ndv,right⟩ := mem_orders.mp hv
  have sep : Disjoint u.toFinset v.toFinset := by rw [left,right]; exact disjoint_sdiff
  have apart : u.Disjoint v := List.disjoint_left.mpr fun _ a b =>
    disjoint_left.mp sep (List.mem_toFinset.mpr a) (List.mem_toFinset.mpr b)
  apply mem_orders.mpr
  exact ⟨ndu.append ndv apart, by rw [List.toFinset_append, left, right, union_sdiff_of_subset sub]⟩

/-- Splitting after k places bijects each fiber with an order on the
chosen set and an order on its complement. The empty parts are allowed. -/
theorem prefix_fiber (hx : X ∈ G.powersetCard k) :
    ((orders G).filter (fun o => pick k o = X)).card =
      k.factorial * (G.card-k).factorial := by
  obtain ⟨sub,size⟩ := mem_powersetCard.mp hx
  calc
    _ = (orders X ×ˢ orders (G \ X)).card := by
      refine card_bij' (fun o _ => (o.take k,o.drop k)) (fun z _ => z.1 ++ z.2) ?_ ?_ ?_ ?_
      · intro o ho
        obtain ⟨mem,eq⟩ := mem_filter.mp ho
        rw [← eq]
        exact split_order k mem
      · rintro ⟨u,v⟩ huv
        obtain ⟨hu,hv⟩ := mem_product.mp huv
        have len : u.length = k := (order_length hu).trans size
        refine mem_filter.mpr ⟨join_order sub hu hv,?_⟩
        rw [pick, ← len, List.take_left]
        exact (mem_orders.mp hu).2
      · intro o _
        exact List.take_append_drop k o
      · rintro ⟨u,v⟩ huv
        have len : u.length = k := (order_length (mem_product.mp huv).1).trans size
        simp only [← len, List.take_left, List.drop_left]
    _ = _ := by rw [card_product, orders_card, orders_card, card_sdiff_of_subset sub, size]

theorem order_mass (G : Finset V) (o : List V) :
    (orderLaw G).mass o = 1 / (G.card.factorial : ℚ) := by
  simp [orderLaw, Law.uniform, Law.fromWeights, orders_card]

omit [LinearOrder V] in
theorem draw_mass (hk : k ≤ G.card) (X : Finset V) :
    (draw G k hk).mass X = 1 / (G.card.choose k : ℚ) := by
  simp [draw, Law.uniform, Law.fromWeights]

private theorem normalize {n k : ℕ} (hk : k ≤ n) :
    ((k.factorial * (n-k).factorial : ℕ) : ℚ) * (1 / (n.factorial : ℚ)) =
      1 / (n.choose k : ℚ) := by
  have split := Nat.choose_mul_factorial_mul_factorial hk
  rw [Nat.mul_assoc] at split
  rw [← split, Nat.cast_mul (n.choose k), ← mul_div_assoc, mul_one]
  have nz : ((k.factorial * (n-k).factorial : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
  simpa only [one_mul] using mul_div_mul_right (1 : ℚ) (n.choose k) nz

/-- Integrating any subset statistic over the order law gives the
uniform fixed-quota average. This includes k = 0 and k = |G|. -/
theorem prefix_expectation (hk : k ≤ G.card) (f : Finset V → ℚ) :
    ∑ o ∈ (orderLaw G).states, (orderLaw G).mass o * f (pick k o) =
      ∑ X ∈ (draw G k hk).states, (draw G k hk).mass X * f X := by
  have maps : ∀ o ∈ orders G, pick k o ∈ G.powersetCard k := fun _ => pick_mem hk
  change ∑ o ∈ orders G, (orderLaw G).mass o * f (pick k o) =
    ∑ X ∈ G.powersetCard k, (draw G k hk).mass X * f X
  rw [← sum_fiberwise_of_maps_to (g := pick k) maps]
  apply sum_congr rfl
  intro X hx
  calc
    _ = ∑ _o ∈ (orders G).filter (fun o => pick k o = X), 1 / (G.card.factorial : ℚ) * f X :=
      sum_congr rfl fun _ ho => by rw [(mem_filter.mp ho).2, order_mass]
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, prefix_fiber hx, ← mul_assoc, normalize hk, draw_mass]

theorem prefix_prob (hk : k ≤ G.card) (E : Finset V → Bool) :
    (orderLaw G).prob (fun o => E (pick k o)) = (draw G k hk).prob E := by
  simpa only [Law.prob, mul_ite, mul_one, mul_zero] using
    prefix_expectation hk (fun X => if E X then 1 else 0)

private theorem product_average {I J : Type} (μ : Law I) (ν : Law J) (E : I × J → Bool) :
    (μ.product ν).prob E = ∑ i ∈ μ.states, μ.mass i * ν.prob (fun j => E (i,j)) := by
  simp only [Law.prob, Law.product, sum_product, mul_sum, mul_ite, mul_zero]

/-- The two permutations are independent. No independence is required
between different prefix lengths of the same permutation. -/
theorem pair_prob (hk : k ≤ G.card) (hl : l ≤ H.card) (E : Finset V × Finset V → Bool) :
    ((orderLaw G).product (orderLaw H)).prob (fun z => E (pick k z.1,pick l z.2)) =
      (pair G H k l hk hl).prob E := by
  rw [pair, product_average, product_average]
  rw [← prefix_expectation hk (fun X => (draw H l hl).prob (fun Y => E (X,Y)))]
  apply sum_congr rfl
  intro o _
  exact congrArg ((orderLaw G).mass o * ·) (prefix_prob hl (fun Y => E (pick k o,Y)))

section Stages

open Paper.Comparisons

variable {S : Finset V} {t i j : ℕ} {ds : List (List (List V))}

def stage (S : Finset V) (t : ℕ) (ds : List (List (List V))) (k l : ℕ)
    (z : List V × List V) : Bool :=
  works S t ds (pick k z.1 ∪ pick l z.2)

theorem stage_prob (S : Finset V) (t : ℕ) (ds : List (List (List V)))
    (hk : k ≤ G.card) (hl : l ≤ H.card) :
    ((orderLaw G).product (orderLaw H)).prob (stage S t ds k l) =
      (pair G H k l hk hl).prob (fun z => works S t ds (z.1 ∪ z.2)) :=
  pair_prob hk hl (fun z => works S t ds (z.1 ∪ z.2))

theorem stage_mono (ik : i ≤ k) (jl : j ≤ l) (z : List V × List V)
    (ok : stage S t ds i j z) : stage S t ds k l z :=
  works_mono (union_subset_union (pick_mono ik z.1) (pick_mono jl z.2)) ok

/-- These comparisons only require that the same orders be used at
both stages. They also hold for dependent or nonuniform order laws. -/
theorem stage_step (μ : Law (List V × List V)) (S : Finset V) (t : ℕ)
    (ds : List (List (List V))) (ik : i ≤ k) (jl : j ≤ l) :
    let early := stage S t ds i j
    let late := stage S t ds k l
    μ.prob early ≤ μ.prob late ∧
    μ.prob (fun z => early z && late z) = μ.prob early ∧
    μ.prob (fun z => !early z && late z) = μ.prob late - μ.prob early := by
  intro early late
  have step : ∀ z, early z → late z := stage_mono ik jl
  refine ⟨μ.mono fun z _ => step z, μ.prob_congr ?_, eq_sub_iff_add_eq.mpr ?_⟩
  · intro z _
    by_cases h : early z
    · simp [h,step z h]
    · simp [h]
  · unfold Law.prob
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro z _
    by_cases h : early z
    · simp [h,step z h]
    · simp [h]

/-- For nondecreasing quotas, success by time m has the same probability
as success at m. The latter can be computed on fixed-size subsets. -/
theorem reached_by (S : Finset V) (t : ℕ) (ds : List (List (List V)))
    {K L : ℕ → ℕ} (left : Monotone K) (right : Monotone L) (m : ℕ)
    (hk : K m ≤ G.card) (hl : L m ≤ H.card) :
    ((orderLaw G).product (orderLaw H)).prob (fun z =>
      (List.range (m+1)).any fun a => stage S t ds (K a) (L a) z) =
      (pair G H (K m) (L m) hk hl).prob (fun z => works S t ds (z.1 ∪ z.2)) := by
  rw [← stage_prob S t ds hk hl]
  apply Law.prob_congr
  intro z _
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true]
  constructor
  · rintro ⟨a,ha,h⟩
    have am := Nat.le_of_lt_succ (List.mem_range.mp ha)
    exact stage_mono (left am) (right am) z h
  · exact fun h => ⟨m,List.mem_range.mpr (Nat.lt_succ_self m),h⟩

end Stages

end Paper.Prefixes
