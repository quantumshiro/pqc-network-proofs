import Prefixes

/-!
# One coupling of two orders for every quota pair

For groups of the same positive size, couple just the ranks of two
distinguished signers. The full permutations remain uniform marginally.
For each allowed pair of ranks, every pair of completions has equal mass.
Ranks start at zero. Neither coupling depends on the prefix lengths.
-/

namespace Paper.RankCoupling

open Finset Paper.Probability Paper.Prefixes Paper.Strata
set_option autoImplicit false

variable {V : Type} [LinearOrder V] {G H : Finset V} {a b : V} {n i j k l : ℕ}

private theorem in_order (ha : a ∈ G) {o : List V} (ho : o ∈ (orderLaw G).states) : a ∈ o := by
  rw [← List.mem_toFinset, (mem_orders.mp (show o ∈ orders G from ho)).2]
  exact ha

theorem rank_lt (ha : a ∈ G) (g : G.card = n) {o : List V}
    (ho : o ∈ (orderLaw G).states) : o.idxOf a < n :=
  (List.idxOf_lt_length_of_mem (in_order ha ho)).trans_eq
    ((order_length (show o ∈ orders G from ho)).trans g)

theorem pick_iff (ha : a ∈ G) {o : List V} (ho : o ∈ (orderLaw G).states) (k : ℕ) :
    a ∈ pick k o ↔ o.idxOf a < k := by
  rw [pick, List.mem_toFinset, List.mem_take_iff_idxOf_lt (in_order ha ho)]

theorem rank_cdf (ha : a ∈ G) (g : G.card = n) (hk : k ≤ n) :
    (orderLaw G).prob (fun o => decide (o.idxOf a < k)) = (k : ℚ) / n := by
  have bound := hk.trans_eq g.symm
  calc
    _ = (orderLaw G).prob (fun o => decide (a ∈ pick k o)) :=
      Law.prob_congr _ fun _ ho => by simp only [pick_iff ha ho]
    _ = _ := by
      rw [prefix_prob bound (fun X => decide (a ∈ X)), draw_prob ha bound, g]

/-- A half-open rank interval. Natural subtraction also handles a
lower endpoint past the upper endpoint. -/
theorem rank_interval (ha : a ∈ G) (g : G.card = n) (i : ℕ) (hk : k ≤ n) :
    (orderLaw G).prob (fun o => decide (i ≤ o.idxOf a ∧ o.idxOf a < k)) =
      ((k-i : ℕ) : ℚ) / n := by
  rw [show k-i = k-min k i by omega, Nat.cast_sub (min_le_left k i), sub_div,
    eq_sub_iff_add_eq, ← rank_cdf ha g hk, ← rank_cdf ha g ((min_le_left k i).trans hk)]
  unfold Law.prob
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro o _
  by_cases top : o.idxOf a < k
  · by_cases low : o.idxOf a < i
    · simp [top, low, Nat.not_le.mpr low]
    · simp [top, low, Nat.le_of_not_lt low]
  · simp [top]

theorem rank_prob (ha : a ∈ G) (g : G.card = n) (hi : i < n) :
    (orderLaw G).prob (fun o => decide (o.idxOf a = i)) = 1 / (n : ℚ) := by
  have interval := rank_interval ha g i (show i+1 ≤ n from hi)
  simp only [Nat.add_sub_cancel_left, Nat.cast_one] at interval
  rw [← interval]
  apply Law.prob_congr
  intro o _
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  omega

def partner (rev : Bool) (n i : ℕ) : ℕ := if rev then n-1-i else i

private theorem partner_lt (rev : Bool) (hi : i < n) : partner rev n i < n := by
  unfold partner
  split <;> omega

private theorem swap (rev : Bool) (hi : i < n) (hj : j < n) :
    j = partner rev n i ↔ i = partner rev n j := by
  unfold partner
  split <;> omega

/-! Each allowed rank class has probability 1/n in the opposite group.
Multiplying the product weights in that class by n restores every row
and every column, including the distribution of all other signers. -/

private def weight (rev : Bool) (n : ℕ) (G H : Finset V) (a b : V)
    (z : List V × List V) : ℚ :=
  if z.2.idxOf b = partner rev n (z.1.idxOf a) then
    (orderLaw G).mass z.1 * n * (orderLaw H).mass z.2
  else 0

private theorem row (rev : Bool) (ha : a ∈ G) (hb : b ∈ H) (g : G.card = n) (h : H.card = n)
    {o : List V} (ho : o ∈ (orderLaw G).states) :
    ∑ p ∈ (orderLaw H).states, weight rev n G H a b (o,p) = (orderLaw G).mass o := by
  have inside := partner_lt rev (rank_lt ha g ho)
  have nz : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc
    _ = (orderLaw G).mass o * n * (orderLaw H).prob
        (fun p => decide (p.idxOf b = partner rev n (o.idxOf a))) := by
      simp only [Law.prob, mul_sum, mul_ite, mul_zero, decide_eq_true_eq, weight]
    _ = _ := by rw [rank_prob hb h inside, mul_assoc, mul_one_div_cancel nz, mul_one]

private theorem column (rev : Bool) (ha : a ∈ G) (hb : b ∈ H) (g : G.card = n) (h : H.card = n)
    {p : List V} (hp : p ∈ (orderLaw H).states) :
    ∑ o ∈ (orderLaw G).states, weight rev n G H a b (o,p) = (orderLaw H).mass p := by
  rw [← row rev hb ha h g hp]
  apply sum_congr rfl
  intro o ho
  simp only [weight, swap rev (rank_lt ha g ho) (rank_lt hb h hp)]
  split <;> ring

def link (rev : Bool) (ha : a ∈ G) (hb : b ∈ H) (g : G.card = n) (h : H.card = n) :
    Law (List V × List V) where
  states := (orderLaw G).states ×ˢ (orderLaw H).states
  mass := weight rev n G H a b
  nonneg z hz := by
    obtain ⟨ho,hp⟩ := mem_product.mp hz
    unfold weight
    split
    · exact mul_nonneg (mul_nonneg ((orderLaw G).nonneg _ ho) (Nat.cast_nonneg _))
        ((orderLaw H).nonneg _ hp)
    · exact le_rfl
  total := by
    rw [sum_product]
    exact (sum_congr rfl fun _ ho => row rev ha hb g h ho).trans (orderLaw G).total

/-- Both full permutation marginals are uniform, for every event.
The common state space includes the pairs given zero mass. -/
theorem couples (rev : Bool) (ha : a ∈ G) (hb : b ∈ H) (g : G.card = n) (h : H.card = n) :
    (orderLaw G).Couples (orderLaw H) (link rev ha hb g h) := by
  refine ⟨rfl,?_,?_⟩
  · intro E
    simp only [Law.prob, link, sum_product]
    apply sum_congr rfl
    intro o ho
    by_cases ok : E o
    · simpa only [ok, ite_true] using row rev ha hb g h ho
    · simp [ok]
  · intro F
    simp only [Law.prob, link, sum_product]
    rw [sum_comm]
    apply sum_congr rfl
    intro p hp
    by_cases ok : F p
    · simpa only [ok, ite_true] using column rev ha hb g h hp
    · simp [ok]

/-- On the product of the two sets of orders, each admissible pair
has the same mass. No other information about a permutation is used. -/
theorem link_mass (rev : Bool) (ha : a ∈ G) (hb : b ∈ H) (g : G.card = n) (h : H.card = n)
    (z : List V × List V) :
    (link rev ha hb g h).mass z =
      if z.2.idxOf b = partner rev n (z.1.idxOf a) then
        (n : ℚ) / ((n.factorial : ℚ) * n.factorial)
      else 0 := by
  simp only [link, weight, order_mass, g, h, one_div_mul_eq_div, mul_one_div, div_mul_eq_div_div]

/-- For any test of the two ranks we can substitute the specified
rank relation and integrate over just the first order. -/
theorem joint_rank (rev : Bool) (ha : a ∈ G) (hb : b ∈ H) (g : G.card = n) (h : H.card = n)
    (E : ℕ → ℕ → Bool) :
    (link rev ha hb g h).prob (fun z => E (z.1.idxOf a) (z.2.idxOf b)) =
      (orderLaw G).prob (fun o => E (o.idxOf a) (partner rev n (o.idxOf a))) := by
  rw [← (couples rev ha hb g h).left]
  apply sum_congr rfl
  intro z _
  by_cases agree : z.2.idxOf b = partner rev n (z.1.idxOf a)
  · simp only [agree]
  · simp [link_mass, agree]

private theorem joint_prefix (rev : Bool) (ha : a ∈ G) (hb : b ∈ H)
    (g : G.card = n) (h : H.card = n) (k l : ℕ) :
    (link rev ha hb g h).prob (fun z => decide (a ∈ pick k z.1) && decide (b ∈ pick l z.2)) =
      (orderLaw G).prob (fun o => decide (o.idxOf a < k ∧ partner rev n (o.idxOf a) < l)) := by
  rw [← joint_rank rev ha hb g h (fun i j => decide (i < k ∧ j < l))]
  apply Law.prob_congr
  intro z hz
  rw [(couples rev ha hb g h).states] at hz
  obtain ⟨ho,hp⟩ := mem_product.mp hz
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, pick_iff ha ho, pick_iff hb hp]

theorem same_prefixes (ha : a ∈ G) (hb : b ∈ H) (g : G.card = n) (h : H.card = n)
    (hk : k ≤ n) (hl : l ≤ n) :
    (link false ha hb g h).prob (fun z => decide (a ∈ pick k z.1) && decide (b ∈ pick l z.2)) =
      (min k l : ℕ) / (n : ℚ) := by
  have bound : min k l ≤ n := (min_le_min hk hl).trans (min_le_left _ _)
  rw [joint_prefix, ← rank_cdf ha g bound]
  apply Law.prob_congr
  intro o _
  simp [partner]

/-- The numerator is truncated natural subtraction, i.e. max(0,k+l-n). -/
theorem opposite_prefixes (ha : a ∈ G) (hb : b ∈ H) (g : G.card = n) (h : H.card = n)
    (hk : k ≤ n) (hl : l ≤ n) :
    (link true ha hb g h).prob (fun z => decide (a ∈ pick k z.1) && decide (b ∈ pick l z.2)) =
      (k+l-n : ℕ) / (n : ℚ) := by
  rw [joint_prefix, show k+l-n = k-(n-l) by omega, ← rank_interval ha g (n-l) hk]
  apply Law.prob_congr
  intro o _
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  simp only [partner, ite_true]
  omega

/-- The two order laws are chosen once, before the quantifiers over
the two quotas. Both include the whole permutations as outcomes. -/
theorem simultaneous (ha : a ∈ G) (hb : b ∈ H) (g : G.card = n) (h : H.card = n) :
    ∃ same opposite, (orderLaw G).Couples (orderLaw H) same ∧
      (orderLaw G).Couples (orderLaw H) opposite ∧
      ∀ k l : ℕ, k ≤ n → l ≤ n →
        let both := fun z : List V × List V =>
          decide (a ∈ pick k z.1) && decide (b ∈ pick l z.2)
        same.prob both = (min k l : ℕ) / (n : ℚ) ∧
        opposite.prob both = (k+l-n : ℕ) / (n : ℚ) :=
  ⟨link false ha hb g h, link true ha hb g h, couples false ha hb g h, couples true ha hb g h,
    fun _ _ hk hl => ⟨same_prefixes ha hb g h hk hl,opposite_prefixes ha hb g h hk hl⟩⟩

section Projection

/-! The distribution at one pair of quotas can be used wherever the
analysis requires a coupling of the two fixed-size subset laws. -/

variable {π : Law (List V × List V)}

def picks (k l : ℕ) (z : List V × List V) := (pick k z.1,pick l z.2)

private theorem maps (c : (orderLaw G).Couples (orderLaw H) π)
    (hk : k ≤ G.card) (hl : l ≤ H.card) :
    ∀ z ∈ π.states, picks k l z ∈ (draw G k hk).states ×ˢ (draw H l hl).states := by
  intro z hz
  rw [c.states] at hz
  obtain ⟨left,right⟩ := mem_product.mp hz
  exact mem_product.mpr ⟨pick_mem hk left,pick_mem hl right⟩

def atQuotas (c : (orderLaw G).Couples (orderLaw H) π)
    (hk : k ≤ G.card) (hl : l ≤ H.card) : Law (Finset V × Finset V) where
  states := (draw G k hk).states ×ˢ (draw H l hl).states
  mass w := ∑ z ∈ π.states with picks k l z = w, π.mass z
  nonneg _ _ := sum_nonneg fun _ hz => π.nonneg _ (mem_filter.mp hz).1
  total := (sum_fiberwise_of_maps_to (g := picks k l) (maps c hk hl) π.mass).trans π.total

theorem atQuotas_prob (c : (orderLaw G).Couples (orderLaw H) π)
    (hk : k ≤ G.card) (hl : l ≤ H.card) (E : Finset V × Finset V → Bool) :
    (atQuotas c hk hl).prob E = π.prob (fun z => E (picks k l z)) := by
  rw [Law.prob, Law.prob, ← sum_fiberwise_of_maps_to (g := picks k l) (maps c hk hl)]
  apply sum_congr rfl
  intro w _
  by_cases yes : E w
  · rw [ite_eq_left yes]
    apply sum_congr rfl
    intro z hz
    simp only [(mem_filter.mp hz).2, yes, ite_true]
  · rw [ite_eq_right yes]
    symm
    apply sum_eq_zero
    intro z hz
    simp [(mem_filter.mp hz).2, yes]

theorem atQuotas_couples (c : (orderLaw G).Couples (orderLaw H) π)
    (hk : k ≤ G.card) (hl : l ≤ H.card) :
    (draw G k hk).Couples (draw H l hl) (atQuotas c hk hl) := by
  refine ⟨rfl,?_,?_⟩
  · intro E
    rw [atQuotas_prob]
    exact (c.left (fun o => E (pick k o))).trans (prefix_prob hk E)
  · intro F
    rw [atQuotas_prob]
    exact (c.right (fun o => F (pick l o))).trans (prefix_prob hl F)

end Projection

end Paper.RankCoupling
