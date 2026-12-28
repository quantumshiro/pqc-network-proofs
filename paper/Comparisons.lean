import NetworkPQC.Threshold.Completions
import Mathlib.Data.Rat.Cast.Order
import Provision

/-!
# The two placement problems in the paper

The first comparison uses the finite structure-function average in
Marichal and Mathonet, arXiv:1209.3163, equation (5). The second uses
the vertex-deletion test of Misra, arXiv:2009.06063, Definition 2,
with a topological order for a directed graph in place of a forest.
-/
namespace Paper.Comparisons

open Finset
set_option autoImplicit false

section Signers
open NetworkPQC.Adoption NetworkPQC.Adoption.KnownSigners

variable {V : Type} [LinearOrder V] {U S : Finset V} {t m : ℕ}
  {ds : List (List (List V))}

/-- Structure function on additional signers. The outage budget also
applies to the already confirmed signers. -/
def works (S : Finset V) (t : ℕ) (ds : List (List (List V))) (X : Finset V) : Bool :=
  meetsAll (S ∪ X) t ds

theorem works_mono {X Y : Finset V} (sub : X ⊆ Y) (ok : works S t ds X) :
    works S t ds Y :=
  meetsAll_mono (union_subset_union Subset.rfl sub) ok

/-- At index i take the average over sets with exactly |R| - i
available components. Only indices 0 through |R| are used. -/
def tailMean (R : Finset V) (φ : Finset V → Bool) (i : ℕ) : ℚ :=
  (∑ X ∈ R.powersetCard (R.card - i), if φ X then (1 : ℚ) else 0) /
    R.card.choose (R.card - i)

/-- The exact numerator used by the survey gives the structural tail
in reverse order. No distribution on outages or placements is used. -/
theorem share_eq_tail (hm : m ≤ (U \ S).card) :
    (countPassing U S t ds m : ℚ) / ways (U \ S).card m =
      tailMean (U \ S) (works S t ds) ((U \ S).card - m) := by
  rw [tailMean, Nat.sub_sub_self hm, sum_boole, ways_eq, countPassing_eq]
  rfl

theorem tail_antitone {i j : ℕ} (ij : i ≤ j) (hj : j ≤ (U \ S).card) :
    tailMean (U \ S) (works S t ds) j ≤ tailMean (U \ S) (works S t ds) i := by
  have eval (q : ℕ) (h : q ≤ (U \ S).card) :
      tailMean (U \ S) (works S t ds) q =
        (countPassing U S t ds ((U \ S).card - q) : ℚ) /
          ways (U \ S).card ((U \ S).card - q) := by
    rw [share_eq_tail (Nat.sub_le ..), Nat.sub_sub_self h]
  have pos (q : ℕ) : 0 < (ways (U \ S).card ((U \ S).card - q) : ℚ) := by
    rw [Nat.cast_pos, ways_eq]
    exact Nat.choose_pos (Nat.sub_le ..)
  rw [eval j hj, eval i (ij.trans hj), div_le_div_iff₀ (pos j) (pos i),
      ← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_le]
  exact share_mono (Nat.sub_le_sub_left ij _)

omit [LinearOrder V] in
/-- The adjacent differences are the coordinates of the structural
signature in failure order. Their total is one under the two endpoint
conditions. The input is the Boolean structure, not component lifetimes. -/
theorem differences_sum {R : Finset V} {φ : Finset V → Bool}
    (empty : φ ∅ = false) (full : φ R = true) :
    ∑ i ∈ range R.card, (tailMean R φ i - tailMean R φ (i+1)) = 1 := by
  rw [sum_range_sub' (tailMean R φ)]
  simp [tailMean, powersetCard_self, filter_singleton, full, empty]

/-- First row of the six-AS example, in order of increasing i. -/
theorem example_tail :
    (List.range 5).map (tailMean ({2,3,5,6} : Finset ℕ)
      (works {1,4} 1 [[[1,2],[1,3],[4]]])) = [1, 1, 5/6, 1/2, 0] := by
  decide +kernel

end Signers

section Pairing
open Paper.Provision

variable {M B : Finset ℕ} {G : Graph} {D k z : ℕ}

/-- A topological numbering of the subgraph induced by W. -/
def Acyclic (W : Finset ℕ) (G : Graph) : Prop :=
  ∃ rank : ℕ → ℕ, ∀ x ∈ W, ∀ y ∈ W, (x,y) ∈ G → rank x < rank y

/-- Use arbitrary vertex faults, including faults outside B. -/
def DirectedFT (M : Finset ℕ) (G : Graph) (B : Finset ℕ) (z : ℕ) : Prop :=
  ∀ F ⊆ M, F.card ≤ z → Acyclic (M \ (B \ F)) G

/-- Removing precedence requirements from a paired sender need not
remove its incoming feeds. It has no outgoing precedence left, so
removing the vertex entirely gives the same test for cycles. -/
theorem hits_iff_acyclic : Hits M G B ↔ Acyclic (M \ B) G := by
  constructor
  · intro hit
    obtain ⟨rank, _, _, before⟩ := ordering hit (Subset.refl M)
    exact ⟨rank, fun x hx y hy e =>
      before x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1 e (mem_sdiff.mp hx).2⟩
  · rintro ⟨rank, before⟩ X sub obstruction
    by_contra miss
    have inside : X ⊆ M \ B := fun x hx =>
      mem_sdiff.mpr ⟨sub hx, fun hb => miss ⟨x, hx, hb⟩⟩
    obtain ⟨x, hx, last⟩ := X.exists_max_image rank obstruction.1
    obtain ⟨y, hy, e⟩ := obstruction.2 x hx
    exact (before x (inside hx) y (inside hy) e).not_ge (last y hy)

theorem flexible_iff_directedFT (h : Proper M G) (cap : 1 ≤ k) (sub : B ⊆ M) :
    Flexible M G B D k z ↔ DirectedFT M G B z := by
  constructor
  · intro ok F _ size
    have plan := ok (B ∩ F) inter_subset_left ((card_le_card inter_subset_right).trans size)
    have eq : B \ (B ∩ F) = B \ F := by ext x; simp
    rw [eq] at plan
    exact hits_iff_acyclic.mp ((placement_iff h cap).mp plan)
  · intro fault L lb size
    exact (placement_iff h cap).mpr
      (hits_iff_acyclic.mpr (fault L (lb.trans sub) size))

theorem fixed_iff_acyclic (h : Proper M G) (cap : 1 ≤ k) (loss : 1 ≤ z) :
    Fixed M G B D k z ↔ Acyclic M G := by
  rw [fixed_iff h cap loss, hits_iff_acyclic, sdiff_empty]

/-- Two opposite feeds are enough to distinguish the order of the
quantifiers, for any delay bound and any positive batch capacity. -/
theorem two_sites (D : ℕ) (cap : 1 ≤ k) :
    Flexible {1,2} [(1,2),(2,1)] {1,2} D k 1 ∧
      ¬ Fixed {1,2} [(1,2),(2,1)] {1,2} D k 1 := by
  have h : Proper {1,2} [(1,2),(2,1)] := by
    intro x y e
    simp at e
    rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  rw [flexible_iff_directedFT h cap (Subset.refl _), fixed_iff_acyclic h cap le_rfl]
  constructor
  · intro F sub size
    rw [Finset.sdiff_sdiff_eq_self sub]
    refine ⟨fun _ => 0, ?_⟩
    intro x hx y hy e
    exact ((h e).2.2 (card_le_one.mp size x hx y hy)).elim
  · rintro ⟨rank, before⟩
    exact (before 1 (by decide) 2 (by decide) (by decide)).not_ge
      (before 2 (by decide) 1 (by decide) (by decide)).le

end Pairing
end Paper.Comparisons
