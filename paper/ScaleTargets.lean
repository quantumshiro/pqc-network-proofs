import StrataBounds

/-!
# Minimum additions for the 99.75 percent service target

A certificate uses just two stages, even for the million-node example.
The proof does not enumerate signer placements, orders or outage couplings.
-/

namespace Paper.Scale
open Finset Paper.Strata

set_option autoImplicit false

inductive Grouping where
  | independent | arbitrary
  deriving DecidableEq, Repr

def Grouping.den : Grouping → ℕ → ℕ
  | .independent, n => n*n
  | .arbitrary, n => n

def Grouping.num (g : Grouping) (c : Menu) (p : Plan) (n m : ℕ) :=
  match g with
  | .independent => points c p n m
  | .arbitrary => worst c n (p.k n m) (p.l n m)

variable {n m i j : ℕ} (g : Grouping) (c : Menu) (p : Plan)

theorem num_mono (step : i ≤ j) (cap : j ≤ 2*n) : g.num c p n i ≤ g.num c p n j := by
  cases g
  · exact points_mono c p step cap
  · obtain ⟨h,k⟩ := nested p step n
    cases c <;> simp only [Grouping.num, worst] <;> omega

/-- The two quantifiers keep uncertainty about the orders separate from
uncertainty about the sampled service window. -/
def target (P : Population n) (b : Basis) (cap : m ≤ 2*n) : Prop :=
  let hk := (quotas p cap).1
  let hl := (quotas p cap).2.1
  match g with
  | .independent => achieves P c (P.stage hk hl) b
  | .arbitrary => ∀ π, (P.left hk).Couples (P.right hl) π → achieves P c π b

theorem target_iff (P : Population n) (b : Basis) (cap : m ≤ 2*n) :
    target g c p P b cap ↔ b.num * g.den n ≤ b.den * g.num c p n m := by
  cases g
  · exact test_iff P c _ _ b
  · exact worst_test P c _ _ b

def reached (n a b m : ℕ) : Bool := decide (a * g.den n ≤ b * g.num c p n m)

/-- Check the domain, the candidate and its predecessor, including the
case in which no additional signatures are needed. -/
def boundary (n a b t : ℕ) : Bool :=
  decide (t ≤ 2*n) && reached g c p n a b t && (decide (t = 0) || !reached g c p n a b (t-1))

theorem boundary_iff {a b t : ℕ} (h : boundary g c p n a b t) (cap : m ≤ 2*n) :
    a * g.den n ≤ b * g.num c p n m ↔ t ≤ m := by
  simp only [boundary,reached,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,
    Bool.not_eq_true',decide_eq_false_iff_not] at h
  constructor
  · intro ok
    by_contra early
    rcases h.2 with zero|prev
    · omega
    · exact prev (ok.trans (Nat.mul_le_mul_left b (num_mono _ _ _ (by omega) (by omega))))
  · intro late
    exact h.1.2.trans (Nat.mul_le_mul_left b (num_mono g c p late cap))

inductive Size where
  | survey | large
  deriving DecidableEq, Repr

def Size.width : Size → ℕ | .survey => 151 | .large => 151000
def Size.fixed : Size → ℕ | .survey => 598 | .large => 598000
def Size.total : Size → ℕ | .survey => 1000 | .large => 1000000

/-- The first example uses the original installed set. -/
theorem original :
    ∃ P : Population 151, P.S = Ico 2 600 ∧ P.S ∪ P.G ∪ P.H = Ico 1 899 ∪ {999,1000} := by
  obtain ⟨G,H,l,r,a,b,d,g,h,eq⟩ := survey_groups
  exact ⟨⟨_,G,H,survey_fixed,l,r,a,b,d,g,h⟩,rfl,eq⟩

/-- A population with the stated cardinalities exists. The other ten
percent of the network need not be included in any sample space. -/
theorem populations (s : Size) :
    ∃ P : Population s.width, P.S.card = s.fixed ∧
      (P.S ∪ P.G ∪ P.H).card * 10 = 9 * s.total := by
  obtain ⟨S,G,H,f,count,l,r,a,b,d,g,h⟩ :=
    realize (n := s.width) (s := s.fixed) (by cases s <;> decide) (by cases s <;> decide)
  refine ⟨⟨S,G,H,f,l,r,a,b,d,g,h⟩,count,?_⟩
  change (S ∪ G ∪ H).card * 10 = _
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨h,d⟩),
    card_union_of_disjoint g,count,l,r]
  cases s <;> decide

/-- Entries in each triple use the order lead, alternate, trail. -/
def row : Size → Grouping → Basis → Menu → ℕ × ℕ × ℕ
  | .survey, .independent, .product, .either => (115, 154, 115)
  | .survey, .independent, .product, .first => (115, 229, 266)
  | .survey, .independent, .product, .both => (266, 263, 266)
  | .survey, .independent, .all, .either => (151, 288, 151)
  | .survey, .independent, .all, .first => (151, 301, 302)
  | .survey, .independent, .all, .both => (302, 302, 302)
  | .survey, .arbitrary, .product, .either => (115, 229, 115)
  | .survey, .arbitrary, .product, .first => (115, 229, 266)
  | .survey, .arbitrary, .product, .both => (266, 266, 266)
  | .survey, .arbitrary, .all, .either => (151, 301, 151)
  | .survey, .arbitrary, .all, .first => (151, 301, 302)
  | .survey, .arbitrary, .all, .both => (302, 302, 302)
  | .large, .independent, .product, .either => (114394, 153306, 114394)
  | .large, .independent, .product, .first => (114394, 228787, 265394)
  | .large, .independent, .product, .both => (265394, 262858, 265394)
  | .large, .independent, .all, .either => (150638, 287206, 150638)
  | .large, .independent, .all, .first => (150638, 301275, 301638)
  | .large, .independent, .all, .both => (301638, 301638, 301638)
  | .large, .arbitrary, .product, .either => (114394, 228787, 114394)
  | .large, .arbitrary, .product, .first => (114394, 228787, 265394)
  | .large, .arbitrary, .product, .both => (265394, 265394, 265394)
  | .large, .arbitrary, .all, .either => (150638, 301275, 150638)
  | .large, .arbitrary, .all, .first => (150638, 301275, 301638)
  | .large, .arbitrary, .all, .both => (301638, 301638, 301638)

def minimum (s : Size) (g : Grouping) (b : Basis) (c : Menu) (p : Plan) : ℕ :=
  let r := row s g b c
  match p with
  | .lead => r.1
  | .alternate => r.2.1
  | .trail => r.2.2

theorem certified (s : Size) (b : Basis) :
    boundary g c p s.width b.num b.den (minimum s g b c p) = true := by
  cases s <;> cases g <;> cases b <;> cases c <;> cases p <;> decide +kernel

/-- For every allowed stage, the test on the actual candidates agrees
with the threshold table. This proves both sufficiency and minimality. -/
theorem minimum_iff (s : Size) (P : Population s.width) (b : Basis) (cap : m ≤ 2*s.width) :
    target g c p P b cap ↔ minimum s g b c p ≤ m := by
  rw [target_iff]
  exact boundary_iff _ _ _ (certified g c p s b) cap

end Paper.Scale
