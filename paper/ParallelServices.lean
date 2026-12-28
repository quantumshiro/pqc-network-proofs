import ScaleAvailability
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Prod.Lex.Basic

/-!
# Simultaneous coverage of disjoint services

The sample space is the finite product of local outcomes. The conjunction
is checked by the original route checker on the union of the tagged routes.
Independence is an assumption on the joint law, separate from disjointness
of the AS names. With fixed marginals we also characterize every attainable
rational joint success probability.
-/

namespace Paper.ParallelServices

open Finset Paper.Probability Paper.Scale Paper.Strata NetworkPQC.Adoption
  NetworkPQC.Threshold NetworkPQC.Threshold.Topology

set_option autoImplicit false

section Products

variable {I : Type} [DecidableEq I] [Fintype I] {Ω : I → Type}
  (μ : ∀ i, Law (Ω i)) (E : ∀ i, Ω i → Bool)

/-- Independent local outcomes with arbitrary, possibly different finite laws. -/
def independent : Law (∀ i, Ω i) where
  states := Fintype.piFinset fun i => (μ i).states
  mass z := ∏ i, (μ i).mass (z i)
  nonneg z hz := prod_nonneg fun i _ => (μ i).nonneg _ (Fintype.mem_piFinset.mp hz i)
  total := by
    rw [← prod_univ_sum (fun i => (μ i).states) (fun i => (μ i).mass)]
    simp only [Law.total, prod_const_one]

def every (z : ∀ i, Ω i) : Bool := decide (∀ i, E i (z i) = true)

omit [DecidableEq I] in
theorem every_iff (z : ∀ i, Ω i) :
    every E z = true ↔ ∀ i, E i (z i) = true := by rw [every, decide_eq_true_eq]

/-- The probability follows by distributing the finite product over the
sums, with the local mass set to zero on outcomes that fail their test. -/
theorem independent_prob :
    (independent μ).prob (every E) = ∏ i, (μ i).prob (E i) := by
  unfold Law.prob
  rw [prod_univ_sum (fun i => (μ i).states)
    (fun i z => if E i z then (μ i).mass z else 0)]
  apply sum_congr rfl
  intro z _
  by_cases ok : ∀ i, E i (z i) = true
  · rw [show every E z = true from decide_eq_true ok]
    simp only [ite_true, independent, ok]
  · rw [show every E z = false from decide_eq_false ok, ite_eq_right (by decide : ¬false = true)]
    obtain ⟨i, bad⟩ := not_forall.mp ok
    exact (prod_eq_zero (mem_univ i) (ite_eq_right bad)).symm

/-- Equality of the full marginal laws, including events other than service. -/
def Marginals (π : Law (∀ i, Ω i)) : Prop :=
  ∀ i (F : Ω i → Bool), π.prob (fun z => F (z i)) = (μ i).prob F

theorem independent_marginals : Marginals μ (independent μ) := by
  intro i F
  let mask : ∀ j, Ω j → Bool := fun j x => if h : j = i then F (h ▸ x) else true
  have eq : (fun z : ∀ j, Ω j => F (z i)) = every mask := by
    funext z
    rw [Bool.eq_iff_iff, every, decide_eq_true_eq]
    constructor
    · intro pass j
      by_cases h : j = i
      · subst j
        simpa [mask] using pass
      · simp only [mask, dite_eq_right h]
    · intro h
      simpa [mask] using h i
  rw [eq, independent_prob, prod_eq_single i]
  · simp [mask]
  · intro j _ ne
    simpa only [mask, dite_eq_right ne, Law.prob, ite_true] using (μ j).total
  · exact fun no => (no (mem_univ i)).elim

private def pass (s : Finset I) (z : ∀ i, Ω i) := decide (∀ i ∈ s, E i (z i) = true)

private theorem pass_univ : pass E univ = every E := by
  funext z
  rw [Bool.eq_iff_iff, every_iff]
  simp [pass]

/-- A Bonferroni bound on a single, arbitrary joint law. -/
theorem joint_lower (π : Law (∀ i, Ω i)) :
    max 0 (1 - ∑ i, (1 - π.prob (fun z => E i (z i)))) ≤ π.prob (every E) := by
  have bound (s : Finset I) :
      1 - ∑ i ∈ s, (1 - π.prob (fun z => E i (z i))) ≤ π.prob (pass E s) := by
    induction s using Finset.induction_on with
    | empty => simp [pass, Law.prob, π.total]
    | insert i s hi ih =>
      have step : pass E (insert i s) = fun z => E i (z i) && pass E s z := by
        funext z
        rw [Bool.eq_iff_iff]
        simp only [pass, decide_eq_true_eq, forall_mem_insert, Bool.and_eq_true]
      rw [step, sum_insert hi]
      have lower := (le_max_right _ _).trans (π.frechet (fun z => E i (z i)) (pass E s)).1
      linarith only [lower, ih]
  apply max_le (π.bounds _).1
  rw [← pass_univ]
  exact bound univ

theorem marginal_lower (π : Law (∀ i, Ω i)) (h : Marginals μ π) :
    max 0 (1 - ∑ i, (1 - (μ i).prob (E i))) ≤ π.prob (every E) := by
  simpa only [h _ _] using joint_lower E π

end Products

section Range

/-- Push a finite law through a map that may identify several outcomes. -/
private def push {A B : Type} [DecidableEq B] (ν : Law A) (f : A → B) : Law B where
  states := ν.states.image f
  mass y := ∑ x ∈ ν.states with f x = y, ν.mass x
  nonneg _ _ := sum_nonneg fun _ hx => ν.nonneg _ (mem_filter.mp hx).1
  total := (sum_fiberwise_of_maps_to (g := f)
    (fun _ hx => mem_image_of_mem f hx) ν.mass).trans ν.total

private theorem push_prob {A B : Type} [DecidableEq B] (ν : Law A) (f : A → B)
    (E : B → Bool) : (push ν f).prob E = ν.prob (fun x => E (f x)) := by
  have maps : ∀ x ∈ ν.states, f x ∈ ν.states.image f := fun _ hx => mem_image_of_mem f hx
  rw [Law.prob, Law.prob, ← sum_fiberwise_of_maps_to (g := f) maps]
  apply sum_congr rfl
  intro y _
  change (if E y then ∑ x ∈ ν.states with f x = y, ν.mass x else 0) = _
  trans ∑ x ∈ ν.states with f x = y, if E y then ν.mass x else 0
  · rw [sum_ite_irrel, sum_const_zero]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

variable {I : Type} [DecidableEq I] [Fintype I] {Ω : I → Type}
  (μ : ∀ i, Law (Ω i)) (E : ∀ i, Ω i → Bool)

/-- To attain x on the enlarged set, give the old intersection its smallest
feasible probability at least x. Couple that event to the fresh coordinate by
the two-event construction, then overwrite just the fresh coordinate. -/
private theorem attain (s : Finset I) (x : ℚ) (lo : 0 ≤ x) (hi : x ≤ 1)
    (budget : 1 - ∑ i ∈ s, (1 - (μ i).prob (E i)) ≤ x)
    (caps : ∀ i ∈ s, x ≤ (μ i).prob (E i)) :
    ∃ π, Marginals μ π ∧ π.prob (pass E s) = x := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    refine ⟨independent μ, independent_marginals μ, ?_⟩
    have one : x = 1 := le_antisymm hi (by simpa using budget)
    simp [pass, Law.prob, Law.total, one]
  | insert i s hi' ih =>
    let y := max x (1 - ∑ j ∈ s, (1 - (μ j).prob (E j)))
    have nn (j : I) (_ : j ∈ s) : 0 ≤ 1 - (μ j).prob (E j) :=
      sub_nonneg.mpr ((μ j).bounds _).2
    have ycap (j : I) (hj : j ∈ s) : y ≤ (μ j).prob (E j) := by
      apply max_le (caps j (mem_insert_of_mem hj))
      linarith only [single_le_sum nn hj]
    obtain ⟨π,marg,hπ⟩ := ih y (lo.trans (le_max_left ..))
      (max_le hi (sub_le_self _ (sum_nonneg nn))) (le_max_right ..) ycap
    have range : max 0 (π.prob (pass E s) + (μ i).prob (E i) - 1) ≤ x ∧
        x ≤ min (π.prob (pass E s)) ((μ i).prob (E i)) := by
      rw [hπ]
      refine ⟨max_le lo ?_, le_min (le_max_left ..) (caps i (mem_insert_self ..))⟩
      rw [sum_insert hi'] at budget
      unfold y
      cases max_choice x (1 - ∑ j ∈ s, (1 - (μ j).prob (E j))) with
      | inl h => rw [h]; linarith only [((μ i).bounds (E i)).2]
      | inr h => rw [h]; linarith only [budget]
    obtain ⟨σ,hσ,eq⟩ := (π.joint_range (μ i) (pass E s) (E i) x).mpr range
    let replace := fun z : (∀ j, Ω j) × Ω i => Function.update z.1 i z.2
    refine ⟨push σ replace, ?_, ?_⟩
    · intro j F
      rw [push_prob]
      by_cases same : j = i
      · subst j
        simpa only [replace, Function.update_self] using hσ.right F
      · simp only [replace, Function.update_of_ne same]
        exact (hσ.left fun z => F (z j)).trans (marg j F)
    · rw [push_prob, ← eq]
      apply Law.prob_congr
      intro z _
      have prior : ∀ j ∈ s, replace z j = z.1 j := by
        intro j hj
        exact Function.update_of_ne (show j ≠ i from fun he => hi' (he ▸ hj)) z.2 z.1
      rw [Bool.eq_iff_iff]
      simp only [pass, decide_eq_true_eq, forall_mem_insert, Bool.and_eq_true]
      rw [and_comm, show replace z i = z.2 from Function.update_self ..]
      exact and_congr_left fun _ => forall_congr' fun j =>
        forall_congr' fun hj => by rw [prior j hj]

/-- Sharp range for heterogeneous services over all rational finite
joint laws with the given full marginals, including zero-rate events. -/
theorem joint_range (x : ℚ) :
    (∃ π, Marginals μ π ∧ π.prob (every E) = x) ↔
      max 0 (1 - ∑ i, (1 - (μ i).prob (E i))) ≤ x ∧
      x ≤ 1 ∧ ∀ i, x ≤ (μ i).prob (E i) := by
  constructor
  · rintro ⟨π,marg,rfl⟩
    refine ⟨marginal_lower μ E π marg, (π.bounds _).2, fun i => ?_⟩
    rw [← marg i]
    exact π.mono fun _ _ h => (every_iff _ _).mp h i
  · rintro ⟨low,hi,caps⟩
    obtain ⟨lo,budget⟩ := max_le_iff.mp low
    rw [← pass_univ]
    exact attain μ E univ x lo hi budget fun i _ => caps i

end Range

section Common

variable {d : ℕ} {V : Type} (i : Fin d) (μ : Law V)

/-- The same local outcome occurs at every service. Choosing a coordinate
is possible for any nonempty network and makes the map injective. -/
def diagonal : V ↪ (Fin d → V) where
  toFun z _ := z
  inj' _ _ eq := congrFun eq i

def simultaneous : Law (Fin d → V) where
  states := μ.states.map (diagonal i)
  mass z := μ.mass (z i)
  nonneg z hz := by
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hz
    exact μ.nonneg _ hx
  total := by
    rw [sum_map]
    exact μ.total

theorem simultaneous_prob (F : (Fin d → V) → Bool) :
    (simultaneous i μ).prob F = μ.prob (fun z => F (fun _ => z)) := by
  unfold Law.prob simultaneous
  simp only [sum_map]
  rfl

theorem simultaneous_marginals :
    Marginals (fun _ : Fin d => μ) (simultaneous i μ) := by
  intro j F
  exact simultaneous_prob i μ (fun z => F (z j))

end Common

section Disjoint

variable {d : ℕ}

/-- A local ASN cannot refer to an AS of a different service. -/
abbrev Node (d : ℕ) := Fin d ×ₗ ℕ

def tag (i : Fin d) (a : ℕ) : Node d := toLex (i,a)

theorem tag_eq {i j : Fin d} {a b : ℕ} :
    tag i a = tag j b ↔ i = j ∧ a = b := by
  simp only [tag, Equiv.apply_eq_iff_eq, Prod.mk.injEq]

theorem tag_injective (i : Fin d) : Function.Injective (tag i) :=
  fun _ _ eq => (tag_eq.mp eq).2

def collect (D : Fin d → Finset ℕ) : Finset (Node d) :=
  univ.biUnion fun i => (D i).image (tag i)

theorem mem_collect {i : Fin d} {a : ℕ} {D : Fin d → Finset ℕ} :
    tag i a ∈ collect D ↔ a ∈ D i := by
  simp [collect, tag_eq]

theorem collect_sdiff (D B : Fin d → Finset ℕ) :
    (collect fun i => D i \ B i) = collect D \ collect B := by
  ext v
  obtain ⟨⟨i,a⟩,rfl⟩ := toLex.surjective v
  change tag i a ∈ (collect fun j => D j \ B j) ↔ tag i a ∈ collect D \ collect B
  rw [mem_collect, mem_sdiff, mem_sdiff, mem_collect, mem_collect]

theorem collect_card (D : Fin d → Finset ℕ) :
    (collect D).card = ∑ i, (D i).card := by
  unfold collect
  rw [card_biUnion]
  · exact sum_congr rfl fun i _ => card_image_of_injective _ (tag_injective i)
  · intro i _ j _ ne
    apply disjoint_left.mpr
    intro z hi hj
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    obtain ⟨b,_,h⟩ := mem_image.mp hj
    exact ne (tag_eq.mp h.symm).1

def requirements (c : Fin d → Menu) : List (List (List (Node d))) :=
  (List.finRange d).flatMap fun i =>
    (c i).demands.map (List.map (List.map (tag i)))

theorem requirements_length (c : Fin d → Menu) :
    (requirements c).length = 2 * d := by
  have two (m : Menu) : m.demands.length = 2 := by cases m <;> rfl
  simp only [requirements, List.length_flatMap, List.length_map, two,
    List.map_const', List.length_finRange, List.sum_replicate, smul_eq_mul, Nat.mul_comm d]

/-- Distinct demand lists, including across different copies. -/
theorem requirements_nodup (c : Fin d → Menu) : (requirements c).Nodup := by
  rw [requirements, List.nodup_flatMap]
  constructor
  · intro i _
    cases c i <;> simp [Menu.demands, tag_eq]
  · apply (List.nodup_finRange d).pairwise_of_forall_ne
    intro i _ j _ ne
    simp only [Function.onFun, List.disjoint_iff_ne]
    cases c i <;> cases c j <;> simp [Menu.demands, tag_eq, ne]

private theorem route_iff {V : Type} [LinearOrder V] (D : Finset V) (ps : List (List V)) :
    Available (family ps) D ↔ ∃ p ∈ ps, ∀ a ∈ p, a ∈ D := by
  simp [Available, family, Finset.subset_iff]

/-- A global cut projects to a cut of no greater size at each service.
A witness against any one service lifts to the same cut in the union. -/
theorem survives_tagged (D : Fin d → Finset ℕ) (i : Fin d) (ps : List (List ℕ)) (t : ℕ) :
    survives (collect D) t (ps.map (List.map (tag i))) = true ↔
      survives (D i) t ps = true := by
  rw [survives_iff, survives_iff]
  constructor
  · intro h B sub size
    have lift : B.image (tag i) ⊆ collect D := by
      intro z hz
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
      exact mem_collect.mpr (sub ha)
    obtain ⟨p,hp,ok⟩ := (route_iff ..).mp (h _ lift (card_image_le.trans size))
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    refine (route_iff ..).mpr ⟨q,hq,fun a ha => ?_⟩
    have live := mem_sdiff.mp (ok _ (List.mem_map_of_mem ha))
    exact mem_sdiff.mpr ⟨mem_collect.mp live.1, fun lost => live.2 (mem_image_of_mem _ lost)⟩
  · intro h B _ size
    let cut := (D i).filter fun a => tag i a ∈ B
    have lift : cut.image (tag i) ⊆ B := by
      intro z hz
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
      exact (mem_filter.mp ha).2
    have small : cut.card ≤ t := by
      rw [← card_image_of_injective _ (tag_injective i)]
      exact (card_le_card lift).trans size
    obtain ⟨p,hp,ok⟩ := (route_iff ..).mp (h cut (filter_subset ..) small)
    refine (route_iff ..).mpr ⟨_,List.mem_map_of_mem hp,fun z hz => ?_⟩
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    have live := mem_sdiff.mp (ok a ha)
    exact mem_sdiff.mpr ⟨mem_collect.mpr live.1, fun lost => live.2 (mem_filter.mpr ⟨live.1,lost⟩)⟩

/-- This equivalence holds pointwise, for an arbitrary failure budget.
The budget is global, even though each local test uses the full budget. -/
theorem meets_all_iff (D : Fin d → Finset ℕ) (c : Fin d → Menu) (t : ℕ) :
    meetsAll (collect D) t (requirements c) = true ↔
      ∀ i, meetsAll (D i) t (c i).demands = true := by
  simp only [meetsAll, List.all_eq_true, requirements, List.forall_mem_flatMap,
    List.mem_finRange, forall_const, List.forall_mem_map, survives_tagged]

end Disjoint

section Coverage

variable {d : ℕ} {Ω : Fin d → Type} (c : Fin d → Menu) (t : ℕ)
  (live : ∀ i, Ω i → Finset ℕ) (μ : ∀ i, Law (Ω i))

def localTest (i : Fin d) (z : Ω i) : Bool :=
  meetsAll (live i z) t (c i).demands

/-- One check of the full network, including all 2d demands. -/
def covered (z : ∀ i, Ω i) : Bool :=
  meetsAll (collect fun i => live i (z i)) t (requirements c)

theorem covered_eq : covered c t live = every (localTest c t live) := by
  funext z
  rw [Bool.eq_iff_iff, covered, every_iff, meets_all_iff]
  rfl

/-- Unequal local laws and menus are allowed. -/
theorem covered_product :
    (independent μ).prob (covered c t live) = ∏ i, (μ i).prob (localTest c t live i) := by
  rw [covered_eq, independent_prob]

/-- Only the local success rates have to agree. The empty network has
no demands, so its probability is one, even for r = 0. -/
theorem covered_pow {r : ℚ} (h : ∀ i, (μ i).prob (localTest c t live i) = r) :
    (independent μ).prob (covered c t live) = r^d := by
  rw [covered_product]
  simp only [h, prod_const, card_univ, Fintype.card_fin]

theorem covered_lower (π : Law (∀ i, Ω i)) (marg : Marginals μ π) :
    max 0 (1 - ∑ i, (1 - (μ i).prob (localTest c t live i))) ≤ π.prob (covered c t live) := by
  rw [covered_eq]
  exact marginal_lower μ _ π marg

theorem covered_same_lower (π : Law (∀ i, Ω i)) (marg : Marginals μ π)
    {r : ℚ} (h : ∀ i, (μ i).prob (localTest c t live i) = r) :
    max 0 (1 - d * (1-r)) ≤ π.prob (covered c t live) := by
  simpa only [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    using covered_lower c t live μ π marg

theorem covered_upper (π : Law (∀ i, Ω i)) (marg : Marginals μ π) (i : Fin d) :
    π.prob (covered c t live) ≤ (μ i).prob (localTest c t live i) := by
  rw [covered_eq, ← marg i]
  exact π.mono fun _ _ h => (every_iff _ _).mp h i

theorem covered_range (x : ℚ) :
    (∃ π, Marginals μ π ∧ π.prob (covered c t live) = x) ↔
      max 0 (1 - ∑ i, (1 - (μ i).prob (localTest c t live i))) ≤ x ∧
      x ≤ 1 ∧ ∀ i, x ≤ (μ i).prob (localTest c t live i) := by
  rw [covered_eq, joint_range]

end Coverage

section Survey

variable {d : ℕ} {n k l : Fin d → ℕ} (P : ∀ i, Population (n i))
  (c : Fin d → Menu) (hk : ∀ i, k i ≤ n i) (hl : ∀ i, l i ≤ n i)

def signed (i : Fin d) (z : Draw) := (P i).S ∪ (z.1 ∪ z.2)

def remaining (i : Fin d) (z : Draw × Loss) := signed P i z.1 \ z.2

/-- All routes survive any single signer loss. -/
theorem all_ready :
    (independent fun i => (P i).stage (hk i) (hl i)).prob (covered c 1 (signed P)) =
      ∏ i, value (c i) (n i) (k i) (l i) := by
  rw [covered_product]
  exact prod_congr rfl fun i _ => robust_rate (P i) (c i) (hk i) (hl i)

/-- Realized service when the original two-AS outage model is used within
each copy. The local outage laws and quotas may differ across copies. -/
theorem all_windows (ν : Fin d → Law Loss) (scope : ∀ i Z, Z ∈ (ν i).states → Z ⊆ {2,3}) :
    (independent fun i => ((P i).stage (hk i) (hl i)).product (ν i)).prob
      (covered c 0 (remaining P)) =
    ∏ i, (1 - (ν i).prob down + value (c i) (n i) (k i) (l i) * (ν i).prob rescue) := by
  rw [covered_product]
  exact prod_congr rfl fun i _ => window_product (P i) (c i) (hk i) (hl i) (ν i) (scope i)

end Survey

namespace Example

/-- Seven initial signers. Each group adds its only candidate. -/
def population : Population 1 where
  S := {2,3,4,5,6,7,8}
  G := {1}
  H := {600}
  fixed := by constructor <;> decide
  leftSize := by decide
  rightSize := by decide
  one := by decide
  six := by decide
  apart := by decide
  freshG := by decide
  freshH := by decide

def signers := population.S ∪ (population.G ∪ population.H)

/-- A different synthetic window from Scale.lossLaw. All singletons and
five two-AS outages have equal positive probability. Each pair blocks
both alternatives of one of the two demands. -/
def outages : Law Loss where
  states := {∅,{1},{2},{3},{4},{5},{6},{7},{8},{600},
    {2,3},{1,4},{600,3},{5,7},{6,8}}
  mass Z := (if Z = ∅ then 49986 else 1 : ℚ) / 50000
  nonneg := by decide +kernel
  total := by decide +kernel

def live (Z : Loss) := signers \ Z

def success (Z : Loss) := meetsAll (live Z) 0 Menu.both.demands

theorem support :
    outages.states.card = 15 ∧ ∀ Z ∈ outages.states,
      Z ⊆ signers ∧ 0 < outages.mass Z ∧ (success Z = true ↔ Z.card ≤ 1) := by decide +kernel

theorem probability : outages.prob success = 9999/10000 := by decide +kernel

theorem pivotal :
    ∀ a ∈ signers, ∃ Z ∈ outages.states, a ∉ Z ∧ insert a Z ∈ outages.states ∧
      0 < outages.mass Z ∧ 0 < outages.mass (insert a Z) ∧
      success Z = true ∧ success (insert a Z) = false := by decide +kernel

def menu (d : ℕ) (_ : Fin d) := Menu.both
def laws (d : ℕ) (_ : Fin d) := outages
def inventory (d : ℕ) : Finset (Node d) := collect fun _ => signers
def event (d : ℕ) : (Fin d → Loss) → Bool := covered (menu d) 0 fun _ => live

theorem event_eq {d : ℕ} (z : Fin d → Loss) :
    event d z = meetsAll (inventory d \ collect z) 0 (requirements (menu d)) := by
  unfold event covered inventory live
  rw [collect_sdiff]

theorem size (d : ℕ) :
    (inventory d).card = 9*d ∧ (requirements (menu d)).length = 2*d ∧
      (requirements (menu d)).Nodup := by
  refine ⟨?_,requirements_length _,requirements_nodup _⟩
  rw [inventory, collect_card]
  have nine : signers.card = 9 := by decide
  simp only [nine, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm d]

theorem all_probability (d : ℕ) :
    (independent (laws d)).prob (event d) = (9999/10000 : ℚ)^d :=
  covered_pow (menu d) 0 (fun _ => live) (laws d) fun _ => probability

theorem all_lower (d : ℕ) (π : Law (Fin d → Loss)) (h : Marginals (laws d) π) :
    max 0 (1 - d * (1 - 9999/10000 : ℚ)) ≤ π.prob (event d) :=
  covered_same_lower (menu d) 0 (fun _ => live) (laws d) π h fun _ => probability

/-- Only the two adjacent powers are evaluated. -/
theorem power_threshold (d : ℕ) :
    9975/10000 ≤ (9999/10000 : ℚ)^d ↔ d ≤ 25 := by
  have lo : (0 : ℚ) ≤ 9999/10000 := by decide +kernel
  have hi : (9999/10000 : ℚ) ≤ 1 := by decide +kernel
  have pass : 9975/10000 ≤ (9999/10000 : ℚ)^25 := by decide +kernel
  have miss : (9999/10000 : ℚ)^26 < 9975/10000 := by decide +kernel
  constructor
  · intro h
    by_contra bad
    have step := pow_le_pow_of_le_one lo hi (show 26 ≤ d by omega)
    exact (not_lt_of_ge h) (step.trans_lt miss)
  · intro h
    exact pass.trans (pow_le_pow_of_le_one lo hi h)

theorem independent_threshold (d : ℕ) :
    9975/10000 ≤ (independent (laws d)).prob (event d) ↔ d ≤ 25 := by
  rw [all_probability, power_threshold]

-- Neither specialization expands the Cartesian product of the 15-state laws.
example : (independent (laws 1000)).prob (event 1000) = (9999/10000 : ℚ)^1000 :=
  all_probability 1000

example : (independent (laws 100000)).prob (event 100000) = (9999/10000 : ℚ)^100000 :=
  all_probability 100000

/-- For this target the union bound suffices up to 25. From 26 onward
the independent law itself witnesses that no universal guarantee holds. -/
theorem worst_threshold (d : ℕ) :
    (∀ π, Marginals (laws d) π → 9975/10000 ≤ π.prob (event d)) ↔ d ≤ 25 := by
  constructor
  · intro h
    exact (independent_threshold d).mp (h _ (independent_marginals _))
  · intro h π marg
    have bound : (d : ℚ) ≤ 25 := by exact_mod_cast h
    apply le_trans _ (all_lower d π marg)
    exact le_max_of_le_right (by linarith only [bound])

/-- Exact rational range. With no services the success probability is
always one, which is why the upper bound below assumes d is positive. -/
theorem all_range {d : ℕ} (pos : 0 < d) (x : ℚ) :
    (∃ π, Marginals (laws d) π ∧ π.prob (event d) = x) ↔
      max 0 (1 - (d : ℚ)/10000) ≤ x ∧ x ≤ 9999/10000 := by
  have rate (i : Fin d) :
      (laws d i).prob (localTest (menu d) 0 (fun _ => live) i) = 9999/10000 := probability
  rw [event, covered_range]
  simp only [rate, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [show (d : ℚ) * (1 - 9999/10000) = d/10000 by ring]
  refine and_congr_right fun _ => ⟨fun h => h.2 ⟨0,pos⟩, fun h => ?_⟩
  exact ⟨by linarith only [h], fun _ => h⟩

/-- Perfectly synchronized outages preserve each service law and attain
the upper bound. Beyond 25, failing to guarantee the target thus leaves
open the possibility that the target is actually attained. -/
theorem maximum {d : ℕ} (i : Fin d) :
    Marginals (laws d) (simultaneous i outages) ∧
      (simultaneous i outages).prob (event d) = 9999/10000 := by
  refine ⟨simultaneous_marginals i outages, ?_⟩
  rw [simultaneous_prob, ← probability]
  apply Law.prob_congr
  intro Z _
  rw [event, covered_eq, Bool.eq_iff_iff, every_iff]
  change (∀ _ : Fin d, success Z = true) ↔ success Z = true
  exact ⟨fun h => h i, fun h _ => h⟩

section Pivotal

variable {d : ℕ}

private def isolated (i : Fin d) (Z : Loss) (j : Fin d) : Loss :=
  if j = i then Z else ∅

private theorem supported (i : Fin d) (Z : Loss) (mem : Z ∈ outages.states)
    (pos : 0 < outages.mass Z) :
    isolated i Z ∈ (independent (laws d)).states ∧
      0 < (independent (laws d)).mass (isolated i Z) := by
  constructor
  · apply Fintype.mem_piFinset.mpr
    intro j
    change isolated i Z j ∈ outages.states
    unfold isolated
    split
    · exact mem
    · decide +kernel
  · change 0 < ∏ j, outages.mass (isolated i Z j)
    apply prod_pos
    intro j _
    unfold isolated
    split
    · exact pos
    · decide +kernel

private theorem isolated_event (i : Fin d) (Z : Loss) : event d (isolated i Z) = success Z := by
  rw [event, covered_eq, Bool.eq_iff_iff, every_iff]
  change (∀ j, success (isolated i Z j) = true) ↔ success Z = true
  constructor
  · intro h
    simpa only [isolated, ite_true] using h i
  · intro h j
    unfold isolated
    split
    · exact h
    · decide +kernel

private theorem isolated_losses (i : Fin d) (Z : Loss) :
    collect (isolated i Z) = Z.image (tag i) := by
  ext v
  obtain ⟨⟨j,b⟩,rfl⟩ := toLex.surjective v
  change tag j b ∈ collect (isolated i Z) ↔ tag j b ∈ Z.image (tag i)
  rw [mem_collect]
  by_cases h : j = i
  · subst j
    simp [isolated, tag_eq]
  · simp [isolated, tag_eq, h, Ne.symm h]

/-- Every AS can change the verdict. Both outcomes are in the support
and the second differs by just this loss. -/
theorem every_node_matters (v : Node d) (hv : v ∈ inventory d) :
    ∃ x ∈ (independent (laws d)).states, ∃ y ∈ (independent (laws d)).states,
      0 < (independent (laws d)).mass x ∧ 0 < (independent (laws d)).mass y ∧
      v ∉ collect x ∧ collect y = insert v (collect x) ∧
      event d x = true ∧ event d y = false := by
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hv
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  obtain ⟨Z,hZ,safe,lost,pos,pos',ok,bad⟩ := pivotal a ha
  obtain ⟨sx,px⟩ := supported i _ hZ pos
  obtain ⟨sy,py⟩ := supported i _ lost pos'
  refine ⟨_,sx,_,sy,px,py,?_,?_,(isolated_event i Z).trans ok,
    (isolated_event i (insert a Z)).trans bad⟩
  · rw [mem_collect]
    simpa only [isolated, ite_true] using safe
  · rw [isolated_losses, isolated_losses, image_insert]

end Pivotal

end Example

end Paper.ParallelServices
