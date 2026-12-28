import ParallelServices

/-!
# A single transit AS shared by all services

Each service has nine private signers. Local number 0 always denotes the
same upstream node. Its availability is an external Boolean, so all
decomposition results hold pointwise before a joint law is chosen.
-/

namespace Paper.Transit

open Finset Paper.Scale Paper.ParallelServices NetworkPQC.Adoption
  NetworkPQC.Threshold NetworkPQC.Threshold.Topology

set_option autoImplicit false

/-- The first receiver can use the shared AS only on its second path. -/
def demands : List (List (List ℕ)) :=
  [[[1,600,2],[0,3,4]], [[5,6],[7,8]]]

/-- Local outages range over private ASes. Even off the support of the
outage law, the external bit alone controls the shared AS. -/
def localLive (x : Bool) (Z : Loss) : Finset ℕ :=
  if x then insert 0 (Example.live Z) else Example.live Z

def success (x : Bool) (Z : Loss) : Bool := meetsAll (localLive x Z) 0 demands

def rate (x : Bool) : ℚ := if x then 9999/10000 else 49992/50000

private theorem meets_iff {V : Type} [LinearOrder V] {D : Finset V}
    {ds : List (List (List V))} :
    meetsAll D 0 ds = true ↔ ∀ ps ∈ ds, ∃ p ∈ ps, ∀ a ∈ p, a ∈ D := by
  rw [meetsAll_iff]
  simp [Robust, Available, family, Finset.subset_iff]

theorem success_iff (x : Bool) (Z : Loss) :
    success x Z = true ↔
      ((1 ∉ Z ∧ 600 ∉ Z ∧ 2 ∉ Z) ∨ (x = true ∧ 3 ∉ Z ∧ 4 ∉ Z)) ∧
      ((5 ∉ Z ∧ 6 ∉ Z) ∨ (7 ∉ Z ∧ 8 ∉ Z)) := by
  cases x <;>
    simp [success, meets_iff, demands, localLive, Example.live, Example.signers, Example.population]

theorem success_up (Z : Loss) : success true Z = Example.success Z := by
  rw [Bool.eq_iff_iff, success_iff]
  simp [Example.success, meets_iff, Strata.Menu.demands, Example.live, Example.signers,
    Example.population]

/-- Of the 15 supported local states, a working upstream leaves only
the five pairs unsuccessful. A failed upstream makes three additional
singleton states unsuccessful. -/
theorem state_table :
    ∀ Z ∈ Example.outages.states,
      (success true Z = true ↔ Z.card ≤ 1) ∧
      (success false Z = true ↔ Z.card ≤ 1 ∧ 1 ∉ Z ∧ 600 ∉ Z ∧ 2 ∉ Z) := by
  decide +kernel

theorem state_counts :
    (Example.outages.states.filter (fun Z => success true Z)).card = 10 ∧
    (Example.outages.states.filter (fun Z => success false Z)).card = 7 := by
  decide +kernel

theorem probability (x : Bool) : Example.outages.prob (success x) = rate x := by
  cases x
  · decide +kernel
  · rw [show success true = Example.success from funext success_up, Example.probability]
    rfl

/-- The extra element of WithBot denotes AS 0. All other AS names
have both a service tag and a local number. -/
abbrev AS (d : ℕ) := WithBot (ParallelServices.Node d)

abbrev Outcome (d : ℕ) := Bool × (Fin d → Loss)

variable {d : ℕ}

def label (i : Fin d) (a : ℕ) : AS d :=
  if a = 0 then ⊥ else ↑(tag i a)

theorem label_eq {i j : Fin d} {a b : ℕ} :
    label i a = label j b ↔ a = b ∧ (a = 0 ∨ i = j) := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [label, ha, hb, tag_eq]
  all_goals grind

def inventory (d : ℕ) : Finset (AS d) :=
  insert ⊥ ((Example.inventory d).image WithBot.some)

def losses (z : Outcome d) : Finset (AS d) :=
  let privateLosses := (collect z.2).image WithBot.some
  if z.1 then privateLosses else insert ⊥ privateLosses

def requirements (d : ℕ) : List (List (List (AS d))) :=
  (List.finRange d).flatMap fun i =>
    demands.map (List.map (List.map (label i)))

theorem requirements_length (d : ℕ) : (requirements d).length = 2*d := by
  have two : demands.length = 2 := rfl
  simp only [requirements, List.length_flatMap, List.length_map, two,
    List.map_const', List.length_finRange, List.sum_replicate, smul_eq_mul, Nat.mul_comm d]

theorem requirements_nodup (d : ℕ) : (requirements d).Nodup := by
  rw [requirements, List.nodup_flatMap]
  constructor
  · intro i _
    simp [demands, label_eq]
  · apply (List.nodup_finRange d).pairwise_of_forall_ne
    intro i _ j _ ne
    simp [Function.onFun, List.disjoint_iff_ne, demands, label_eq, ne]

theorem size (d : ℕ) :
    (inventory d).card = 9*d + 1 ∧ (requirements d).length = 2*d ∧
      (requirements d).Nodup := by
  refine ⟨?_,requirements_length d,requirements_nodup d⟩
  rw [inventory, card_insert_of_notMem, card_image_of_injective _ WithBot.coe_injective,
    (Example.size d).1]
  simp

theorem mem_private {u : ParallelServices.Node d} {S : Finset (ParallelServices.Node d)} :
    (↑u : AS d) ∈ S.image WithBot.some ↔ u ∈ S := by
  simp

theorem mem_live (z : Outcome d) (i : Fin d) (a : ℕ) :
    label i a ∈ inventory d \ losses z ↔ a ∈ localLive z.1 (z.2 i) := by
  have excluded : 0 ∉ Example.signers := by decide
  obtain ⟨x,Z⟩ := z
  by_cases ha : a = 0
  · subst a
    cases x <;> simp [label, inventory, losses, localLive, Example.live, excluded]
  · cases x <;>
      simp only [label, inventory, losses, localLive, Example.live,
        Example.inventory, mem_sdiff, mem_insert, WithBot.coe_ne_bot, mem_private,
        mem_collect, ha, Bool.false_eq_true, ↓reduceIte, false_or]

/-- One call to the route checker over the union of all services. -/
def event (d : ℕ) (z : Bool × (Fin d → Loss)) : Bool :=
  meetsAll (inventory d \ losses z) 0 (requirements d)

/-- A single shared bit controls all copies. This pointwise identity
needs no independence or restrictions on the local loss sets. -/
theorem event_eq (d : ℕ) :
    event d = fun z => every (fun _ : Fin d => success z.1) z.2 := by
  funext z
  rw [Bool.eq_iff_iff, event, every_iff]
  simp only [success, meets_iff, requirements, List.forall_mem_flatMap,
    List.mem_finRange, forall_const, List.forall_mem_map]
  simp [List.mem_map, -mem_sdiff, mem_live]

theorem event_up (Z : Fin d → Loss) : event d (true,Z) = Example.event d Z := by
  simp only [event_eq, Example.event, covered_eq,
    show success true = Example.success from funext success_up]
  rfl

theorem event_mono (Z : Fin d → Loss) :
    event d (false,Z) = true → event d (true,Z) = true := by
  unfold event
  apply meetsAll_mono
  exact sdiff_subset_sdiff_right _ (subset_insert _ _)

/-- Local outcomes that have positive probability if the private losses
are sampled independently. There is no distribution on the shared bit here. -/
def supported (z : Outcome d) : Prop :=
  z.2 ∈ (independent (Example.laws d)).states ∧
    0 < (independent (Example.laws d)).mass z.2

/-- On the support, the only losses are among the 9d private signers
and the single common upstream. -/
theorem losses_subset {z : Outcome d} (h : supported z) : losses z ⊆ inventory d := by
  have privateOnly : collect z.2 ⊆ Example.inventory d := by
    intro u hu
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hu
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    have localState : z.2 i ∈ Example.outages.states := Fintype.mem_piFinset.mp h.1 i
    exact mem_collect.mpr ((Example.support.2 _ localState).1 ha)
  have sub := Finset.image_subset_image (f := WithBot.some) privateOnly
  unfold losses inventory
  split
  · exact sub.trans (subset_insert _ _)
  · exact insert_subset_insert _ sub

/-- Each private AS has a witness with the upstream available. For the
upstream, the same local outage of AS 1 in every copy works. This shows
sensitivity of the route check when both upstream states are possible. -/
theorem every_node_matters (pos : 0 < d) (v : AS d) (hv : v ∈ inventory d) :
    ∃ a b : Outcome d, supported a ∧ supported b ∧ v ∉ losses a ∧
      losses b = insert v (losses a) ∧ event d a = true ∧ event d b = false := by
  rcases mem_insert.mp hv with rfl | priv
  · let Z : Fin d → Loss := fun _ => {1}
    have ok (x : Bool) : supported (x,Z) := by
      constructor
      · apply Fintype.mem_piFinset.mpr
        intro i
        exact (show ({1} : Loss) ∈ Example.outages.states by decide +kernel)
      · change 0 < ∏ j, Example.outages.mass (Z j)
        exact prod_pos fun _ _ => (show 0 < Example.outages.mass {1} by decide +kernel)
    refine ⟨(true,Z),(false,Z),ok true,ok false,?_,rfl,?_,?_⟩
    · simp [losses]
    · rw [event_eq, every_iff]
      intro i
      exact (show success true {1} = true by decide +kernel)
    · rw [event_eq, Bool.eq_false_iff]
      intro h
      have bad := (every_iff _ _).mp h ⟨0,pos⟩
      exact (show ¬ success false {1} = true by decide +kernel) bad
  · obtain ⟨u,hu,rfl⟩ := mem_image.mp priv
    obtain ⟨a,ha,b,hb,pa,pb,alive,lost,pass,fail⟩ := Example.every_node_matters u hu
    refine ⟨(true,a),(true,b),⟨ha,pa⟩,⟨hb,pb⟩,?_,?_,
      (event_up a).trans pass,(event_up b).trans fail⟩
    · change (↑u : AS d) ∉ (collect a).image WithBot.some
      exact fun h => alive (mem_private.mp h)
    · simp only [losses, ite_true, lost, image_insert]

end Paper.Transit
