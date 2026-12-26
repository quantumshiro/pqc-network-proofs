module

public import NetworkPQC.Threshold.Assessment

@[expose] public section

/-!
# Partial service goals and the exact range of protected receiver counts

A receiver may have several prefix demands. It counts once, and only if
all of them have a protected candidate after each allowed simultaneous
loss. The eligible receiver set and signing workload stay fixed while the
policy changes. This separates the effect of enforcement placement.
-/

namespace NetworkPQC.Adoption.Coverage

open Finset Threshold Threshold.Topology

abbrev Requests (V : Type) := List (V × List (List V))

variable {V : Type} [LinearOrder V] {I B E S : Finset V} {k e t : ℕ}
  {ds : Requests V} {v : V} {w : Survey V}

def targets (ds : Requests V) : Finset V := (ds.map Prod.fst).toFinset

def demands (ds : Requests V) (v : V) : List (List (List V)) :=
  (ds.filter (fun d => decide (d.1 = v))).map Prod.snd

def reachable (S : Finset V) (t : ℕ) (ds : Requests V) : Finset V :=
  (targets ds).filter fun v => meetsAll S t (demands ds v) = true

def served (w : Survey V) (t : ℕ) (ds : Requests V) : Finset V :=
  reachable w.signers t ds ∩ w.required

theorem mem_served :
    v ∈ served w t ds ↔ v ∈ targets ds ∧ Ready w {v} ((demands ds v).map family) t := by
  simp only [served, reachable, mem_inter, mem_filter, Ready, secured_iff, singleton_subset_iff,
    meetsAll_iff]
  tauto

theorem all_served :
    served w t ds = targets ds ↔ Ready w (targets ds) ((ds.map Prod.snd).map family) t := by
  have sub : served w t ds ⊆ targets ds := fun _ h => (mem_served.mp h).1
  have eq : served w t ds = targets ds ↔ targets ds ⊆ served w t ds :=
    ⟨fun h => h.ge, fun h => Finset.Subset.antisymm sub h⟩
  rw [eq, Ready, secured_iff, ← meetsAll_iff]
  constructor
  · intro all
    refine ⟨fun _ hv => (mem_inter.mp (all hv)).2, List.all_eq_true.mpr ?_⟩
    intro ps hp
    obtain ⟨⟨v,paths⟩,mem,rfl⟩ := List.mem_map.mp hp
    have seen : v ∈ targets ds :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨(v,paths),mem,rfl⟩)
    have servedHere := (mem_filter.mp (mem_inter.mp (all seen)).1).2
    exact List.all_eq_true.mp servedHere _ (List.mem_map.mpr
      ⟨(v,paths),List.mem_filter.mpr ⟨mem,by simp⟩,rfl⟩)
  · rintro ⟨secure,all⟩ a ha
    refine mem_inter.mpr ⟨mem_filter.mpr ⟨ha,List.all_eq_true.mpr ?_⟩,secure ha⟩
    intro ps hp
    obtain ⟨d,mem,rfl⟩ := List.mem_map.mp hp
    exact List.all_eq_true.mp all _ (List.mem_map.mpr ⟨d,(List.mem_filter.mp mem).1,rfl⟩)

/-- I lists eligible receivers, B those among them that can meet their
path requirements. Every integer between the two limits is attainable. -/
theorem attainable_iff (bi : B ⊆ I) :
    (∃ E ⊆ I, E.card = e ∧ (B ∩ E).card = k) ↔
      e + B.card - I.card ≤ k ∧ k ≤ min e B.card := by
  constructor
  · rintro ⟨E,ei,rfl,rfl⟩
    have := card_le_card (union_subset bi ei)
    have := card_union_add_card_inter B E
    exact ⟨by omega, le_min (card_le_card inter_subset_right) (card_le_card inter_subset_left)⟩
  · rintro ⟨low, high⟩
    obtain ⟨C,cb,cc⟩ := exists_subset_card_eq (high.trans (min_le_right ..))
    obtain ⟨D,di,dc⟩ := exists_subset_card_eq (show e-k ≤ (I \ B).card by
      rw [card_sdiff_of_subset bi]
      omega)
    have disj : Disjoint C D :=
      disjoint_left.mpr fun _ hc hd => (mem_sdiff.mp (di hd)).2 (cb hc)
    have eq : B ∩ (C ∪ D) = C := by
      ext v
      constructor
      · intro h
        obtain ⟨hb,hcd⟩ := mem_inter.mp h
        exact (mem_union.mp hcd).resolve_right fun hd => (mem_sdiff.mp (di hd)).2 hb
      · exact fun h => mem_inter.mpr ⟨cb h,mem_union_left _ h⟩
    refine ⟨C ∪ D,union_subset (Subset.trans cb bi) (Subset.trans di sdiff_subset),?_,by rw [eq,cc]⟩
    rw [card_union_of_disjoint disj,cc,dc]
    omega

theorem any_placement_iff (bi : B ⊆ I) (size : e ≤ I.card) :
    (∀ E ⊆ I, E.card = e → k ≤ (B ∩ E).card) ↔ k ≤ e + B.card - I.card := by
  constructor
  · intro all
    have := card_le_card bi
    obtain ⟨E,ei,ee,hit⟩ := (attainable_iff (e := e) bi).mpr ⟨le_rfl, by omega⟩
    exact (all E ei ee).trans hit.le
  · intro h E ei ee
    exact h.trans ((attainable_iff bi).mp ⟨E,ei,ee,rfl⟩).1

theorem some_placement_iff (bi : B ⊆ I) (size : e ≤ I.card) :
    (∃ E ⊆ I, E.card = e ∧ k ≤ (B ∩ E).card) ↔ k ≤ min e B.card := by
  constructor
  · rintro ⟨E,ei,ee,h⟩
    exact h.trans ((attainable_iff bi).mp ⟨E,ei,ee,rfl⟩).2
  · intro h
    have := card_le_card bi
    obtain ⟨E,ei,ee,hit⟩ := (attainable_iff (e := e) bi).mpr ⟨by omega,le_rfl⟩
    exact ⟨E,ei,ee,h.trans hit.ge⟩

/-- A target without a PQ implementation or an inbound policy in scope
is ineligible. Count it in the original denominator, not the numerator. -/
def eligible (w : Survey V) := w.installed ∩ w.receivers

theorem observed_bounds (ok : w.Valid) :
    let I := eligible w
    let B := reachable w.signers t ds ∩ I
    let e := w.required.card
    e + B.card - I.card ≤ (served w t ds).card ∧ (served w t ds).card ≤ min e B.card := by
  intro I B e
  have ei : w.required ⊆ I :=
    subset_inter (Subset.trans w.required_subset ok.2.2.2.2) sdiff_subset
  apply (attainable_iff (show B ⊆ I from inter_subset_right)).mp
  refine ⟨w.required,ei,rfl,?_⟩
  rw [show B = reachable w.signers t ds ∩ I from rfl, inter_assoc,
      inter_eq_right.mpr ei]
  rfl

end NetworkPQC.Adoption.Coverage
