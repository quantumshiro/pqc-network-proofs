module

public import NetworkPQC.SSH.Upgrade
public import NetworkPQC.Threshold.Backup

@[expose] public section

/-!
# A list of required SSH connections with shared upgrade identities

Unlike a full mesh, only named pairs have to work. The two endpoints
can be in a common upgrade domain. Losing an upgrade restores that
domain's previous offers, without removing the endpoints themselves.
-/

namespace NetworkPQC.SSH.Links

open Finset Fleet Threshold Threshold.Topology

variable {V : Type} [LinearOrder V]

def Eligible (c s : V → Offer) (edges : List (V × V)) : Prop :=
  ∀ e ∈ edges, kind (c e.1) ≠ .unavailable ∧ kind (s e.2) ≠ .unavailable

def Serve (c s : V → Offer) (edges : List (V × V)) (D : Finset V) : Prop :=
  ∀ e ∈ edges, canMatch (update c D e.1) (update s D e.2) = true

def alternatives (c s : V → Offer) (e : V × V) : Family V :=
  if canMatch (c e.1) (s e.2) then {∅} else {{e.1},{e.2}}

/-- The solver assumes Eligible. Use checkedReserve on external inputs. -/
def reserve (c s : V → Offer) (edges : List (V × V)) (t : ℕ) :=
  recommend (joint t (edges.map (alternatives c s)))

variable {c s : V → Offer} {edges : List (V × V)} {D U : Finset V} {t : ℕ}

theorem serve_iff (ok : Eligible c s edges) :
    Serve c s edges D ↔
      ∀ e ∈ edges, canMatch (c e.1) (s e.2) = true ∨ e.1 ∈ D ∨ e.2 ∈ D := by
  exact forall_congr' fun e => forall_congr' fun h => update_iff (ok e h).1 (ok e h).2

theorem robust_iff (ok : Eligible c s edges) :
    Robust D t (Serve c s edges) ↔
      Robust D t (fun live => ∀ G ∈ edges.map (alternatives c s), Available G live) := by
  simp only [Robust,serve_iff ok,List.forall_mem_map]
  refine forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun e => forall_congr' fun _ => ?_
  cases h : canMatch (c e.1) (s e.2) <;> simp [alternatives,h,Available]

theorem reserve_spec (ok : Eligible c s edges)
    (within : ∀ e ∈ edges, e.1 ∈ U ∧ e.2 ∈ U)
    (found : reserve c s edges t = some D) :
    D ⊆ U ∧ Robust D t (Serve c s edges) ∧
      ∀ A, Robust A t (Serve c s edges) → D.card ≤ A.card := by
  simp only [robust_iff ok]
  refine joint_recommend ?_ found
  rw [List.forall_mem_map]
  intro e h
  obtain ⟨left,right⟩ := within e h
  unfold alternatives
  split <;> simp [left,right]

theorem impossible_iff (ok : Eligible c s edges) :
    reserve c s edges t = none ↔ ¬∃ D, Robust D t (Serve c s edges) := by
  simp only [robust_iff ok]
  exact joint_impossible

theorem unique_reserve (ok : Eligible c s edges)
    (sub : ∀ G ∈ edges.map (alternatives c s), ∀ a ∈ G, a ⊆ U)
    (done : Robust D t (Serve c s edges))
    (forced : ∀ A ∈ U.powerset, A.card ≤ D.card → Robust A t (Serve c s edges) → A = D) :
    reserve c s edges t = some D := by
  apply unique_recommend sub ((robust_iff ok).mp done)
  exact fun A mem small good => forced A mem small ((robust_iff ok).mpr good)

theorem zero_iff :
    Robust D 0 (Serve c s edges) ↔ Serve c s edges D := by
  constructor
  · intro h
    simpa using h ∅ (empty_subset _) (by simp)
  · intro h failed _ size
    have empty := Finset.card_eq_zero.mp (show failed.card = 0 by omega)
    simpa [empty] using h

/-- For a pair that originally did not match, both upgrades are needed
for tolerance of one rollback. A shared domain cannot supply redundancy. -/
theorem one_rollback_iff (ok : Eligible c s edges) :
    Robust D 1 (Serve c s edges) ↔ ∀ e ∈ edges, canMatch (c e.1) (s e.2) = true ∨
      (e.1 ∈ D ∧ e.2 ∈ D ∧ e.1 ≠ e.2) := by
  constructor
  · intro h e mem
    by_cases good : canMatch (c e.1) (s e.2) = true
    · exact .inl good
    have remove (i : V) : e.1 ∈ D ∩ {i} → e.2 ∈ D ∧ e.2 ≠ i := by
      intro lost
      have size : (D ∩ {i}).card ≤ 1 :=
        (card_le_card inter_subset_right).trans (card_singleton _).le
      have pair := (serve_iff ok).mp (h _ inter_subset_left size) e mem
      obtain ⟨member,out⟩ := mem_sdiff.mp
        ((pair.resolve_left good).resolve_left fun x => (mem_sdiff.mp x).2 lost)
      exact ⟨member,fun eq => out (mem_inter.mpr ⟨member,mem_singleton.mpr eq⟩)⟩
    have size : (D ∩ {e.2}).card ≤ 1 :=
      (card_le_card inter_subset_right).trans (card_singleton _).le
    have either := ((serve_iff ok).mp (h _ inter_subset_left size) e mem).resolve_left good
    have left := (mem_sdiff.mp (either.resolve_right fun live =>
      (mem_sdiff.mp live).2 (mem_inter.mpr ⟨(mem_sdiff.mp live).1,mem_singleton_self _⟩))).1
    obtain ⟨right,ne⟩ := remove e.1 (mem_inter.mpr ⟨left,mem_singleton_self _⟩)
    exact .inr ⟨left,right,Ne.symm ne⟩
  · intro enough loss _ small
    rw [serve_iff ok]
    intro e h
    rcases enough e h with good | ⟨a,b,ne⟩
    · exact .inl good
    right
    by_cases failed : e.1 ∈ loss
    · right
      exact mem_sdiff.mpr ⟨b,fun f => ne (card_le_one.mp small _ failed _ f)⟩
    · exact .inl (mem_sdiff.mpr ⟨a,failed⟩)

/-- Rolling both endpoints back removes every improvement for that
pair. Only pairs already compatible admit a guarantee for t ≥ 2. -/
theorem two_rollbacks_iff (ok : Eligible c s edges) (atLeast : 2 ≤ t) :
    Robust D t (Serve c s edges) ↔ ∀ e ∈ edges, canMatch (c e.1) (s e.2) = true := by
  constructor
  · intro h e mem
    have size : (D ∩ {e.1,e.2}).card ≤ t := by
      refine (card_le_card inter_subset_right).trans ?_
      have := card_insert_le e.1 ({e.2} : Finset V)
      rw [card_singleton] at this
      exact this.trans atLeast
    have either := (serve_iff ok).mp (h _ inter_subset_left size) e mem
    exact either.resolve_right (by simp)
  · intro all _ _ _
    exact (serve_iff ok).mpr fun e mem => .inl (all e mem)

/-- An ineligible request falls outside the one-method upgrade model.
An impossible request passed the eligibility check. -/
inductive Plan (V : Type) where
  | ineligible
  | impossible
  | selected (ids : Finset V)
  deriving DecidableEq

instance [Repr V] : Repr (Plan V) where
  reprPrec result _ :=
    match result with
    | .ineligible => "ineligible"
    | .impossible => "impossible"
    | .selected ids => "selected " ++ repr (ids.sort (· ≤ ·))

instance (c s : V → Offer) (edges : List (V × V)) : Decidable (Eligible c s edges) := by
  unfold Eligible
  infer_instance

/-- Check every requested endpoint role before constructing alternatives.
The raw solver assumes either endpoint can repair a missing match. -/
def checkedReserve (c s : V → Offer) (edges : List (V × V)) (t : ℕ) : Plan V :=
  if Eligible c s edges then
    match reserve c s edges t with
    | none => .impossible
    | some D => .selected D
  else .ineligible

theorem checked_ineligible_iff :
    checkedReserve c s edges t = .ineligible ↔ ¬ Eligible c s edges := by
  by_cases ok : Eligible c s edges
  · cases h : reserve c s edges t <;> simp [checkedReserve,ok,h]
  · simp [checkedReserve,ok]

theorem checked_impossible_iff :
    checkedReserve c s edges t = .impossible ↔
      Eligible c s edges ∧ ¬∃ D, Robust D t (Serve c s edges) := by
  by_cases ok : Eligible c s edges
  · rw [← impossible_iff ok]
    cases h : reserve c s edges t <;> simp [checkedReserve,ok,h]
  · simp [checkedReserve,ok]

theorem checked_selected_iff :
    checkedReserve c s edges t = .selected D ↔
      Eligible c s edges ∧ reserve c s edges t = some D := by
  by_cases ok : Eligible c s edges
  · cases h : reserve c s edges t <;> simp [checkedReserve,ok,h]
  · simp [checkedReserve,ok]

/-- A returned plan uses only requested IDs, tolerates every rollback
of at most t IDs and has minimum cardinality among all such plans. -/
theorem checked_sound (found : checkedReserve c s edges t = .selected D) :
    Eligible c s edges ∧ D ⊆ (edges.map Prod.fst ++ edges.map Prod.snd).toFinset ∧
      Robust D t (Serve c s edges) ∧ ∀ A, Robust A t (Serve c s edges) → D.card ≤ A.card := by
  obtain ⟨ok,h⟩ := checked_selected_iff.mp found
  refine ⟨ok,reserve_spec ok ?_ h⟩
  intro e he
  simp only [List.mem_toFinset,List.mem_append]
  exact ⟨.inl (List.mem_map.mpr ⟨e,he,rfl⟩),.inr (List.mem_map.mpr ⟨e,he,rfl⟩)⟩

theorem checked_complete_iff :
    (∃ D, checkedReserve c s edges t = .selected D) ↔
      Eligible c s edges ∧ ∃ A, Robust A t (Serve c s edges) := by
  constructor
  · rintro ⟨D,h⟩
    obtain ⟨ok,_,safe,_⟩ := checked_sound h
    exact ⟨ok,D,safe⟩
  · rintro ⟨ok,existsPlan⟩
    cases h : reserve c s edges t with
    | none => exact False.elim ((impossible_iff ok).mp h existsPlan)
    | some D => exact ⟨D,checked_selected_iff.mpr ⟨ok,h⟩⟩

theorem checked_budget_iff {k : ℕ} :
    (∃ D, checkedReserve c s edges t = .selected D ∧ D.card ≤ k) ↔
      Eligible c s edges ∧ ∃ A, Robust A t (Serve c s edges) ∧ A.card ≤ k := by
  constructor
  · rintro ⟨D,h,size⟩
    obtain ⟨ok,_,safe,_⟩ := checked_sound h
    exact ⟨ok,D,safe,size⟩
  · rintro ⟨ok,A,safe,size⟩
    obtain ⟨D,h⟩ := checked_complete_iff.mpr ⟨ok,A,safe⟩
    exact ⟨D,h,((checked_sound h).2.2.2 A safe).trans size⟩

end NetworkPQC.SSH.Links
