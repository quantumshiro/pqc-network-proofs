module

public import NetworkPQC.Threshold.Adoption

@[expose] public section

/-!
# Evaluating named deployments and incomplete activity logs

Filter each demand to paths whose signers are all present. Search only
for cuts in that subfamily. No powerset of the full population is needed.
-/

namespace NetworkPQC.Adoption

open Finset Threshold Threshold.Topology

variable {V : Type} [LinearOrder V] {S I : Finset V} {t : ℕ}
  {ps : List (List V)} {ds : List (List (List V))}

def coveredPaths (S : Finset V) (ps : List (List V)) : List (List V) :=
  ps.filter fun p => decide (p.toFinset ⊆ S)

theorem covered_iff {p : Finset V} :
    p ∈ family (coveredPaths S ps) ↔ p ∈ family ps ∧ p ⊆ S := by
  simp only [family, coveredPaths, List.mem_toFinset, List.mem_map,
    List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨q,⟨member,sub⟩,rfl⟩
    exact ⟨⟨q,member,rfl⟩,sub⟩
  · rintro ⟨⟨q,member,rfl⟩,sub⟩
    exact ⟨q,⟨member,sub⟩,rfl⟩

def survives (S : Finset V) (t : ℕ) (ps : List (List V)) : Bool :=
  tolerates (min t S.card) (coveredPaths S ps)

theorem survives_iff :
    survives S t ps = true ↔ Robust S t (Available (family ps)) := by
  rw [survives, tolerates_iff (U := S) (fun _ h => (covered_iff.mp h).2) (min_le_right ..)]
  constructor
  · intro h B sub size
    obtain ⟨p,hp,ok⟩ := h B sub (le_min size (card_le_card sub))
    exact ⟨p,(covered_iff.mp hp).1,ok⟩
  · intro h B sub size
    obtain ⟨p,hp,ok⟩ := h B sub (size.trans (min_le_left ..))
    exact ⟨p,covered_iff.mpr ⟨hp,Subset.trans ok sdiff_subset⟩,ok⟩

def meetsAll (S : Finset V) (t : ℕ) (ds : List (List (List V))) : Bool :=
  ds.all (survives S t)

theorem meetsAll_iff :
    meetsAll S t ds = true ↔
      Robust S t (fun live => ∀ F ∈ ds.map family, Available F live) := by
  simp only [meetsAll, List.all_eq_true, survives_iff, Robust, List.forall_mem_map]
  exact ⟨fun h b hb n p hp => h p hp b hb n, fun h p hp b hb n => h b hb n p hp⟩

def assess (w : Survey V) (R : Finset V) (t : ℕ) (ds : List (List (List V))) : Bool :=
  decide (R ⊆ w.required) && meetsAll w.signers t ds

theorem assess_iff {w : Survey V} {R : Finset V} :
    assess w R t ds = true ↔ Ready w R (ds.map family) t := by
  rw [assess, Bool.and_eq_true, decide_eq_true_eq, meetsAll_iff, Ready, secured_iff]

theorem meetsAll_mono (sub : S ⊆ I) (h : meetsAll S t ds = true) :
    meetsAll I t ds = true :=
  meetsAll_iff.mpr (joint_iff.mp (available_mono sub (joint_iff.mpr (meetsAll_iff.mp h))))

/-- Only the signer logs may be incomplete. I is an upper bound on
possible signers, with all sets between S and I treated as possible.
Use a tighter upper bound if the inventory includes receive-only nodes. -/
inductive Verdict where
  | guaranteed
  | impossible
  | undetermined
  deriving DecidableEq, Repr

def assessRange (S I : Finset V) (t : ℕ) (ds : List (List (List V))) : Verdict :=
  if meetsAll S t ds then .guaranteed
  else if meetsAll I t ds then .undetermined else .impossible

theorem guaranteed_iff (sub : S ⊆ I) :
    assessRange S I t ds = .guaranteed ↔
      ∀ actual, S ⊆ actual → actual ⊆ I → meetsAll actual t ds = true := by
  have h : assessRange S I t ds = .guaranteed ↔ meetsAll S t ds = true := by
    unfold assessRange
    cases meetsAll S t ds <;> cases meetsAll I t ds <;> decide
  rw [h]
  exact ⟨fun ok _ lower _ => meetsAll_mono lower ok, fun ok => ok S Subset.rfl sub⟩

theorem impossible_iff (sub : S ⊆ I) :
    assessRange S I t ds = .impossible ↔
      ∀ actual, S ⊆ actual → actual ⊆ I → meetsAll actual t ds = false := by
  constructor
  · intro h actual _ upper
    unfold assessRange at h
    split at h
    · contradiction
    split at h
    · contradiction
    next miss => exact Bool.eq_false_iff.mpr (fun ok => miss (meetsAll_mono upper ok))
  · intro h
    simp [assessRange, h S Subset.rfl sub, h I sub Subset.rfl]

theorem undetermined_iff (sub : S ⊆ I) :
    assessRange S I t ds = .undetermined ↔
      (∃ actual, S ⊆ actual ∧ actual ⊆ I ∧ meetsAll actual t ds = true) ∧
      (∃ actual, S ⊆ actual ∧ actual ⊆ I ∧ meetsAll actual t ds = false) := by
  have cases3 : assessRange S I t ds = .undetermined ↔
      assessRange S I t ds ≠ .impossible ∧ assessRange S I t ds ≠ .guaranteed := by
    cases assessRange S I t ds <;> decide
  rw [cases3, Ne, Ne, impossible_iff sub, guaranteed_iff sub]
  simp

end NetworkPQC.Adoption
