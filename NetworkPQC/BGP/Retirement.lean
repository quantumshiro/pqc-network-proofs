import NetworkPQC.Core.Adoption
import NetworkPQC.BGP.Transition

/-!
# Coordinating removal of the classical block

A receiver may require PQ *and still require classical signatures*.
Fix the sessions, trust stores and the other bytes of each offered update.
If both blocks already pass, dropping the classical block preserves every
admission in a group exactly when every relevant peer accepts PQ alone.
-/

namespace NetworkPQC.Adoption.Survey

open Finset

variable {V : Type} [DecidableEq V] (w : Survey V)

def needsClassical :=
  ((w.policies.filter fun x => x.2.requires .classical).map Prod.fst).toFinset

def acceptsPQAlone := w.receivers \ w.needsClassical

theorem mem_needsClassical {v : V} :
    v ∈ w.needsClassical ↔ ∃ p, (v,p) ∈ w.policies ∧ p.requires .classical = true := by
  simp [needsClassical]

theorem mem_acceptsPQAlone {v : V} :
    v ∈ w.acceptsPQAlone ↔
      v ∈ w.receivers ∧ ∀ p, (v,p) ∈ w.policies → p = .pqOnly := by
  rw [acceptsPQAlone, mem_sdiff, mem_needsClassical]
  apply and_congr_right
  intro _
  constructor
  · intro h p hp
    cases p with
    | legacy | dual => exact False.elim (h ⟨_,hp,rfl⟩)
    | pqOnly => rfl
  · rintro h ⟨p,mem,need⟩
    rw [h p mem] at need
    contradiction

theorem accepts_subset : w.acceptsPQAlone ⊆ w.required := by
  intro v hv
  obtain ⟨seen,all⟩ := w.mem_acceptsPQAlone.mp hv
  exact w.mem_required.mpr ⟨seen,fun p hp => by rw [all p hp]; rfl⟩

theorem waits_for_dual {v : V} (required : v ∈ w.required) :
    v ∉ w.acceptsPQAlone ↔ (v,.dual) ∈ w.policies := by
  obtain ⟨seen,must⟩ := w.mem_required.mp required
  rw [w.mem_acceptsPQAlone, and_iff_right seen]
  constructor
  · intro h
    push Not at h
    obtain ⟨p,hp,ne⟩ := h
    have need := must p hp
    cases p <;> first | assumption | contradiction
  · exact fun h all => Phase.noConfusion (all _ h)

end NetworkPQC.Adoption.Survey

namespace NetworkPQC.BGP.Transition

open Adoption

variable {PK S : Type}

theorem after_removal_iff {c : Crypto PK S} {db : Snapshot PK}
    {s : Session} {u : Update S} {p : Phase}
    (dual : admit c .dual db s u = true) :
    admit c p db s (retired u) = true ↔ p = .pqOnly := by
  constructor
  · intro h
    by_contra ne
    have needed : p.requires .classical = true := by cases p <;> first | rfl | contradiction
    exact Bool.false_ne_true ((reject_missing (c := c) (db := db) (s := s)
      (u := retired u) needed rfl).symm.trans h)
  · rintro rfl
    exact retirement_preserves_pq dual (by decide)

structure Offer (PK S : Type) where
  link : Session
  receiverPhase : Phase
  db : Snapshot PK
  packet : Update S

def Offer.policy (o : Offer PK S) : ASN × Phase := (o.link.receiver,o.receiverPhase)

/-- Assume each peer-specific advertisement had passed both checks. No
claim is made about sessions omitted from the inventory. -/
theorem coordinated_iff {c : Crypto PK S} {w : Survey ASN} {R : Finset ASN}
    {offers : List (Offer PK S)} (seen : R ⊆ w.receivers)
    (inventory : w.policies = offers.map Offer.policy)
    (before : ∀ o ∈ offers, admit c .dual o.db o.link o.packet = true) :
    (∀ o ∈ offers, o.link.receiver ∈ R →
      admit c o.receiverPhase o.db o.link (retired o.packet) = true) ↔
      R ⊆ w.acceptsPQAlone := by
  constructor
  · intro all v hv
    refine w.mem_acceptsPQAlone.mpr ⟨seen hv, ?_⟩
    intro p hp
    rw [inventory] at hp
    obtain ⟨o,mem,eq⟩ := List.mem_map.mp hp
    simp only [Offer.policy, Prod.mk.injEq] at eq
    rw [← eq.2]
    exact (after_removal_iff (before o mem)).mp (all o mem (by rw [eq.1]; exact hv))
  · intro ready o mem hv
    apply (after_removal_iff (before o mem)).mpr
    apply (w.mem_acceptsPQAlone.mp (ready hv)).2
    rw [inventory]
    exact List.mem_map.mpr ⟨o,mem,rfl⟩

end NetworkPQC.BGP.Transition
