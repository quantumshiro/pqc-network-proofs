module

public import NetworkPQC.Core.Policy

@[expose] public section

/-!
# IKEv2 initial SA, one normalized proposal (RFC 9370 §2.2.1)

A method is an abstract identifier for a transform including normalized
attributes. The numbers below are not wire Transform IDs. Omitted ADDKE
slots are represented by an empty offer and a forced NONE choice. Once
the proposal is checked, only non-NONE methods require exchanges.
-/

namespace NetworkPQC.IKEv2

abbrev Method := Nat

structure Peer where
  intermediate : Bool
  methods : List Method
  deriving Repr, DecidableEq

structure Proposal where
  first : List Method
  slots : List (List (Option Method))
  deriving Repr, DecidableEq

structure Choice where
  first : Method
  slots : List (Option Method)
  deriving Repr, DecidableEq

/-- One session, starting at successful completion of IKE_SA_INIT.
The tag names the complete INIT context including both messages. -/
structure Init where
  tag : Nat
  initiator : Peer
  responder : Peer
  proposal : Proposal
  choice : Choice
  deriving Repr, DecidableEq

def effective (xs : List (Option Method)) : List Method := xs.filterMap id

def Choice.extra (c : Choice) := effective c.slots

def Choice.methods (c : Choice) := c.first :: c.extra

/-- A hole ([]) stands for an omitted transform type. An explicit NONE
choice is only accepted if the offer included it. -/
def slotsOK : List (List (Option Method)) → List (Option Method) → Bool
  | [], [] => true
  | offer :: offers, pick :: picks =>
    (if offer.isEmpty then pick.isNone else decide (pick ∈ offer)) &&
      slotsOK offers picks
  | _, _ => false

/-- The local profile also excludes reusing the initial method in ADDKE.
Method identifiers are canonical and the two peers' inventories are fixed. -/
def Init.Agreed (x : Init) : Prop :=
  x.choice.first ∈ x.proposal.first ∧ x.proposal.slots.length ≤ 7 ∧
  slotsOK x.proposal.slots x.choice.slots = true ∧
  (∀ offer ∈ x.proposal.slots, offer ≠ [] →
    x.initiator.intermediate = true ∧ x.responder.intermediate = true) ∧
  x.choice.methods.Nodup ∧
  ∀ m ∈ x.choice.methods, m ∈ x.initiator.methods ∧ m ∈ x.responder.methods

instance (x : Init) : Decidable x.Agreed := by unfold Init.Agreed; infer_instance

variable {os : List (List (Option Method))} {xs : List (Option Method)}
  {x : Init} {m : Method} {pq : Method → Bool}

theorem slots_length (valid : slotsOK os xs = true) : xs.length = os.length := by
  induction os generalizing xs with
  | nil => cases xs <;> simp_all [slotsOK]
  | cons o os ih =>
    cases xs with
    | nil => simp [slotsOK] at valid
    | cons h t =>
      rw [slotsOK,Bool.and_eq_true] at valid
      simp [ih valid.2]

theorem offered (valid : slotsOK os xs = true) (sel : m ∈ effective xs) :
    ∃ o ∈ os, some m ∈ o := by
  induction os generalizing xs with
  | nil => cases xs <;> simp_all [slotsOK,effective]
  | cons o os ih =>
    cases xs with
    | nil => simp [slotsOK] at valid
    | cons h t =>
      rw [slotsOK,Bool.and_eq_true] at valid
      have mem : h = some m ∨ m ∈ effective t := by
        cases h <;> simpa [effective,eq_comm] using sel
      rcases mem with rfl | inTail
      · have head := valid.1
        refine ⟨o,List.mem_cons_self,?_⟩
        cases o <;> simp_all
      · obtain ⟨p,hp,mp⟩ := ih valid.2 inTail
        exact ⟨p,List.mem_cons_of_mem _ hp,mp⟩

theorem Init.Agreed.bound (ok : x.Agreed) : x.choice.extra.length ≤ 7 :=
  Nat.le_trans (List.length_filterMap_le id x.choice.slots) (by
    rw [slots_length ok.2.2.1]; exact ok.2.1)

theorem Init.Agreed.support (ok : x.Agreed) (sel : m ∈ x.choice.extra) :
    x.initiator.intermediate = true ∧ x.responder.intermediate = true := by
  obtain ⟨o,ho,hm⟩ := offered ok.2.2.1 sel
  exact ok.2.2.2.1 o ho (by rintro rfl; simp at hm)

/-- If the initial exchange is classical, a PQ contribution needs a
common method and negotiated IKE_INTERMEDIATE support on BOTH peers. -/
theorem Init.Agreed.shared_pq (ok : x.Agreed) (old : pq x.choice.first = false)
    (uses : ∃ k ∈ x.choice.methods, pq k = true) :
    x.initiator.intermediate = true ∧ x.responder.intermediate = true ∧
      ∃ k ∈ x.initiator.methods, k ∈ x.responder.methods ∧ pq k = true := by
  obtain ⟨k,hk,post⟩ := uses
  obtain ⟨hi,hr⟩ := ok.2.2.2.2.2 k hk
  rcases List.mem_cons.mp hk with rfl | extra
  · simp [old] at post
  · obtain ⟨i,r⟩ := ok.support extra
    exact ⟨i,r,k,hi,hr,post⟩

end NetworkPQC.IKEv2
