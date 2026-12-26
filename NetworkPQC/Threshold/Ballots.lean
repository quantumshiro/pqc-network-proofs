import NetworkPQC.Core.Policy
import NetworkPQC.Threshold.Handover

/-!
# Connecting per-identity verification policy to the quorum inequalities

The ballot carries the two results returned by the signature verifiers
on the same voter, decision domain and value. It does not carry the
policy. Repetition or the presence of other decision domains is arbitrary.
-/

namespace NetworkPQC.Threshold.Ballots

open Finset

variable {V : Type} [DecidableEq V]

structure Ballot (V : Type) where
  id : V
  decision : Nat
  value : Bool
  evidence : Lane → Bool

/-- Count identities whose *policy* requires the PQ evidence bit. -/
def enforced (U : Finset V) (mode : V → Phase) : Finset V :=
  U.filter fun v => (mode v).requires .pq = true

def counted (U : Finset V) (mode : V → Phase) (d : Nat) (b : Bool)
    (xs : List (Ballot V)) : Finset V :=
  U.filter fun v => xs.any fun x =>
    decide (x.id = v ∧ x.decision = d ∧ x.value = b) && (mode v).passes x.evidence

def approve (U : Finset V) (mode : V → Phase) (d : Nat) (b : Bool)
    (xs : List (Ballot V)) (threshold : Nat) : Bool :=
  decide (threshold ≤ (counted U mode d b xs).card)

/-- Verifier assumption restricted to the good identities and this decision.
The evidence bits are local verification results, not declarations by voters. -/
def Authentic (G : Finset V) (d : Nat) (votes : V → Bool → Prop)
    (xs : List (Ballot V)) : Prop :=
  ∀ x ∈ xs, x.id ∈ G → x.decision = d → x.evidence .pq = true → votes x.id x.value

variable {U G A : Finset V} {mode : V → Phase} {d q : Nat} {b : Bool}
  {votes : V → Bool → Prop} {xs : List (Ballot V)} {v : V}

theorem counted_iff :
    v ∈ counted U mode d b xs ↔ v ∈ U ∧ ∃ x ∈ xs, x.id = v ∧ x.decision = d ∧
       x.value = b ∧ (mode v).passes x.evidence = true := by
  simp only [counted, mem_filter, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    and_assoc]

theorem approved_certificate (sub : G ⊆ enforced U mode)
    (auth : Authentic G d votes xs) (ok : approve U mode d b xs q = true) :
    Certificate U G q votes b := by
  refine ⟨_, filter_subset _ U, of_decide_eq_true ok, ?_⟩
  intro v hv good
  obtain ⟨_, x, hx, eq, domain, choice, pass⟩ := counted_iff.mp hv
  have need := (mem_filter.mp (sub good)).2
  have recorded := auth x hx (eq.symm ▸ good) domain
    ((Phase.passes_iff _ _).mp pass .pq need)
  rwa [eq, choice] at recorded

/-- Every abstract certificate can be realised by a list of results
satisfying precisely the verification assumption. Necessity here is over
all admissible verification results, without a model of cryptographic failure. -/
theorem certificate_realizable (mode : V → Phase) (d : Nat)
    (cert : Certificate U G q votes b) :
    ∃ xs, Authentic G d votes xs ∧ approve U mode d b xs q = true := by
  obtain ⟨A, sub, large, ok⟩ := cert
  let mk (v : V) : Ballot V := ⟨v, d, b, (mode v).requires⟩
  refine ⟨A.toList.map mk, ?_, decide_eq_true ?_⟩
  · intro x hx good _ _
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    exact ok v (mem_toList.mp hv) good
  · refine large.trans (card_le_card ?_)
    intro v hv
    apply counted_iff.mpr
    refine ⟨sub hv, mk v, List.mem_map.mpr ⟨v, mem_toList.mpr hv, rfl⟩, rfl, rfl, rfl, ?_⟩
    exact (Phase.passes_iff _ _).mpr fun _ need => need

/-- Universal consistency when the two approving verifiers can receive
different lists and may apply different per-identity policies. -/
def Consistent (U : Finset V) (first second : V → Phase) (d q r f : Nat) : Prop :=
  ∀ bad ⊆ U, bad.card ≤ f →
    let X := enforced U first \ bad
    let Y := enforced U second \ bad
    ∀ a b : V → Bool → Prop, (∀ v ∈ X ∩ Y, a v true → ¬ b v false) →
    ∀ xs ys, Authentic X d a xs → Authentic Y d b ys →
      approve U first d true xs q = true → approve U second d false ys r ≠ true

theorem consistent_iff (U : Finset V) (first second : V → Phase) (d q r f : Nat) :
    Consistent U first second d q r f ↔
      Handover U (enforced U first) (enforced U second) q r f := by
  constructor
  · intro h bad sub small a b lock x y
    obtain ⟨xs, ax, yes⟩ := certificate_realizable first d x
    obtain ⟨ys, by', no⟩ := certificate_realizable second d y
    exact h bad sub small a b lock xs ys ax by' yes no
  · intro h bad sub small X Y a b lock xs ys ax by' yes no
    exact h bad sub small a b lock
      (approved_certificate sdiff_subset ax yes) (approved_certificate sdiff_subset by' no)

theorem overlap_iff (first second : V → Phase) (d f : Nat) {r : Nat}
    (hq : q ≤ U.card) (hr : r ≤ U.card) :
    Consistent U first second d q r f ↔
    2 * U.card - (q + r) + f + 1 ≤ (enforced U first ∩ enforced U second).card := by
  rw [consistent_iff]
  exact handover_iff (show enforced U first ⊆ U from filter_subset ..) hq hr

/-- Fixed policy, same threshold: the precise protected population
counts only IDs with a mandatory PQ check, excluding optional upgrades. -/
theorem fixed_iff (mode : V → Phase) (d f : Nat) (hq : q ≤ U.card) :
    Consistent U mode mode d q q f ↔ 2 * (U.card - q) + f + 1 ≤ (enforced U mode).card := by
  rw [overlap_iff mode mode d f hq hq, inter_self]
  omega

theorem protected_iff (mode : V → Phase) (d f : Nat) (pos : 0 < q) (hq : q ≤ U.card) :
    Consistent U mode mode d q q f ∧ Robust (enforced U mode) f (fun G => Enough G q) ↔
      minPQ U.card q f ≤ (enforced U mode).card := by
  rw [fixed_iff mode d f hq, robust_enough_iff pos]
  unfold minPQ
  omega

end NetworkPQC.Threshold.Ballots
