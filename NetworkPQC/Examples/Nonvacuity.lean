import NetworkPQC.Examples.Scenarios

/-! Explicit worlds for both a successful run and a failed implication. -/

namespace NetworkPQC.Examples

open BGP

/-- A concrete two-entry signing journal and two export intentions.
The fixtures are declared independently of admission and signature checking. -/
def history : World Nat Nat where
  honest _ := True
  licensed n a := n = v4 ∧ a = 64496
  owns _ a k pk := (a = 64496 ∧ k = 1 ∧ pk = 11) ∨ (a = 64497 ∧ k = 2 ∧ pk = 12)
  queried pk m :=
    (pk = 11 ∧ m = ⟨64497, [{asn := 64496}], [], .pq, v4⟩) ∨
    (pk = 12 ∧ m = ⟨64498, path, [inner .pq], .pq, v4⟩)
  sent a dst n p := n = v4 ∧
    ((a = 64496 ∧ dst = 64497 ∧ p = [{asn := 64496}]) ∨
      (a = 64497 ∧ dst = 64498 ∧ p = path))

theorem trust_witness : Faithful history .pq (db .pq) := by
  constructor
  · intro v hv n a hm
    simp [db, good] at hv
    subst v
    rcases hm with ⟨⟨ha, xs, he⟩, hlen, _, horigin, _⟩
    have small : xs = [] := by
      rw [he, List.length_append] at hlen
      change 4 + xs.length ≤ 4 at hlen
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst xs
    rw [List.append_nil] at he
    change v4.afi = n.afi at ha
    change n.bits = v4.bits at he
    change n = v4 ∧ a = 64496
    exact ⟨by cases n; simp_all [root, v4], horigin.symm⟩
  · intro b hb
    simp [db, good] at hb
    rcases hb with rfl | rfl
    · exact .inl ⟨rfl, rfl, rfl⟩
    · exact .inr ⟨rfl, rfl, rfl⟩

theorem discipline_witness : Disciplined history .pq := by
  intro h k pk dst older prev n _ _ hq
  simp only [history, Message.mk.injEq] at hq ⊢
  rcases hq with ⟨_, rfl, he, _, _, rfl⟩ | ⟨_, rfl, he, _, _, rfl⟩
  · rw [he]
    cases he
    exact ⟨rfl, .inl ⟨rfl, rfl, rfl⟩⟩
  · rw [he]
    cases he
    exact ⟨rfl, .inr ⟨rfl, rfl, rfl⟩⟩

theorem no_fresh_witness : ¬FreshAt history toy db edge both .pq := by
  rintro ⟨j, hj, _, pk, _, hv, hf⟩
  have hmem : j ∈ [⟨64497, ⟨64498, path, [inner .pq], .pq, v4⟩, outer .pq⟩,
      ⟨64496, ⟨64497, [{asn := 64496}], [], .pq, v4⟩, inner .pq⟩] := hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · simp [toy, tokenCheck, inner, outer, offset] at hv
    exact hf (.inr ⟨hv, rfl⟩)
  · simp [toy, tokenCheck, inner, outer, offset] at hv
    exact hf (.inl ⟨hv, rfl⟩)

/-- A concrete, nonempty witness discharges all assumptions of pq_safe. -/
theorem nonvacuous :
    admit toy .dual db edge both = true ∧ Faithful history .pq (db .pq) ∧
    Disciplined history .pq ∧ ¬FreshAt history toy db edge both .pq ∧ Safe history edge both :=
  ⟨genuine_round_trip.1, trust_witness, discipline_witness, no_fresh_witness,
    pq_safe genuine_round_trip.1 (by decide) trust_witness discipline_witness no_fresh_witness⟩

/-- A scenario without an export journal: we make no claim that the
classical lane is sound. PQ remains sound on the received work list. -/
def noExports : World Nat Nat :=
  {history with queried := fun _ _ => False, sent := fun _ _ _ _ => False}

theorem baseline_not_pq_safe :
    baseline toy db allSuites edge oldOnly = .valid ∧
    Faithful noExports .pq (db .pq) ∧ Disciplined noExports .pq ∧
    ¬FreshAt noExports toy db edge oldOnly .pq ∧ ¬Safe noExports edge oldOnly := by
  refine ⟨disjunction_insufficient.2.2.2.2.1, ⟨trust_witness.resources, trust_witness.bindings⟩,
    ?_, ?_, ?_⟩
  · intro _ _ _ _ _ _ _ _ _ h
    exact h.elim
  · rintro ⟨j, hj, _⟩
    exact List.not_mem_nil (show j ∈ [] from hj)
  · intro h
    exact h.provenance [] {asn := 64497} [{asn := 64496}] rfl trivial

end NetworkPQC.Examples
