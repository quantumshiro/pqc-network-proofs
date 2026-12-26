import NetworkPQC.BGP.Deployment

/-!
# Compatibility and retirement

The local requirement and the sender's offered blocks are distinct.
Removing the legacy block is a planned sender action, never an automatic
receiver fallback on a verification or size error.
-/

namespace NetworkPQC.BGP.Transition

open Export

variable {PK S : Type}

def Compatible (emit requireAt : Phase) : Prop :=
  ∀ l, requireAt.requires l = true → emit.requires l = true

/-- Complete phase compatibility matrix. -/
theorem compatible_iff (emit requireAt : Phase) :
    Compatible emit requireAt ↔ emit = .dual ∨ emit = requireAt := by
  cases emit <;> cases requireAt <;> simp [Compatible, Lane.forall, Phase.requires]

theorem must_offer {sign : Signer S} {c : Crypto PK S} {db : Snapshot PK} {s : Session}
    {emit useAt : Phase} {n : Prefix} {path : Path} {extra : Nat}
    (h : admit c useAt db s (generate sign emit n s.receiver path extra) = true) :
    Compatible emit useAt := by
  intro l hl
  obtain ⟨ss, hb, _⟩ := ((admit_iff.mp h).2.2 l hl).block
  rw [generate_block] at hb
  split at hb
  · assumption
  · contradiction

/-- Neutral readiness: before deciding compatibility, require the sender
to have each advertised signing capability, and the receiver to have each
of its own authorization views. This does not assert that they overlap. -/
theorem rollout_iff {sign : Signer S} {c : Crypto PK S} {db : Snapshot PK} {s : Session}
    {emit useAt : Phase} {n : Prefix} {path : Path} {extra : Nat}
    (sessionOk : s.bgpsec = true ∧ validAS s.receiver = true ∧ n.wellFormed = true)
    (pathOk : path.head?.map Hop.asn = some s.peer ∧ path.all Hop.ok = true ∧
      s.receiver ∉ expand path)
    (capable : ∀ l, emit.requires l = true → ∀ h ∈ path, CanSign c db sign l h)
    (views : ∀ l, useAt.requires l = true → (db l).ready = true ∧
      ∃ v ∈ (db l).vrps, v.Matches n (origin path)) :
    let u := generate sign emit n s.receiver path extra
    admit c useAt db s u = true ↔
      (emit = .dual ∨ emit = useAt) ∧ u.bytes c ≤ limit s.extended := by
  intro u
  constructor
  · intro ha
    exact ⟨(compatible_iff _ _).mp (must_offer ha), (admit_iff.mp ha).1⟩
  · rintro ⟨matchPhases, size⟩
    have ready : Ready c db s sign emit useAt n path :=
      ⟨sessionOk.1, sessionOk.2.1, sessionOk.2.2, pathOk.1, pathOk.2.1, pathOk.2.2,
        (compatible_iff _ _).mpr matchPhases, capable, views⟩
    exact (round_trip_iff ready extra).mpr size

def retired (u : Update S) : Update S := {u with classical := none}

theorem retired_bytes (u : Update S) (c : Crypto PK S) :
    (retired u).bytes c + blockBytes (c.size .classical) u.classical = u.bytes c := by
  simp only [retired, Update.bytes, blockBytes]
  omega

/-- No extra cryptographic assumption or re-signing is needed for the
remaining PQ block. The signed input does not mention the other block. -/
theorem retirement_preserves_pq {c : Crypto PK S} {db : Snapshot PK}
    {s : Session} {u : Update S} {p : Phase}
    (ha : admit c p db s u = true) (hp : p ≠ .legacy) :
    admit c .pqOnly db s (retired u) = true := by
  obtain ⟨sz, wf, _⟩ := admit_iff.mp ha
  have pq := admit_pq hp ha
  refine admit_iff.mpr ⟨?_, ?_, ?_⟩
  · have h := retired_bytes u c
    omega
  · refine ⟨wf.secure, wf.receiver, wf.net, wf.exclusive, wf.peer, wf.hops, wf.noLoop, ?_, ?_⟩
    · obtain ⟨ss, he, _⟩ := pq.block
      exact Or.inr (Option.isSome_iff_exists.mpr ⟨ss, he⟩)
    · rintro (_|_)
      · rfl
      · exact wf.blocks .pq
  · rintro (_|_) h
    · contradiction
    · exact ⟨pq.ready, pq.block, pq.jobs, pq.originValid⟩

/-- A dual-capable sender can deliver the identical UPDATE to receivers
in all three phases at a fixed session and snapshot. -/
theorem mixed_phase_overlap {c : Crypto PK S} {db : Snapshot PK} {s : Session}
    {u : Update S} (ha : admit c .dual db s u = true) (p : Phase) :
    admit c p db s u = true := by
  obtain ⟨old, pq⟩ := (dual_iff_both _ _ _ _).mp ha
  cases p <;> assumption

/-- A global cutover cannot be inferred from any one AS's local cutover.
An old-only receiver and a PQ-only receiver require a dual emission for a
single generated update to be acceptable to both. -/
theorem overlap_needs_dual {c : Crypto PK S} {db db' : Snapshot PK} {s : Session}
    {sign : Signer S} {emit : Phase} {n : Prefix} {path : Path} {extra : Nat}
    (h1 : admit c .legacy db s (generate sign emit n s.receiver path extra) = true)
    (h2 : admit c .pqOnly db' s (generate sign emit n s.receiver path extra) = true) :
    emit = .dual := by
  have a := (compatible_iff _ _).mp (must_offer h1)
  have b := (compatible_iff _ _).mp (must_offer h2)
  cases emit <;> simp_all

end NetworkPQC.BGP.Transition
