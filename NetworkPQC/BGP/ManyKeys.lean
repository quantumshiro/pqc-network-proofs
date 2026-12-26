import NetworkPQC.BGP.MLDSA

/-!
# Multiple honest keys

The joint experiment is arbitrary. We state exactly what must be simulated
by the per-key signing experiments. Only the relevant marginal laws must
agree. There is no independence assumption about keys, routes or signers.
-/

namespace NetworkPQC.BGP.ManyKeys

open Octets Wire OracleComp OracleSpec MeasureTheory ENNReal
open scoped Classical

noncomputable section

variable {K Ω : Type}

/-- An observation at a router with finitely indexed challenge keys. -/
structure Trial (K : Type) where
  world : World Bytes Bytes
  db : Snapshot Bytes
  update : Update Bytes
  key : K → Bytes
  log : K → QueryLog (Bytes →ₒ Bytes)

def sample (k : K) (t : Trial K) : Risk.Sample Bytes Bytes Bytes :=
  (t.key k, t.update, t.log k)

def Unsafe (c : Crypto Bytes Bytes) (p : Phase) (s : Session) (t : Trial K) : Prop :=
  admit c p t.db s t.update = true ∧ ¬Safe t.world s t.update

/-- Trusted population and logging assumptions. In particular, each query
record for these *dedicated* keys must refer to a canonical signing input.
This excludes bypasses of the honest signing service. -/
structure Accounted (w : Nat) (t : Trial K) : Prop where
  trusted : Faithful t.world .pq (t.db .pq)
  discipline : Disciplined t.world .pq
  population : ∀ b ∈ (t.db .pq).keys, t.world.honest b.asn → ∃ i, t.key i = b.key
  reconcile : ∀ i msg, (t.log i).wasQueried msg = true →
    ∃ m, Canonical w m ∧ t.world.queried (t.key i) m ∧ encode m = msg

abbrev Attacker := Batch.Client unifSpec Bytes Bytes Bytes (Update Bytes)

def witness (a : MLDSA.ParameterSet) (s : Session)
    (o : Risk.Sample Bytes Bytes Bytes) : Prop :=
  (Risk.pairs encode s o.2.1).length ≤ capacity s.extended 44 [a.params.signatureBytes] ∧
    ∃ pair ∈ Risk.pairs encode s o.2.1,
      ML.check a o.1 pair.1 pair.2 = true ∧ o.2.2.wasQueried pair.1 ≠ true

/-- Deterministically locate a key with an unqueried accepted byte string.
The argument uses byte-level injectivity to reconcile the signing log. -/
theorem exposes (a : MLDSA.ParameterSet) (old : Bytes → Bytes → Bytes → Bool)
    {p : Phase} (hp : p ≠ .legacy) {s : Session} {t : Trial K}
    (bad : Unsafe (ML.crypto a old) p s t) (ok : Accounted a.params.signatureBytes t) :
    ∃ i, witness a s (sample i t) := by
  have need : p.requires .pq = true := by cases p <;> simp_all [Phase.requires]
  have failing := unsafe_requires_failures bad.1 bad.2 .pq need
  obtain ⟨j, hj, honest, pk, hk, hv, fresh⟩ :=
    (failing.resolve_left (not_not.mpr ok.trusted)).resolve_left (not_not.mpr ok.discipline)
  obtain ⟨i, he⟩ := ok.population _ hk honest
  change t.key i = pk at he
  subst pk
  refine ⟨i, ?_, _, List.mem_map_of_mem hj, ?_, ?_⟩
  · rw [Risk.pairs, List.length_map]
    exact (work_length_le _ _ _).trans (pq_length_bound bad.1 hp _ (ML.width_floor a old))
  · rw [ML.pq_compatible a old _ _ _ (Risk.jobs_lane hj)] at hv
    exact hv
  · intro h
    obtain ⟨m, hm, signed, eq⟩ := ok.reconcile i _ h
    have heq := bound_to_export (admit_iff.mp bad.1).2.1 (admit_pq hp bad.1)
      (ML.fixed a old) j hj hm eq.symm
    exact fresh (heq.symm ▸ signed)

variable [MeasurableSpace Ω]

/-- Explicit simulation boundary. A real application supplies one client
per key and establishes the marginal distribution equation for that client.
This is weaker than equality of the entire network and oracle traces. -/
def Marginals (a : MLDSA.ParameterSet) (fuel : Nat) (μ : Measure Ω)
    (observe : Ω → Trial K) (clients : K → Attacker) : Prop :=
  ∀ i E, μ ((fun ω => sample i (observe ω)) ⁻¹' E) =
    Batch.probability (ML.alg a fuel) ProbCompRuntime.probComp (clients i) E

def advantages (a : MLDSA.ParameterSet) (fuel : Nat) (s : Session)
    (client : Attacker) : ℝ≥0∞ :=
  ∑ i : Fin (capacity s.extended 44 [a.params.signatureBytes]),
    SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
      (Batch.reduce (ML.alg a fuel) client (Risk.pairs encode s) ([], []) i.val)

theorem single_key (a : MLDSA.ParameterSet) (fuel : Nat) (s : Session)
    (client : Attacker) :
    Batch.probability (ML.alg a fuel) ProbCompRuntime.probComp client {o | witness a s o} ≤
      advantages a fuel s client :=
  Batch.bound (ML.alg a fuel) ProbCompRuntime.probComp client (Risk.pairs encode s)
    ([], []) (ML.check a) _ _ (fun _ _ _ => rfl) (fun _ h => by
      simpa [witness, QueryLog.wasQueried_eq_decide_mem_map_fst] using h)

/-- Multi-key quantitative bound for one selected update. The first term
charges trust, governance, key-population or logging failures exactly once.
The second sums the explicit reductions over all keys and all possible
segment positions. This is conditional on the simulator equations. -/
theorem multi_key_bound [Fintype K] (a : MLDSA.ParameterSet) (fuel : Nat)
    (old : Bytes → Bytes → Bytes → Bool) {p : Phase} (hp : p ≠ .legacy)
    (s : Session) (μ : Measure Ω) (observe : Ω → Trial K) (clients : K → Attacker)
    (sim : Marginals a fuel μ observe clients) :
    μ {ω | Unsafe (ML.crypto a old) p s (observe ω)} ≤
      μ {ω | ¬Accounted a.params.signatureBytes (observe ω)} +
      ∑ i, advantages a fuel s (clients i) := by
  let outside := {ω | ¬Accounted a.params.signatureBytes (observe ω)}
  let casesAt (i : K) := (fun ω => sample i (observe ω)) ⁻¹' {o | witness a s o}
  have cover : {ω | Unsafe (ML.crypto a old) p s (observe ω)} ⊆
      outside ∪ ⋃ i, casesAt i := by
    intro ω h
    by_cases ok : Accounted a.params.signatureBytes (observe ω)
    · exact .inr (Set.mem_iUnion.mpr (exposes a old hp h ok))
    · exact .inl ok
  refine (measure_mono cover).trans ((measure_union_le _ _).trans (add_le_add le_rfl ?_))
  refine (measure_iUnion_fintype_le μ casesAt).trans (Finset.sum_le_sum ?_)
  intro i _
  dsimp only [casesAt]
  rw [sim i _]
  exact single_key a fuel s _

/-- Uniform per-position budget, for comparing differently sized networks.
The finite population is keys, not ASes. The coefficient charges every
position of every honest key, without any independence assumption.
Exceeding this upper bound's budget is not evidence of a real failure. -/
theorem population_bound [Fintype K] (a : MLDSA.ParameterSet) (fuel : Nat)
    (old : Bytes → Bytes → Bytes → Bool) {p : Phase} (hp : p ≠ .legacy)
    (s : Session) (μ : Measure Ω) (observe : Ω → Trial K) (clients : K → Attacker)
    (sim : Marginals a fuel μ observe clients) (δ ε : ℝ≥0∞)
    (outside : μ {ω | ¬Accounted a.params.signatureBytes (observe ω)} ≤ δ)
    (each : ∀ k, ∀ i : Fin (capacity s.extended 44 [a.params.signatureBytes]),
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
        (Batch.reduce (ML.alg a fuel) (clients k) (Risk.pairs encode s) ([], []) i.val) ≤ ε) :
    μ {ω | Unsafe (ML.crypto a old) p s (observe ω)} ≤
      δ + (Fintype.card K : ℝ≥0∞) * (capacity s.extended 44 [a.params.signatureBytes] * ε) := by
  refine (multi_key_bound a fuel old hp s μ observe clients sim).trans (add_le_add outside ?_)
  let cap := capacity s.extended 44 [a.params.signatureBytes]
  calc
    _ ≤ ∑ _ : K, ∑ _ : Fin cap, ε :=
      Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ => each k i
    _ = _ := by simp [cap, nsmul_eq_mul]

end

end NetworkPQC.BGP.ManyKeys
