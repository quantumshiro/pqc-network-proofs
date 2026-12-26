import VCVio.CryptoFoundations.SignatureAlg.SigningOracle

/-!
# A reusable batch-to-EUF-CMA reduction

A client sees the public key and may adaptively use the ambient and signing
oracles. It returns arbitrary protocol data. For each possible position in
the decoded list we construct a standard VCVio adversary. No adversary needs
access to the signing log, and the positions need not be independent.
-/

open MeasureTheory OracleSpec OracleComp ENNReal
open scoped Classical

namespace NetworkPQC.Batch

noncomputable section

universe u

variable {ι : Type u} {spec : OracleSpec ι} {M PK SK S R : Type}

abbrev Client (spec : OracleSpec ι) (M PK S R : Type) :=
  PK → OracleComp (spec + (M →ₒ S)) R

abbrev Outcome (M PK S R : Type) := PK × R × QueryLog (M →ₒ S)

def run (alg : SignatureAlg (OracleComp spec) M PK SK S)
    (client : Client spec M PK S R) : OracleComp spec (Outcome M PK S R) := do
  let (pk, sk) ← alg.keygen
  let result ← alg.runWithSigningOracle pk sk (client pk)
  return (pk, result)

def probability (alg : SignatureAlg (OracleComp spec) M PK SK S)
    (runtime : ProbCompRuntime (OracleComp spec)) (client : Client spec M PK S R)
    (bad : Set (Outcome M PK S R)) : ℝ≥0∞ :=
  letI : MeasurableSpace (Outcome M PK S R) := ⊤
  runtime.evalDist (run alg client) bad

def pick (decode : R → List (M × S)) (fallback : M × S) (i : Nat) (r : R) : M × S :=
  (decode r)[i]?.getD fallback

def reduce (alg : SignatureAlg (OracleComp spec) M PK SK S)
    (client : Client spec M PK S R) (decode : R → List (M × S)) (fallback : M × S)
    (i : Nat) : alg.UnforgeableAdversary where
  main pk := pick decode fallback i <$> client pk

def win (check : PK → M → S → Bool) (decode : R → List (M × S))
    (fallback : M × S) (i : Nat) (o : Outcome M PK S R) : Bool :=
  let pair := pick decode fallback i o.2.1
  !o.2.2.wasQueried pair.1 && check o.1 pair.1 pair.2

/-- Verification at the protocol boundary is deterministic. Randomness in
key generation, signing, and the client is unrestricted. -/
theorem experiment_eq (alg : SignatureAlg (OracleComp spec) M PK SK S)
    (client : Client spec M PK S R) (decode : R → List (M × S)) (fallback : M × S)
    (check : PK → M → S → Bool) (i : Nat)
    (hv : ∀ pk m σ, alg.verify pk m σ = pure (check pk m σ)) :
    SignatureAlg.unforgeableExperiment (reduce alg client decode fallback i) =
      win check decode fallback i <$> run alg client := by
  simp only [SignatureAlg.unforgeableExperiment, reduce, SignatureAlg.runWithSigningOracle_map,
    bind_map_left, hv, pure_bind, run, map_bind, map_pure, win]
  rfl

/-- An application may choose any bad event. It suffices to exhibit one
fresh verifying pair in its decoded output, with an *event-local* bound. -/
theorem bound (alg : SignatureAlg (OracleComp spec) M PK SK S)
    (runtime : ProbCompRuntime (OracleComp spec)) (client : Client spec M PK S R)
    (decode : R → List (M × S)) (fallback : M × S)
    (check : PK → M → S → Bool) (cap : Nat) (bad : Set (Outcome M PK S R))
    (hv : ∀ pk m σ, alg.verify pk m σ = pure (check pk m σ))
    (expose : ∀ o ∈ bad, (decode o.2.1).length ≤ cap ∧
      ∃ pair ∈ decode o.2.1, check o.1 pair.1 pair.2 = true ∧
        o.2.2.wasQueried pair.1 ≠ true) :
    probability alg runtime client bad ≤
      ∑ i : Fin cap, SignatureAlg.unforgeableAdvantage runtime
        (reduce alg client decode fallback i.val) := by
  let : MeasurableSpace (Outcome M PK S R) := ⊤
  let μ := runtime.evalDist (run alg client)
  let events (i : Fin cap) := (win check decode fallback i.val) ⁻¹' {true}
  have cover : bad ⊆ ⋃ i : Fin cap, events i := by
    intro o ho
    obtain ⟨hlen, pair, hm, hc, fresh⟩ := expose o ho
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hm
    refine Set.mem_iUnion.mpr ⟨⟨i, lt_of_lt_of_le hi hlen⟩, ?_⟩
    change win check decode fallback i o = true
    simp [win, pick, List.getElem?_eq_getElem hi, he, hc, fresh]
  refine (measure_mono cover).trans ((measure_iUnion_fintype_le μ events).trans ?_)
  apply Finset.sum_le_sum
  intro i _
  rw [SignatureAlg.unforgeableAdvantage, experiment_eq alg client decode fallback check i.val hv,
    runtime.evalDist_map _ .of_discrete, Measure.map_apply .of_discrete .of_discrete]

end

end NetworkPQC.Batch
