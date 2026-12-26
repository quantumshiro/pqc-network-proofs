import NetworkPQC.BGP.Provenance
import NetworkPQC.BGP.Capacity
import NetworkPQC.Core.OracleBound

/-!
# BGPsec application of the VCVio bound

The game challenges one public key. A second honest key is not silently
treated as the challenge key. Its possible failure is accounted for in
'Residual', as are the trust store, signer discipline and log interpretation.
-/

open MeasureTheory OracleSpec OracleComp ENNReal
open scoped Classical

namespace NetworkPQC.BGP.Risk

noncomputable section

universe u

variable {ι : Type u} {spec : OracleSpec ι} {M PK SK S : Type}

abbrev Sample (M PK S : Type) := Batch.Outcome M PK S (Update S)

def pairs (encode : Message S → M) (s : Session) (u : Update S) : List (M × S) :=
  (u.work s.receiver .pq).map fun j => (encode j.msg, j.segment.sig)

theorem jobs_lane {l : Lane} {n : Prefix} {dst : ASN} {path : Path}
    {ss : List (Segment S)} {j : Job S} (h : j ∈ jobs l n dst path ss) :
    j.msg.lane = l := by
  induction path generalizing ss dst with
  | nil => simp [jobs] at h
  | cons a as' ih =>
    cases ss with
    | nil => simp [jobs] at h
    | cons b bs =>
      rw [jobs, List.mem_cons] at h
      rcases h with rfl | h
      · rfl
      · exact ih h

/-- A failure outside the one challenged key. This is an explicit event,
not assumed to be negligible. The log clause requires only reconciliation
for the precise messages presented for this key. -/
def Residual (encode : Message S → M) (c : Crypto PK S) (db : PK → Snapshot PK)
    (s : Session) (env : Sample M PK S → World PK S) (o : Sample M PK S) : Prop :=
  ¬ Faithful (env o) .pq (db o.1 .pq) ∨ ¬ Disciplined (env o) .pq ∨
    ∃ j ∈ o.2.1.work s.receiver .pq, (env o).honest j.signer ∧
      ∃ pk, (⟨j.signer, j.segment.ski, pk⟩ : Binding PK) ∈ (db o.1 .pq).keys ∧
        c.verify pk j.msg j.segment.sig = true ∧ ¬(env o).queried pk j.msg ∧
        (pk ≠ o.1 ∨ o.2.2.wasQueried (encode j.msg) = true)

def unsafeImport (c : Crypto PK S) (p : Phase) (db : PK → Snapshot PK)
    (s : Session) (env : Sample M PK S → World PK S) (o : Sample M PK S) : Prop :=
  admit c p (db o.1) s o.2.1 = true ∧ ¬ Safe (env o) s o.2.1

/-- Bridge from the path theorem to a fresh encoded message. No assumption
that a random-oracle verifier is deterministic is made here. The deterministic
interface is stated in the probability theorem below. -/
theorem expose (encode : Message S → M) (c : Crypto PK S) {p : Phase} (hp : p ≠ .legacy)
    (db : PK → Snapshot PK) (s : Session) (env : Sample M PK S → World PK S)
    (check : PK → M → S → Bool)
    (compat : ∀ pk m σ, m.lane = .pq → c.verify pk m σ = true →
      check pk (encode m) σ = true)
    (width : Nat) (lo : WidthFloor c .pq width) (o : Sample M PK S)
    (bad : unsafeImport c p db s env o) (ok : ¬ Residual encode c db s env o) :
    (pairs encode s o.2.1).length ≤ capacity s.extended 44 [width] ∧
      ∃ pair ∈ pairs encode s o.2.1, check o.1 pair.1 pair.2 = true ∧
        o.2.2.wasQueried pair.1 ≠ true := by
  have need : p.requires .pq = true := by cases p <;> simp_all [Phase.requires]
  refine ⟨?_, ?_⟩
  · rw [pairs, List.length_map]
    exact (work_length_le _ _ _).trans (pq_length_bound bad.1 hp width lo)
  · rcases unsafe_requires_failures bad.1 bad.2 .pq need with ht | hd | fresh
    · exact (ok (.inl ht)).elim
    · exact (ok (.inr (.inl hd))).elim
    obtain ⟨j, hj, hh, pk, hk, hv, hq⟩ := fresh
    have he : ¬ (pk ≠ o.1 ∨ o.2.2.wasQueried (encode j.msg) = true) :=
      fun h => ok (.inr (.inr ⟨j, hj, hh, pk, hk, hv, hq, h⟩))
    have eq : pk = o.1 := by_contra fun h => he (.inl h)
    subst pk
    exact ⟨_, List.mem_map_of_mem hj, compat _ _ _ (jobs_lane hj) hv, fun h => he (.inr h)⟩

/-- **Quantitative path safety.** The error budget is a residual event plus
a finite sum of standard single-key EUF-CMA advantages for actual VCVio
adversaries. The maximum number of terms is derived from the wire budget. -/
theorem unsafe_probability_le (alg : SignatureAlg (OracleComp spec) M PK SK S)
    (runtime : ProbCompRuntime (OracleComp spec))
    (client : Batch.Client spec M PK S (Update S))
    (encode : Message S → M) (fallback : M × S) (check : PK → M → S → Bool)
    (c : Crypto PK S) {p : Phase} (hp : p ≠ .legacy)
    (db : PK → Snapshot PK) (s : Session) (env : Sample M PK S → World PK S)
    (hv : ∀ pk m σ, alg.verify pk m σ = pure (check pk m σ))
    (compat : ∀ pk m σ, m.lane = .pq → c.verify pk m σ = true →
      check pk (encode m) σ = true)
    (width : Nat) (lo : WidthFloor c .pq width) :
    Batch.probability alg runtime client {o | unsafeImport c p db s env o} ≤
      Batch.probability alg runtime client {o | Residual encode c db s env o} +
        ∑ i : Fin (capacity s.extended 44 [width]),
          SignatureAlg.unforgeableAdvantage runtime
            (Batch.reduce alg client (pairs encode s) fallback i.val) := by
  let : MeasurableSpace (Sample M PK S) := ⊤
  let residual := {o | Residual encode c db s env o}
  let bad := {o | unsafeImport c p db s env o}
  have cover : bad ⊆ residual ∪ (bad \ residual) :=
    fun o h => (Classical.em (o ∈ residual)).elim Or.inl (fun hr => Or.inr ⟨h, hr⟩)
  let μ := runtime.evalDist (Batch.run alg client)
  change μ bad ≤ μ residual + _
  refine (measure_mono cover).trans ((measure_union_le _ _).trans (add_le_add le_rfl ?_))
  exact Batch.bound alg runtime client (pairs encode s) fallback check _
    (bad \ residual) hv fun o ho => expose encode c hp db s env check compat width lo o ho.1 ho.2

end

end NetworkPQC.BGP.Risk
