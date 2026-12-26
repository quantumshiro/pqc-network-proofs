import NetworkPQC.BGP.Receipts
import NetworkPQC.Examples.Adoption
import NetworkPQC.Threshold.Assessment
import NetworkPQC.Threshold.Sampling
import NetworkPQC.Threshold.Marginals

/-!
# From local PQ operations to an adoption survey and a coverage decision
-/

namespace NetworkPQC.Examples.Observation

open NetworkPQC.Adoption BGP Measurement NetworkPQC.Examples.Adoption

def calls : Log Nat Nat :=
  ⟨[⟨{asn := 64496},⟨64497,[{asn := 64496}],[],.pq,v4⟩⟩,
    ⟨{asn := 64497},⟨64498,path,[inner .pq],.pq,v4⟩⟩,
    ⟨{asn := 64499},⟨64498,path,[],.pq,v4⟩⟩],
   [⟨edge,db,both⟩, ⟨edge,db,both⟩, ⟨{edge with receiver := 64499},db,wrongPQ⟩]⟩

def measure (log : Log Nat Nat) :=
  observe population installed covered.policies logged toy log

/-- One signing attempt and one verification attempt failed. The same
receiver verified twice. Neither changes the distinct successful users. -/
theorem measured :
    (measure calls).counts = ⟨4,3,2,1⟩ ∧ (measure calls).signers = {64496,64497} ∧
    (measure calls).verifiers = {64498} ∧
    received toy calls 64498 v4 = true ∧ received toy calls 64498 moreSpecific = false ∧
    received toy calls 64499 v4 = false := by decide

theorem no_new_signature :
    let w := measure {calls with signatures := []}
    w.counts = ⟨4,1,0,1⟩ ∧ w.users = {64498} ∧
    assess w {64498} 0 [[[64496,64497]]] = false := by decide

theorem origin_distinct :
    let log : Log Nat Nat := ⟨[],[⟨edge,missingOriginPQ,both⟩]⟩
    (measure log).verifiers = {64498} ∧ received toy log 64498 v4 = false := by decide

theorem checked_history :
    witnessed toy logged calls 64498 v4 = true ∧
    Safe history edge both ∧
    witnessed toy logged {calls with signatures := []} 64498 v4 = false := by
  exact ⟨by decide, matched_safe (e := ⟨edge,db,both⟩) (c := toy) (log := calls)
    (by decide) trust_witness discipline_witness logged_records, by decide⟩

/-- The same two ASes issued PQ tokens in each window. In the other
window one token was for a different prefix. Even a valid reception
and identical activity sets cannot make it a matching signature event. -/
def activity (n : Prefix) : Log Nat Nat :=
  ⟨[⟨{asn := 64496},⟨64497,[{asn := 64496}],[],.pq,n⟩⟩,
    ⟨{asn := 64497},⟨64498,path,[inner .pq],.pq,v4⟩⟩],
    [⟨edge,db,both⟩]⟩

theorem wrong_prefix_history :
    let a := observe population installed covered.policies signer toy (activity v4)
    let b := observe population installed covered.policies signer toy (activity moreSpecific)
    a.Valid ∧ b.Valid ∧ a.signers = b.signers ∧ a.counts = b.counts ∧
      received toy (activity moreSpecific) 64498 v4 = true ∧
      witnessed toy signer (activity v4) 64498 v4 = true ∧
      witnessed toy signer (activity moreSpecific) 64498 v4 = false := by decide

def one : List (List (List Nat)) := [[[64496,64497]]]

theorem decisions :
    assess covered {64498} 0 one = true ∧
    assess covered {64498} 1 one = false ∧
    assess missing {64498} 0 one = false ∧
    assess optional {64498} 0 one = false ∧
    assessRange covered.signers installed 0 one = .guaranteed ∧
    assessRange missing.signers installed 0 one = .undetermined ∧
    assessRange covered.signers installed 1 one = .impossible := by decide

theorem exact_counts :
    Sampling.total 5 ⟨4,3,2,1⟩ = 240 ∧ Sampling.hits 5 2 1 3 ⟨4,3,2,1⟩ = 4 ∧
    Sampling.hits 5 2 1 2 ⟨4,3,2,1⟩ = 6 ∧
    Sampling.hits 5 2 1 3 ⟨5,5,0,5⟩ = 0 ∧
    Sampling.hits 5 2 1 3 ⟨5,5,5,5⟩ = 1 := by decide

/-- Even complete adoption under all three aggregate metrics does not
determine the signing role. Both of these windows are admissible. -/
theorem three_perfect_rates :
    let allCheck : Survey ASN :=
      ⟨population,population,[],[64496,64497,64498,64499,64500],
       [(64496,.dual),(64497,.dual),(64498,.dual),(64499,.dual),(64500,.dual)]⟩
    let alsoSign := {allCheck with signed := [64496,64497]}
    allCheck.rates = some (1,1,1) ∧ alsoSign.rates = some (1,1,1) ∧
    assess allCheck {64498} 0 one = false ∧ assess alsoSign {64498} 0 one = true := by
  decide +kernel

end NetworkPQC.Examples.Observation
