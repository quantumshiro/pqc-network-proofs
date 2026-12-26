import NetworkPQC.BGP.Adoption

/-!
# What counts as use in a BGPsec experiment?

The log records actual requests made at local instruments, not inferred
activity at remote ASes. Signing is counted at successful generation, even
if a later size check rejects the packet. Verification means a successful
check of the complete PQ block on a well-formed, in-budget UPDATE. It can
be run explicitly in observation mode, independently of origin authority.
-/

namespace NetworkPQC.BGP.Measurement

open Adoption Export

variable {PK S : Type}

structure Signing (S : Type) where
  speaker : Hop
  input : Message S

structure Checking (PK S : Type) where
  session : Session
  db : Snapshot PK
  update : Update S

def Signing.success (sign : Signer S) (e : Signing S) : Bool :=
  decide (e.input.lane = .pq) && (sign .pq e.speaker e.input).isSome

def Checking.success (c : Crypto PK S) (e : Checking PK S) : Bool :=
  decide (e.update.bytes c ≤ limit e.session.extended) && layout c e.session e.update &&
    verified c e.db e.session e.update .pq

structure Log (PK S : Type) where
  signatures : List (Signing S)
  checks : List (Checking PK S)

def observe (population installed : Finset ASN) (policies : List (ASN × Phase))
    (sign : Signer S) (c : Crypto PK S) (log : Log PK S) : Survey ASN :=
  ⟨population, installed,
    (log.signatures.filter (Signing.success sign)).map (·.speaker.asn),
    (log.checks.filter (Checking.success c)).map (·.session.receiver), policies⟩

variable {U I : Finset ASN} {policies : List (ASN × Phase)} {sign : Signer S}
  {c : Crypto PK S} {log : Log PK S} {a : ASN}

theorem signer_iff :
    a ∈ (observe U I policies sign c log).signers ↔
      ∃ e ∈ log.signatures, e.input.lane = .pq ∧
        (∃ seg, sign .pq e.speaker e.input = some seg) ∧ e.speaker.asn = a := by
  simp only [observe, Survey.signers, List.mem_toFinset, List.mem_map, List.mem_filter,
    Signing.success, Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists, and_assoc]

theorem checker_iff :
    a ∈ (observe U I policies sign c log).verifiers ↔
      ∃ e ∈ log.checks, e.update.bytes c ≤ limit e.session.extended ∧
        WellFormed c e.session e.update ∧ verified c e.db e.session e.update .pq = true ∧
        e.session.receiver = a := by
  simp only [observe, Survey.verifiers, List.mem_toFinset, List.mem_map, List.mem_filter,
    Checking.success, Bool.and_eq_true, decide_eq_true_eq, layout_iff, and_assoc]

/-- A successful protected admission contributes receiver activity when
that check was logged. No current signing event follows from reception. -/
theorem admitted_used {e : Checking PK S} {p : Phase}
    (record : e ∈ log.checks) (need : p.requires .pq = true)
    (admitted : admit c p e.db e.session e.update = true) :
    e.session.receiver ∈ (observe U I policies sign c log).users := by
  obtain ⟨size,wf,blocks⟩ := admit_iff.mp admitted
  have ev := (evidence_iff wf).mpr (blocks .pq need)
  simp only [evidence, Bool.and_eq_true] at ev
  exact Finset.mem_union_right _ (checker_iff.mpr ⟨e,record,size,wf,ev.1.2,rfl⟩)

/-- A successful signature on an unrelated prefix never becomes proof
of successful delivery of this one. This stronger metric uses log entries
matched to both the receiving AS and the prefix of each named request. -/
def received (c : Crypto PK S) (log : Log PK S) (dst : ASN) (n : Prefix) : Bool :=
  log.checks.any fun e => decide (e.session.receiver = dst ∧ e.update.nlri = n) &&
    admit c .pqOnly e.db e.session e.update

theorem received_iff {n : Prefix} :
    received c log a n = true ↔
    ∃ e ∈ log.checks, e.session.receiver = a ∧ e.update.nlri = n ∧
      admit c .pqOnly e.db e.session e.update = true := by
  simp only [received, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

theorem received_implies_verification {n : Prefix} (seen : received c log a n = true) :
    a ∈ (observe U I policies sign c log).verifiers := by
  obtain ⟨e,record,eq,-,ok⟩ := received_iff.mp seen
  obtain ⟨size,wf,blocks⟩ := admit_iff.mp ok
  have ev := (evidence_iff wf).mpr (blocks .pq rfl)
  simp only [evidence, Bool.and_eq_true] at ev
  exact checker_iff.mpr ⟨e,record,size,wf,ev.1.2,eq⟩

/-- A log may contain observation-only checks. "received" records what
passed a PQ-only reevaluation, not the original route-selection decision. -/
theorem no_signing_from_reception (empty : log.signatures = []) :
    (observe U I policies sign c log).signers = ∅ := by
  simp [observe, Survey.signers, empty]

end NetworkPQC.BGP.Measurement
