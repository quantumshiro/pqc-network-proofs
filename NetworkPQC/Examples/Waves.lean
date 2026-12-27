import NetworkPQC.BGP.Waves
import NetworkPQC.Examples.Regression

/-!
# Coordinating five ASes across four independent advertisements

The first two sessions can carry each single block but need Extended
Messages for dual emission. The remaining two can bridge on basic links.
Each session has its own origin and independent one-hop workload.
-/

namespace NetworkPQC.Examples.Waves

open BGP BGP.Waves Migration

def nodes : Finset ASN := {64496,64497,64498,64499,64500}

def feeds (first second : Bool) : List (Test ASN) :=
  [sized 64496 64497 (47 + 1550) 1 72 2420 first true,
   sized 64497 64498 (47 + 1550) 1 72 2420 second true,
   sized 64498 64499 47 1 72 2420 false true,
   sized 64499 64500 47 1 72 2420 false true]

def width (first second : Bool) := minimum nodes (needs (feeds first second))

def compare : List Nat := [width false false, width true false, width true true]

def cohort (first second : Bool) := required nodes (needs (feeds first second)) {64498}

variable (first second : Bool) (m k : Nat)

theorem scope : Scoped (feeds first second) nodes := by
  unfold Scoped
  cases first <;> cases second <;> decide

theorem ends : endpoints (feeds first second) = true := by
  cases first <;> cases second <;> decide

theorem width_eq : width first second =
    if first && second then 1 else if first || second then 2 else 3 := by
  cases first <;> cases second <;> decide +kernel

theorem widths : compare = [3,2,1] := by
  simp [compare, width_eq]

theorem cohort_eq : cohort first second =
    if second then {64498} else if first then {64497,64498} else {64496,64497,64498} := by
  cases first <;> cases second <;> decide +kernel

theorem cohort_sizes :
    [(cohort false false).card, (cohort true false).card, (cohort true true).card] = [3,2,1] := by
  simp only [cohort_eq]
  decide

theorem atomic_exact :
    (∃ time, Atomic (feeds first second) nodes time ∧ AtMost nodes time k) ↔
      width first second ≤ k := by
  rw [atomic_minimum (scope first second), and_iff_right (ends first second)]
  rfl

/-- Even unbounded atomic batches cannot separate the target from 64496
at the checkpoint until at least one of the first two links is extended. -/
theorem frozen_exact :
    Checkpoint nodes {64498} {64496} (feeds first second) m k ↔
      (first || second) = true ∧ (cohort first second).card ≤ m ∧ width first second ≤ k := by
  rw [checkpoint_iff (scope first second) (by decide), and_iff_right (ends first second)]
  have h : Disjoint (cohort first second) {64496} ↔ (first || second) = true := by
    rw [cohort_eq]
    cases first <;> cases second <;> decide
  rw [← h, and_comm, and_assoc]
  rfl

theorem frozen_impossible : ¬ Checkpoint nodes {64498} {64496} (feeds false false) m k := by
  simp [frozen_exact]

/-- Extending exactly one link gives the same global width in both
placements. Only one placement lets 64498 switch alone. -/
theorem placement_matters :
    width true false = width false true ∧
    ¬ Checkpoint nodes {64498} {64496} (feeds true false) 1 2 ∧
    Checkpoint nodes {64498} {64496} (feeds false true) 1 2 := by
  simp only [frozen_exact, width_eq, cohort_eq]
  decide

theorem interleaved_exact :
    (∃ time, Interleaved (feeds first second) nodes time ∧ AtMost nodes time k) ↔
      first = true ∧ second = true ∧ 1 ≤ k := by
  rw [interleaved_minimum (scope first second), and_iff_right (ends first second)]
  change width first second ≤ min 1 k ↔ _
  rw [width_eq, le_min_iff]
  cases first <;> cases second <;> simp

/-- Allowing arbitrarily large batches does not help when any subset
of a batch can become visible before the rest. -/
theorem interleaving_possible :
    (∃ time, Interleaved (feeds first second) nodes time) ↔
      first = true ∧ second = true := by
  constructor
  · rintro ⟨time,h⟩
    have bound : AtMost nodes time nodes.card :=
      fun _ => Finset.card_le_card (Finset.filter_subset _ _)
    obtain ⟨a,b,_⟩ := (interleaved_exact first second nodes.card).mp ⟨time,h,bound⟩
    exact ⟨a,b⟩
  · rintro ⟨a,b⟩
    obtain ⟨time,h,_⟩ := (interleaved_exact first second 1).mpr ⟨a,b,le_rfl⟩
    exact ⟨time,h⟩

def request (src : ASN) (l : Lane) : Message Nat :=
  ⟨src+1,[{asn := src}],[],l,v4⟩

/-- Each signing tape answers only the specified speaker and exact input. -/
def oneSigner (src : ASN) : Export.Signer Nat := fun l h msg =>
  if h = {asn := src} ∧ msg = request src l then some (inner l) else none

/-- Each peer has one authorized token per lane for this workload and
a local origin record. UPDATE overhead is 45 bytes for the /4 test prefix.
Two additional bytes bring this to the 47-byte baseline used in feeds. -/
def oneHop (src : ASN) (extra : Nat) (extended : Bool) : Feed Nat Nat :=
  let route : Path := [{asn := src}]
  let c : Crypto Nat Nat := {toy with
    verify := fun pk msg sig =>
      decide (pk = src ∧ msg = request src msg.lane ∧ sig = (inner msg.lane).sig)}
  let view : View Nat := ⟨true,[⟨v4,4,src⟩],[⟨src,1,src⟩]⟩
  ⟨⟨src+1,src,true,extended⟩,c,fun _ => view,oneSigner src,v4,route,2+extra,true⟩

theorem packet_sizes :
    let f := oneHop 64496 1550 false
    (f.packet .legacy).bytes f.crypto = 1702 ∧
    (f.packet .pqOnly).bytes f.crypto = 4050 ∧
    (f.packet .dual).bytes f.crypto = 4147 ∧
    f.bridge = false ∧ (oneHop 64496 1550 true).bridge = true := by decide

def workloads (first second : Bool) :=
  [oneHop 64496 1550 first, oneHop 64497 1550 second,
   oneHop 64498 0 false, oneHop 64499 0 false]

theorem contracts : (workloads first second).map Feed.contract = feeds first second := by
  cases first <;> cases second <;> decide +kernel

/-- All four origins may announce the test prefix. The journal records
one query per origin and lane, independently of link budgets and admission. -/
def origins : Finset ASN := {64496,64497,64498,64499}

def journal : World Nat Nat where
  honest _ := True
  licensed n a := n = v4 ∧ a ∈ origins
  owns _ a ski pk := a ∈ origins ∧ ski = 1 ∧ pk = a
  queried pk msg := pk ∈ origins ∧ msg = request pk msg.lane
  sent a dst n p := a ∈ origins ∧ dst = a+1 ∧ n = v4 ∧ p = [{asn := a}]

theorem discipline : Disciplined journal .pq := by
  intro h ski pk dst older prev n _ own query
  obtain ⟨speaker,_,rfl⟩ := own
  have input := query.2
  simp only [request,Message.mk.injEq] at input
  exact ⟨speaker,input.1,input.2.2.2.2,input.2.1⟩

theorem oneHop_evidence {src : ASN} {extra : Nat} {extended : Bool} (speaker : src ∈ origins) :
    let f := oneHop src extra extended
    Faithful journal .pq (f.db .pq) ∧ Placement.Records journal f.sign := by
  intro f
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro v hv n a hit
    simp [f,oneHop] at hv
    subst v
    obtain ⟨⟨afi,rest,bits⟩,len,_,rfl,_⟩ := hit
    have empty : rest = [] := by
      rw [bits,List.length_append] at len
      change 4 + rest.length ≤ 4 at len
      exact List.eq_nil_of_length_eq_zero (by omega)
    rw [empty,List.append_nil] at bits
    exact ⟨by cases n; simp_all [v4],speaker⟩
  · intro b hb
    simp [f,oneHop] at hb
    subst b
    exact ⟨speaker,rfl,rfl⟩
  · intro h msg seg _ signed
    change oneSigner src .pq h msg = some seg at signed
    unfold oneSigner at signed
    split at signed
    next ok =>
      obtain ⟨rfl,rfl⟩ := ok
      cases signed
      exact ⟨src,⟨speaker,rfl,rfl⟩,speaker,rfl⟩
    next => contradiction

theorem workload_evidence {f : Feed Nat Nat} (member : f ∈ workloads first second) :
    Faithful journal .pq (f.db .pq) ∧ Placement.Records journal f.sign := by
  simp [workloads] at member
  rcases member with rfl | rfl | rfl | rfl <;> apply oneHop_evidence <;> decide

/-- Export.Ready requires signatures even for an unrelated target.
This tape only signs the request addressed to the next AS. -/
theorem finite_tape (src extra : Nat) (extended : Bool) :
    let f := oneHop src extra extended
    ¬ Export.Ready f.crypto f.db f.session f.sign .dual .dual f.net f.path := by
  intro f ready
  obtain ⟨_,_,signed,_⟩ :=
    ready.signing .pq rfl {asn := src} List.mem_cons_self src [] [] v4
  simp [f,oneHop,oneSigner,request] at signed

/-- Check both blocks on these exact packets even when the size limit
prevents dual transmission. -/
theorem dual_checked {f : Feed Nat Nat} (member : f ∈ workloads first second) :
    WellFormed f.crypto f.session (f.packet .dual) ∧
      ∀ l, Checked f.crypto f.db f.session (f.packet .dual) l := by
  have all : (workloads first second).all (fun a =>
      layout a.crypto a.session (a.packet .dual) &&
      Phase.dual.passes (evidence a.crypto a.db a.session (a.packet .dual))) = true := by
    cases first <;> cases second <;> decide +kernel
  obtain ⟨shape,both⟩ := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp all f member)
  have wf := layout_iff.mp shape
  exact ⟨wf,fun l => (evidence_iff wf).mp ((Phase.passes_iff _ _).mp both l rfl)⟩

theorem after_safe {f : Feed Nat Nat} {D : Finset ASN} (member : f ∈ workloads first second)
    (moved : f.session.receiver ∈ D) (ok : f.delivered D = true) :
    Safe journal f.session (f.packet (f.send D)) := by
  obtain ⟨trust,record⟩ := workload_evidence first second member
  exact Feed.after_safe moved trust discipline record ok

/-- In this finite example the verifier recognizes only logged inputs.
This is a property of the toy verifier, independent of the sender proof. -/
theorem oneHop_logged {src extra : Nat} {extended : Bool} (speaker : src ∈ origins)
    (u : Update Nat) :
    let f := oneHop src extra extended
    ¬ FreshAt journal f.crypto f.db f.session u .pq := by
  rintro f ⟨j,_,_,pk,_,verified,fresh⟩
  change decide (pk = src ∧ j.msg = request src j.msg.lane ∧
    j.segment.sig = (inner j.msg.lane).sig) = true at verified
  obtain ⟨rfl,msg,_⟩ := of_decide_eq_true verified
  exact fresh ⟨speaker,msg⟩

theorem moved_import {f : Feed Nat Nat} {D : Finset ASN} {u : Update Nat}
    (member : f ∈ workloads first second) (moved : f.session.receiver ∈ D)
    (ok : admit f.crypto (f.receive D) f.db f.session u = true) :
    Safe journal f.session u := by
  apply Feed.moved_import moved (workload_evidence first second member).1 discipline _ ok
  simp [workloads] at member
  rcases member with rfl | rfl | rfl | rfl <;> apply oneHop_logged <;> decide

/-- The last wave still permits dual emission. All four receivers also
accept safe PQ-only packets after the classical block is removed. -/
theorem all_switched :
    ∀ f ∈ workloads first second, f.session.receiver ∈ nodes ∧ f.delivered nodes = true ∧
      Safe journal f.session (f.packet (f.send nodes)) ∧ f.passes .pqOnly = true ∧
      Safe journal f.session (f.packet .pqOnly) := by
  have all : (workloads first second).all (fun f =>
      decide (f.session.receiver ∈ nodes) && f.delivered nodes) = true := by
    cases first <;> cases second <;> decide +kernel
  have final : endpoints ((workloads first second).map Feed.contract) = true := by
    rw [contracts,ends]
  intro f member
  obtain ⟨moved,ok⟩ := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp all f member)
  obtain ⟨trust,record⟩ := workload_evidence first second member
  have pq := (endpoints_feeds.mp final f member).2
  exact ⟨of_decide_eq_true moved,ok,after_safe first second member (of_decide_eq_true moved) ok,
    pq,Feed.generated_safe (f := f) (p := .pqOnly) trust discipline record pq⟩

theorem window_exact :
    (∃ time, Window (workloads first second) nodes time ∧ AtMost nodes time k) ↔
      width first second ≤ k := by
  have h : Scoped ((workloads first second).map Feed.contract) nodes := by
    rw [contracts]
    exact scope first second
  rw [window_minimum h, contracts, and_iff_right (ends first second)]
  rfl

/-- The optimal width still suffices when every switched receiver must
obtain a packet with provenance at every committed prefix. -/
theorem safe_window_exact :
    (∃ time, Window (workloads first second) nodes time ∧ AtMost nodes time k ∧
      ∀ n, ∀ f ∈ workloads first second, f.session.receiver ∈ prior nodes time n →
        Safe journal f.session (f.packet (f.send (prior nodes time n)))) ↔
      width first second ≤ k := by
  rw [← window_exact]
  constructor
  · rintro ⟨time,window,bound,_⟩
    exact ⟨time,window,bound⟩
  · rintro ⟨time,window,bound⟩
    exact ⟨time,window,bound,fun n f member moved =>
      after_safe first second member moved (window.2 n f member)⟩

/-- The distinct two-hop regression hits the extended size ceiling.
It yields the same endpoint table as our second feed on a basic link. -/
def regression : Feed Nat Nat := ⟨edge,Regression.model,db,signer,v4,path,60500,true⟩

theorem regression_contract (p : Phase) :
    regression.packet p = Regression.primary p ∧
    regression.contract = (oneHop 64497 1550 false).contract ∧
    regression.delivered {64497} = false ∧ regression.delivered {64497,64498} = true := by
  exact ⟨rfl, by decide +kernel⟩

end NetworkPQC.Examples.Waves
