import NetworkPQC.BGP.Measurement

/-!
# Correlating reception with exact local signing events

Node counts alone do not bind operations to a particular UPDATE. For a
retrospective check we require a successful PQ import and a local signing
event matching every verification job in its block. These are trusted
experiment logs with a fixed signing tape. A historical observation
does not claim that the route is still current, or that the original
receiver required all the checks used here.
-/

namespace NetworkPQC.BGP.Measurement

open Adoption Export Placement

variable {PK S : Type} [DecidableEq S]

def loggedJob (sign : Signer S) (requests : List (Signing S)) (j : Job S) : Bool :=
  requests.any fun event =>
    decide (event.speaker.asn = j.signer ∧ event.input = j.msg ∧ event.input.lane = .pq ∧
      sign .pq event.speaker event.input = some j.segment)

def matched (c : Crypto PK S) (sign : Signer S) (log : Log PK S) (e : Checking PK S) : Bool :=
  admit c .pqOnly e.db e.session e.update &&
    (e.update.work e.session.receiver .pq).all (loggedJob sign log.signatures)

def witnessed (c : Crypto PK S) (sign : Signer S) (log : Log PK S)
    (dst : ASN) (n : Prefix) : Bool :=
  log.checks.any fun e => decide (e.session.receiver = dst ∧ e.update.nlri = n) &&
    matched c sign log e

variable {c : Crypto PK S} {sign : Signer S} {log : Log PK S}
  {world : World PK S} {e : Checking PK S} {dst : ASN} {n : Prefix}

theorem matched_iff :
    matched c sign log e = true ↔
      admit c .pqOnly e.db e.session e.update = true ∧
      (e.update.work e.session.receiver .pq).all (loggedJob sign log.signatures) = true := by
  simp only [matched, Bool.and_eq_true]

theorem witnessed_iff :
    witnessed c sign log dst n = true ↔
      ∃ e ∈ log.checks, e.session.receiver = dst ∧ e.update.nlri = n ∧
        matched c sign log e = true := by
  simp only [witnessed, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

theorem witnessed_received (h : witnessed c sign log dst n = true) :
    received c log dst n = true := by
  obtain ⟨e,mem,here,net,ok⟩ := witnessed_iff.mp h
  exact received_iff.mpr ⟨e,mem,here,net,(matched_iff.mp ok).1⟩

/-- The previous signature list, the exact suffix, target AS, lane and
prefix are all part of the compared signing input. -/
theorem matched_cut (ok : matched c sign log e = true)
    (newer : Path) (h : Hop) (older : Path) (path : e.update.path = newer ++ h :: older) :
    ∃ event ∈ log.signatures, ∃ prev seg,
      event.speaker.asn = h.asn ∧
      event.input = ⟨target e.session.receiver newer,h :: older,prev,.pq,e.update.nlri⟩ ∧
      sign .pq event.speaker event.input = some seg := by
  obtain ⟨admitted,recorded⟩ := matched_iff.mp ok
  have block := admit_pq (by decide) admitted
  obtain ⟨prev,seg,_,verifiedJob,_,_⟩ := block.at_cut newer h older path
  have found := List.all_eq_true.mp recorded _ verifiedJob
  obtain ⟨event,member,matchOk⟩ := List.any_eq_true.mp found
  obtain ⟨asn,msg,_,done⟩ := of_decide_eq_true matchOk
  exact ⟨event,member,prev,seg,asn,msg,done⟩

theorem matched_signers {U I : Finset ASN} {policies : List (ASN × Phase)}
    (ok : matched c sign log e = true) :
    signers e.update.path ⊆ (observe U I policies sign c log).signers := by
  apply covers_iff.mpr
  intro h mem
  obtain ⟨xs,ys,he⟩ := List.append_of_mem mem
  obtain ⟨event,hmem,_,seg,who,msg,done⟩ := matched_cut ok xs h ys he
  exact signer_iff.mpr ⟨event,hmem,by rw [msg],⟨seg,done⟩,who⟩

/-- An independent retrospective proof. Trust the origin view and the
correlation with actual signing, without a no-forgery premise for unseen
inputs. This cannot protect the receiver before logs are available. -/
theorem matched_safe (ok : matched c sign log e = true)
    (trust : Faithful world .pq (e.db .pq)) (disc : Disciplined world .pq)
    (records : Records world sign) : Safe world e.session e.update := by
  have admitted := (matched_iff.mp ok).1
  have wf := (admit_iff.mp admitted).2.1
  obtain ⟨v,hv,hm⟩ := (admit_pq (by decide) admitted).originValid
  refine ⟨wf.peer,wf.noLoop,trust.resources v hv _ _ hm,?_⟩
  intro newer h older path honest
  obtain ⟨event,_,prev,seg,who,msg,done⟩ := matched_cut ok newer h older path
  obtain ⟨pk,owns,query⟩ := records event.speaker event.input seg (who.symm ▸ honest) done
  rw [who] at owns
  rw [msg] at query
  exact disc h seg.ski pk _ older prev _ honest owns query

/-- The signed AS set and the verifying receiver are disjoint for this
route, by loop rejection. Repeated hops are still charged only once. -/
theorem witnessed_users {U I : Finset ASN} {policies : List (ASN × Phase)}
    (ok : witnessed c sign log dst n = true) :
    ∃ e ∈ log.checks, e.session.receiver = dst ∧ e.update.nlri = n ∧
      matched c sign log e = true ∧
      (signers e.update.path).card + 1 ≤ (observe U I policies sign c log).users.card := by
  obtain ⟨e,mem,here,net,ha⟩ := witnessed_iff.mp ok
  have wf := (admit_iff.mp (matched_iff.mp ha).1).2.1
  have outside : dst ∉ signers e.update.path := by
    intro inside
    obtain ⟨h,hm,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp inside)
    exact wf.noLoop ((mem_expand_iff wf.hops).mpr ⟨h,hm,here.trans eq.symm⟩)
  refine ⟨e,mem,here,net,ha,?_⟩
  rw [← Finset.card_insert_of_notMem outside]
  exact Finset.card_le_card (Finset.insert_subset
    (Finset.mem_union_right _ (received_implies_verification (witnessed_received ok)))
    (Finset.Subset.trans (matched_signers ha) Finset.subset_union_left))

end NetworkPQC.BGP.Measurement
