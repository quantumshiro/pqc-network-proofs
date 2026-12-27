module

public import NetworkPQC.SSH.Service
public import NetworkPQC.SSH.Links

@[expose] public section

/-!
# Executable examples and witnesses for SSH migration

The fixture is an abstract test relation. It authenticates a class
of transcripts, uses small category labels in place of exchange hashes
and has no cryptographic meaning. No network traffic or keys are used.
-/

namespace NetworkPQC.SSH.Examples

open Fleet

def mlOffer : Offer := ⟨[.mlkem768x25519,.curve25519],[.mldsa44Ed25519,.ed25519]⟩
def snOffer : Offer := ⟨[.sntrup761x25519,.curve25519],[.mldsa44Ed25519,.ed25519]⟩
def both : Offer := extend mlOffer
def classicFirst : Offer := ⟨[.curve25519,.mlkem768x25519],[.ed25519,.mldsa44Ed25519]⟩
def oldHostFirst : Offer := ⟨mlOffer.exchanges,classicFirst.hosts⟩

def classic : Suite := ⟨.curve25519,.ed25519⟩
def secureML : Suite := ⟨.mlkem768x25519,.mldsa44Ed25519⟩
def keyOnly : Suite := ⟨.mlkem768x25519,.ed25519⟩

/-- The same common names lead to different results depending on the
client order. The host choice does not follow from the KEX choice. -/
theorem priority :
    classicFirst.choose mlOffer = some classic ∧
    mlOffer.choose classicFirst = some secureML ∧
    oldHostFirst.choose mlOffer = some keyOnly ∧
    (classicFirst.restricted hardened).choose mlOffer = some secureML ∧
    mlOffer.choose snOffer = some ⟨.curve25519,.mldsa44Ed25519⟩ ∧
    (mlOffer.restricted hardened).choose snOffer = none := by decide

def registered (t : Transcript) : Prop :=
  t.context = 7 ∧ t.client.choose t.server = some t.suite

instance (t : Transcript) : Decidable (registered t) := by unfold registered; infer_instance

def tag (t : Transcript) :=
  if registered t then (if t.suite.kex.hybrid then 22 else 11) else 0

def verifier : Verifier where
  completed := fun t => decide (t.context = 7)
  trusted := fun peer _ key => decide (peer = key)
  digest := tag
  verify := fun _ k d signature => decide (d ≠ 0 ∧ signature = k + d)

def world : World where
  owns := fun peer _ key => peer = key
  endorsed := fun peer t => peer = t.hostKey ∧ registered t
  secret := fun peer t => peer = t.hostKey ∧ t.context = 7 ∧ t.suite.kex.hybrid = true

theorem sound : Sound verifier world where
  pin := fun i _ k h => of_decide_eq_true (p := i = k) h
  auth := by
    intro i t signature owned _ yes
    have h : tag t ≠ 0 :=
      (of_decide_eq_true (show decide (tag t ≠ 0 ∧ signature = t.hostKey + tag t) = true
        from yes)).1
    refine ⟨owned,?_⟩
    by_contra bad
    simp [tag,bad] at h
  key := fun _ _ accepted hybrid _ => ⟨accepted.1,accepted.2.1,hybrid⟩

def receipt (i : Peer) (a b : Offer) (x : Suite) : Receipt :=
  let t := Transcript.mk a b x i 7
  ⟨t,i + tag t⟩

theorem provisioned (i : Peer) (a b : Offer) : Provisioned verifier i a b := by
  intro x ok
  refine ⟨receipt i (a.restricted hardened) b x,⟨rfl,rfl⟩,rfl,by rfl,?_,?_⟩
  · simp [verifier,receipt]
  · simp [verifier,receipt,tag,registered,ok]
    split <;> decide

def old := receipt 9 classicFirst mlOffer classic
def new := receipt 9 mlOffer mlOffer secureML
def keyOnlyReceipt := receipt 9 oldHostFirst mlOffer keyOnly

theorem accepted :
    accept verifier 9 permissive old = true ∧ accept verifier 9 hardened old = false ∧
    accept verifier 9 permissive keyOnlyReceipt = true ∧ accept verifier 9 ⟨true,false⟩ keyOnlyReceipt = true ∧
    accept verifier 9 hardened keyOnlyReceipt = false ∧ accept verifier 9 hardened new = true ∧
    accept verifier 10 hardened new = false ∧
    accept verifier 9 hardened {new with signature := 0} = false := by decide

/-- A permissive policy and a strict one both allow actual hybrid use.
An idle strict policy is compatible with zero observed use. -/
theorem use_vs_requirement :
    Used verifier 9 permissive [new] secureML ∧
    Used verifier 9 hardened [new] secureML ∧
    ¬ Used verifier 9 hardened [] secureML ∧
    mlOffer.advertises secureML ∧ ¬ Used verifier 9 permissive [old] secureML := by
  simp [Used,Offer.advertises]
  decide

def during : State := ⟨11,new,old,.sent new⟩
def recovered : State := ⟨11,new,new,.idle⟩

theorem cutover :
    run verifier 9 hardened (initial verifier old) [.negotiate new,.sendNew] = some during ∧
    run verifier 9 hardened during [.receiveNew] = some recovered ∧
    run verifier 9 hardened (initial verifier old) [.negotiate new,.receiveNew,.sendNew] =
      some recovered ∧
    recovered.sessionId ≠ verifier.digest new.exchange ∧
    run verifier 9 hardened during [.sendNew] = none ∧
    run verifier 9 hardened during [.negotiate new] = none := by decide

/-- Hardening only after a weak exchange was accepted leaves it pending. -/
theorem already_pending :
    let pending : State := ⟨22,new,new,.ready old⟩
    run verifier 9 permissive (initial verifier new) [.negotiate old] = some pending ∧
    run verifier 9 hardened pending [.sendNew,.receiveNew] = some ⟨22,old,old,.idle⟩ ∧
    run verifier 9 hardened (initial verifier new) [.negotiate old] = none ∧
    hardened.allows old.exchange.suite = false := by decide

theorem no_retroactive_assurance :
    Both (Safe world 9) recovered ∧
    ¬ Throughout (Meets hardened) verifier 9 hardened (initial verifier old)
      [.negotiate new,.sendNew,.receiveNew] := by
  have good : Safe world 9 new := safe_of_hardened sound (by decide)
  refine ⟨⟨good,good⟩,?_⟩
  intro past
  have prior := past [] _ rfl _ rfl
  exact Bool.false_ne_true prior.1

def clients : Finset Nat := {0,1,2,3}
def servers : Finset Nat := {4,5,6,7}

def clientOffer : Nat → Offer
  | 0 | 1 => mlOffer
  | 2 => snOffer
  | _ => both

def serverOffer : Nat → Offer
  | 4 => mlOffer
  | 5 | 6 => snOffer
  | _ => both

theorem client_ready (i : Nat) (_ : i ∈ clients) : kind (clientOffer i) ≠ .unavailable := by
  unfold clientOffer
  split <;> decide

theorem server_ready (i : Nat) (_ : i ∈ servers) : kind (serverOffer i) ≠ .unavailable := by
  unfold serverOffer
  split <;> decide

theorem prepared : Prepared clients servers clientOffer serverOffer (fun _ => verifier) id world :=
  fun _ _ => ⟨sound,fun i _ a _ b _ => provisioned i a b⟩

/-- Six roles need a second KEX for universal compatibility with either
method. Five of sixteen initial role pairs cannot match. -/
theorem mesh_numbers :
    (pairs clients servers clientOffer serverOffer).card = 11 ∧
    cost clients servers clientOffer serverOffer = 3 ∧
    plan clients servers clientOffer serverOffer = ({0,1,2},∅) ∧
    Mesh clients servers clientOffer serverOffer {0,1,2} ∅ ∧
    ¬Mesh clients servers clientOffer serverOffer {1,2} {4,6} := by decide +kernel

theorem target_three (k : Nat) :
    (∃ X ⊆ singles clients clientOffer, ∃ Y ⊆ singles servers serverOffer,
      X.card + Y.card ≤ k ∧
      Covered clients servers clientOffer serverOffer (fun _ => verifier) id world X Y) ↔
    3 ≤ k := by
  rw [minimum_service_iff client_ready server_ready prepared,mesh_numbers.2.1]

theorem any_five (k : Nat) (size : k ≤ 6) :
    (∀ X ⊆ singles clients clientOffer, ∀ Y ⊆ singles servers serverOffer,
      k ≤ X.card + Y.card →
      Covered clients servers clientOffer serverOffer (fun _ => verifier) id world X Y) ↔
    5 ≤ k := by
  have n : (singles clients clientOffer).card + (singles servers serverOffer).card = 6 := by
    decide
  have incompatible : ¬(∀ i ∈ clients, ∀ j ∈ servers,
      canMatch (clientOffer i) (serverOffer j) = true) := by
    intro all
    exact Bool.false_ne_true (all 0 (by decide) 5 (by decide))
  rw [arbitrary_service_iff client_ready server_ready prepared (size.trans n.ge),n,
    or_iff_right incompatible]
  omega

/-- Only three required connections. Node 0 is shared by the two
incompatible pairs. One simultaneous rollback requires both ends. -/
def requests : List (Nat × Nat) := [(0,5),(0,6),(3,7)]

theorem sparse_eligible : Links.Eligible clientOffer serverOffer requests := by
  unfold Links.Eligible
  decide

theorem sparse_plans :
    Links.reserve clientOffer serverOffer requests 0 = some {0} ∧
    Links.reserve clientOffer serverOffer requests 1 = some {0,5,6} ∧
    Links.reserve clientOffer serverOffer requests 2 = none := by
  have sub : ∀ G ∈ requests.map (Links.alternatives clientOffer serverOffer),
      ∀ a ∈ G, a ⊆ ({0,5,6} : Finset Nat) := by decide
  refine ⟨Links.unique_reserve sparse_eligible sub ?_ ?_,
    Links.unique_reserve sparse_eligible sub ?_ ?_,?_⟩
  · rw [Links.zero_iff,Links.serve_iff sparse_eligible]
    decide
  · simp only [Links.zero_iff,Links.serve_iff sparse_eligible]
    decide +kernel
  · rw [Links.one_rollback_iff sparse_eligible]
    decide
  · simp only [Links.one_rollback_iff sparse_eligible]
    decide +kernel
  · rw [Links.impossible_iff sparse_eligible]
    rintro ⟨D,h⟩
    have blocked := (Links.two_rollbacks_iff sparse_eligible (by decide)).mp h
    exact Bool.false_ne_true (blocked (0,5) (by decide))

theorem sparse_correct :
    Threshold.Robust {0,5,6} 1 (Links.Serve clientOffer serverOffer requests) ∧
      ∀ D, Threshold.Robust D 1 (Links.Serve clientOffer serverOffer requests) → 3 ≤ D.card := by
  have sub : ∀ e ∈ requests, e.1 ∈ clients ∪ servers ∧ e.2 ∈ clients ∪ servers := by decide
  obtain ⟨_,robust,cheapest⟩ := Links.reserve_spec sparse_eligible sub sparse_plans.2.1
  exact ⟨robust,fun D h => (show 3 ≤ ({0,5,6} : Finset Nat).card by decide).trans (cheapest D h)⟩

theorem checked_sparse_plans :
    Links.checkedReserve clientOffer serverOffer requests 0 = .selected {0} ∧
    Links.checkedReserve clientOffer serverOffer requests 1 = .selected {0,5,6} ∧
    Links.checkedReserve clientOffer serverOffer requests 2 = .impossible := by
  simp [Links.checkedReserve,sparse_eligible,sparse_plans.1,sparse_plans.2.1,sparse_plans.2.2]

/-- The client offers ML-KEM and only a traditional host signature.
Filtering for mandatory composite authentication empties the host-key list. -/
def noComposite : Offer := ⟨[.mlkem768x25519],[.ed25519]⟩

theorem missing_composite (t : Nat) :
    (noComposite.restricted hardened).hosts = [] ∧
    Links.checkedReserve (fun _ => noComposite) serverOffer [(0,4)] t = .ineligible ∧
    ¬∃ D, Links.Serve (fun _ => noComposite) serverOffer [(0,4)] D := by
  refine ⟨rfl,Links.checked_ineligible_iff.mpr ?_,?_⟩
  · unfold Links.Eligible
    decide
  · rintro ⟨D,ok⟩
    have h := ok (0,4) (by decide)
    simp only [Fleet.update] at h
    split at h <;> split at h <;> exact Bool.false_ne_true h

/-- A client with no hybrid offer also falls outside the model. Adding
both exchanges could make this link work, outside the one-method budget. -/
def noHybrid : Offer := ⟨[.curve25519],[.mldsa44Ed25519]⟩

theorem missing_hybrid :
    (noHybrid.restricted hardened).exchanges = [] ∧
    Links.checkedReserve (fun _ => noHybrid) serverOffer [(0,4)] 0 = .ineligible ∧
    Links.Serve (fun _ => noHybrid) serverOffer [(0,4)] {0} := by
  refine ⟨rfl,Links.checked_ineligible_iff.mpr ?_,?_⟩
  · unfold Links.Eligible
    decide
  · unfold Links.Serve
    decide

end NetworkPQC.SSH.Examples
