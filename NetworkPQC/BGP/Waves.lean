import NetworkPQC.Migration.Certificate
import NetworkPQC.BGP.Placement
import NetworkPQC.BGP.Transition

/-!
# Staging a list of fixed BGPsec advertisements

Each record is one peer-specific, externally supplied signing workload.
The endpoint changes affect the offered format at the peer and the
receiving policy. They do not turn an upstream signing key on or off.
A dual emission may bridge the window only if enabled and independently
accepted under both requirements. All listed advertisements are required.
-/

namespace NetworkPQC.BGP.Waves

open Export Deployment Placement Migration

def phase (moved : Bool) : Phase := if moved then .pqOnly else .legacy

structure Feed (PK S : Type) where
  session : Session
  crypto : Crypto PK S
  db : Snapshot PK
  sign : Signer S
  net : Prefix
  path : Path
  extra : ℕ
  allowDual : Bool

variable {PK S : Type}

namespace Feed

def packet (f : Feed PK S) (p : Phase) :=
  generate f.sign p f.net f.session.receiver f.path f.extra

def passes (f : Feed PK S) (p : Phase) :=
  admit f.crypto p f.db f.session (f.packet p)

def bridge (f : Feed PK S) := f.allowDual && f.passes .dual

def contract (f : Feed PK S) : Test ASN :=
  ⟨f.session.peer, f.session.receiver, f.passes .legacy, f.bridge, f.bridge, f.passes .pqOnly⟩

def emission (f : Feed PK S) (moved : Bool) :=
  if f.bridge then Phase.dual else phase moved

def reaches (f : Feed PK S) (left right : Bool) :=
  admit f.crypto (phase right) f.db f.session (f.packet (f.emission left))

def send (f : Feed PK S) (D : Finset ASN) :=
  f.emission (decide (f.session.peer ∈ D))

def receive (f : Feed PK S) (D : Finset ASN) :=
  phase (decide (f.session.receiver ∈ D))

def delivered (f : Feed PK S) (D : Finset ASN) :=
  admit f.crypto (f.receive D) f.db f.session (f.packet (f.send D))

variable {f : Feed PK S} {D : Finset ASN}

theorem no_mixed_single {a b : Bool} (mismatch : a ≠ b) :
    admit f.crypto (phase b) f.db f.session (f.packet (phase a)) = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have compat := (Transition.compatible_iff _ _).mp (Transition.must_offer ok)
  cases a <;> cases b <;> simp_all [phase]

theorem reaches_iff (old : f.passes .legacy = true) (new : f.passes .pqOnly = true)
    (x y : Bool) : f.reaches x y = true ↔ f.contract.eval x y = true := by
  cases dual : f.bridge with
  | true =>
    have paired := (Bool.and_eq_true _ _).mp dual
    have ok : f.reaches x y = true := by
      rw [reaches,emission,ite_eq_left dual]
      exact Transition.mixed_phase_overlap paired.2 _
    simp [ok,contract,Test.eval,dual,old,new]
  | false =>
    unfold reaches emission
    rw [ite_eq_right (by simp [dual] : ¬ f.bridge = true)]
    cases x <;> cases y
    · exact Iff.rfl
    · rw [no_mixed_single (by decide : false ≠ true)]
      simp [contract,Test.eval,dual]
    · rw [no_mixed_single (by decide : true ≠ false)]
      simp [contract,Test.eval,dual]
    · exact Iff.rfl

theorem delivered_iff (old : f.passes .legacy = true) (new : f.passes .pqOnly = true) :
    f.delivered D = true ↔ f.contract.check D = true :=
  reaches_iff old new (decide (f.session.peer ∈ D)) (decide (f.session.receiver ∈ D))

/-- A generated advertisement with a successfully checked PQ block
has the recorded provenance required by Safe. -/
theorem generated_safe {w : World PK S} {p : Phase}
    (trust : Faithful w .pq (f.db .pq)) (disc : Disciplined w .pq) (record : Records w f.sign)
    (ok : admit f.crypto .pqOnly f.db f.session (f.packet p) = true) :
    Safe w f.session (f.packet p) := by
  obtain ⟨_,wf,checked⟩ := admit_iff.mp ok
  obtain ⟨v,hv,matchesNet⟩ := (checked .pq rfl).originValid
  refine ⟨wf.peer,wf.noLoop,trust.resources v hv _ _ matchesNet,?_⟩
  obtain ⟨ss,hb,_⟩ := (checked .pq rfl).block
  rw [packet,generate_block] at hb
  split at hb
  · exact build_provenance disc record hb
  · contradiction

/-- Under a fixed signing tape the generated advertisement has recorded
provenance whenever its recipient has switched. -/
theorem after_safe {w : World PK S} (moved : f.session.receiver ∈ D)
    (trust : Faithful w .pq (f.db .pq)) (disc : Disciplined w .pq) (record : Records w f.sign)
    (ok : f.delivered D = true) : Safe w f.session (f.packet (f.send D)) := by
  apply generated_safe trust disc record
  simpa [delivered,receive,phase,moved] using ok

/-- Arbitrary inputs at moved receivers still have to pass the PQ
requirement even while dual advertisements are allowed. -/
theorem moved_import {w : World PK S} {u : Update S} (moved : f.session.receiver ∈ D)
    (trust : Faithful w .pq (f.db .pq)) (disc : Disciplined w .pq)
    (auth : ¬ FreshAt w f.crypto f.db f.session u .pq)
    (ok : admit f.crypto (f.receive D) f.db f.session u = true) : Safe w f.session u :=
  protected_safe ok (by simp [receive,phase,moved,Phase.requires]) trust disc auth

end Feed

/-- A compact, executable table for constant-width, otherwise ready
workloads. 'other' includes the header and all non-path attributes. -/
def sized (src dst other hops old pq : ℕ) (extended dual : Bool) : Test ASN :=
  let fits := fun widths => decide (forecast other widths hops ≤ limit extended)
  let both := dual && fits [old,pq]
  ⟨src,dst,fits [old],both,both,fits [pq]⟩

variable {f : Feed PK S}

theorem contract_sized_verified (ready : Ready f.crypto f.db f.session f.sign .dual .dual f.net f.path)
    (width : Lane → ℕ) (fixed : ∀ l pk m σ, m.lane = l →
      f.crypto.verify pk m σ = true → f.crypto.size l σ = width l) :
    f.contract = sized f.session.peer f.session.receiver (overhead f.net f.extra)
      f.path.length (width .classical) (width .pq) f.session.extended f.allowDual := by
  have cost (p : Phase) : f.passes p =
      decide (forecast (overhead f.net f.extra) (profile p width) f.path.length ≤
        limit f.session.extended) := by
    have hp : Ready f.crypto f.db f.session f.sign p p f.net f.path :=
      ⟨ready.secure,ready.localAS,ready.prefixOk,ready.ingress,ready.hops,ready.noLoop,
        fun _ h => h,fun l _ => ready.signing l rfl,fun l _ => ready.trust l rfl⟩
    apply Bool.eq_iff_iff.mpr
    rw [Feed.passes,Feed.packet,decide_eq_true_eq,← exact_cost_of_verified hp f.extra width fixed]
    exact round_trip_iff hp f.extra
  simp only [Feed.contract,Feed.bridge,cost,sized,profile]
  rfl

theorem contract_sized (ready : Ready f.crypto f.db f.session f.sign .dual .dual f.net f.path)
    (width : Lane → ℕ) (uniform : ∀ l σ, f.crypto.size l σ = width l) :
    f.contract = sized f.session.peer f.session.receiver (overhead f.net f.extra)
      f.path.length (width .classical) (width .pq) f.session.extended f.allowDual :=
  contract_sized_verified ready width (fun l _ _ σ _ _ => uniform l σ)

variable {fs : List (Feed PK S)} {U D : Finset ASN} {k : ℕ}

/-- Both the old and final single-block regimes must work. During
the window, a pre-validated dual feed stays dual across all waves. -/
def Window (fs : List (Feed PK S)) (U : Finset ASN) (time : ASN → ℕ) : Prop :=
  (∀ f ∈ fs, f.passes .legacy = true ∧ f.passes .pqOnly = true) ∧
    ∀ n, ∀ f ∈ fs, f.delivered (prior U time n) = true

theorem endpoints_feeds : endpoints (fs.map Feed.contract) = true ↔
    ∀ f ∈ fs, f.passes .legacy = true ∧ f.passes .pqOnly = true := by
  simp only [endpoints_iff,List.forall_mem_map,Feed.contract]

theorem delivered_feeds (ends : endpoints (fs.map Feed.contract) = true) :
    accepts (fs.map Feed.contract) D = true ↔ ∀ f ∈ fs, f.delivered D = true := by
  simp only [accepts,List.all_eq_true,List.forall_mem_map]
  exact forall_congr' fun f => forall_congr' fun mem =>
    (Feed.delivered_iff (endpoints_feeds.mp ends f mem).1
      (endpoints_feeds.mp ends f mem).2).symm

theorem window_iff {time : ASN → ℕ} (scope : Scoped (fs.map Feed.contract) U) :
    Window fs U time ↔ Atomic (fs.map Feed.contract) U time := by
  constructor
  · exact fun h n => (delivered_feeds (endpoints_feeds.mpr h.1)).mpr (h.2 n)
  · intro h
    have ok := h.endpoints_ok scope
    exact ⟨endpoints_feeds.mp ok,fun n => (delivered_feeds ok).mp (h n)⟩

theorem window_minimum (scope : Scoped (fs.map Feed.contract) U) :
    (∃ time, Window fs U time ∧ AtMost U time k) ↔
      endpoints (fs.map Feed.contract) = true ∧ minimum U (needs (fs.map Feed.contract)) ≤ k := by
  simp only [window_iff scope]
  exact atomic_minimum scope

end NetworkPQC.BGP.Waves
