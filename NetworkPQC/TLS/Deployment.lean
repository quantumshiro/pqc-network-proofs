module

public import NetworkPQC.TLS.Handshake
public import NetworkPQC.Threshold.Handover
public import NetworkPQC.Threshold.Coverage

@[expose] public section

/-!
# TLS deployment with a fixed workload

One planned attempt per client ID, including failures, or one ID per
attempt. Joint protection always refers to the same completed handshake.
-/

namespace NetworkPQC.TLS

open Finset

inductive Axis where
  | key
  | auth
  deriving DecidableEq

def Axis.test : Axis → Profile → Bool
  | .key => Profile.hybrid
  | .auth => Profile.pqAuth

structure Attempt where
  installed : Axis → Bool
  client : Client
  policy : Policy
  server : List Profile

namespace Attempt

def required (a : Attempt) : Axis → Bool
  | .key => a.policy.requireHybrid
  | .auth => a.policy.requireAuth

def result (a : Attempt) := a.client.run a.policy a.server

def used (a : Attempt) (d : Axis) := a.result.any d.test

/-- At least one actual PQ signature check on a completed connection,
including a PQ issuer in an otherwise classical authentication path. -/
def checkedPQ (a : Attempt) : Bool :=
  a.result.any fun x => decide (x.proof = .pq ∨ Lane.pq ∈ x.path)

/-- Inventory compatibility. Advertising a PQ signature for either
CertificateVerify or the path requires a PQ verification implementation. -/
def Valid (a : Attempt) : Prop :=
  ((Group.hybrid ∈ a.client.groups ∨ a.required .key = true) →
    a.installed .key = true) ∧
  ((Lane.pq ∈ a.client.signatures ∨
    Lane.pq ∈ a.client.certSignatures.getD a.client.signatures ∨ a.required .auth = true) →
    a.installed .auth = true)

instance (a : Attempt) : Decidable a.Valid := by unfold Valid; infer_instance

theorem used_iff (a : Attempt) (d : Axis) :
    a.used d = true ↔ ∃ x, a.result = some x ∧ d.test x = true := by
  cases h : a.result <;> simp [used, h]

theorem used_checked {a : Attempt} (h : a.used .auth = true) : a.checkedPQ = true := by
  obtain ⟨x, done, chosen⟩ := (a.used_iff .auth).mp h
  have cv := (x.authenticated_path_iff.mp (x.authenticated_iff.mpr chosen)).2
  simp [checkedPQ, done, cv]

theorem checked_installed {a : Attempt} (ok : a.Valid) (h : a.checkedPQ = true) :
    a.installed .auth = true := by
  cases done : a.result with
  | none => simp [checkedPQ, done] at h
  | some x =>
    have compat := ((a.client.run_iff _ _ x).mp done).1.1
    simp only [Client.compatible, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true] at compat
    simp [checkedPQ, done] at h
    rcases h with cv | issuer
    · exact ok.2 (.inl (cv ▸ compat.1.2))
    · exact ok.2 (.inr (.inl (compat.2 .pq issuer)))

theorem used_installed {a : Attempt} (ok : a.Valid) (d : Axis)
    (h : a.used d = true) : a.installed d = true := by
  obtain ⟨x, done, chosen⟩ := (a.used_iff d).mp h
  have compat := ((a.client.run_iff _ _ x).mp done).1.1
  simp only [Client.compatible, Bool.and_eq_true, decide_eq_true_eq] at compat
  cases d with
  | key =>
    have same : x.group = .hybrid := of_decide_eq_true chosen
    exact ok.1 (.inl (same ▸ compat.1.1))
  | auth => exact checked_installed ok (used_checked ((a.used_iff .auth).mpr ⟨x, done, chosen⟩))

theorem required_installed {a : Attempt} (ok : a.Valid) (d : Axis)
    (h : a.required d = true) : a.installed d = true := by
  cases d
  · exact ok.1 (.inr h)
  · exact ok.2 (.inr (.inr h))

/-- Enforcement entails a protected operation only conditional on success. -/
theorem required_used {a : Attempt} (d : Axis) (h : a.required d = true)
    (done : a.result.isSome = true) : a.used d = true := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp done
  refine (a.used_iff d).mpr ⟨x, hx, ?_⟩
  have accepts := ((a.client.run_iff _ _ x).mp hx).2.2
  cases d <;> simp only [required] at h <;> simp [Axis.test, Policy.accepts, h] at accepts ⊢
  · exact accepts.1
  · exact accepts.2

theorem joint_iff (a : Attempt) :
    (∃ x, a.result = some x ∧ x.Protected) ↔
      a.used .key = true ∧ a.used .auth = true := by
  cases h : a.result <;> simp [h, used, Axis.test, Profile.protected_iff]

end Attempt

namespace Deployment

variable {V : Type} [DecidableEq V] {U A B : Finset V} {m n k : ℕ}

def installed (U : Finset V) (w : V → Attempt) (d : Axis) :=
  U.filter fun v => (w v).installed d = true

def required (U : Finset V) (w : V → Attempt) (d : Axis) :=
  U.filter fun v => (w v).required d = true

def users (U : Finset V) (w : V → Attempt) (d : Axis) :=
  U.filter fun v => (w v).used d = true

def authActivity (U : Finset V) (w : V → Attempt) :=
  U.filter fun v => (w v).checkedPQ = true

omit [DecidableEq V] in
theorem auth_activity_bounds {w : V → Attempt} (valid : ∀ v ∈ U, (w v).Valid) :
    users U w .auth ⊆ authActivity U w ∧ authActivity U w ⊆ installed U w .auth := by
  constructor
  · intro v hv
    obtain ⟨inU, used⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨inU, Attempt.used_checked used⟩
  · intro v hv
    obtain ⟨inU, checked⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨inU, Attempt.checked_installed (valid v inU) checked⟩

def available (U : Finset V) (w : V → Attempt) :=
  U.filter fun v => (w v).result.isSome = true

def covered (U : Finset V) (w : V → Attempt) :=
  users U w .key ∩ users U w .auth

theorem mem_covered {w : V → Attempt} {v : V} :
    v ∈ covered U w ↔ v ∈ U ∧ ∃ x, (w v).result = some x ∧ x.Protected := by
  simp [covered, users, Attempt.joint_iff, and_assoc, and_left_comm, and_comm]

theorem inclusion {w : V → Attempt} (valid : ∀ v ∈ U, (w v).Valid) (d : Axis) :
    users U w d ⊆ installed U w d ∧ required U w d ⊆ installed U w d ∧
    required U w d ∩ available U w ⊆ users U w d := by
  refine ⟨?_, ?_, ?_⟩
  · intro v h
    obtain ⟨hv, taken⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hv, Attempt.used_installed (valid v hv) d taken⟩
  · intro v h
    obtain ⟨hv, mandatory⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hv, Attempt.required_installed (valid v hv) d mandatory⟩
  · intro v h
    obtain ⟨req, done⟩ := mem_inter.mp h
    obtain ⟨hv, mandatory⟩ := mem_filter.mp req
    exact mem_filter.mpr ⟨hv, Attempt.required_used d mandatory (mem_filter.mp done).2⟩

/-- Inventory, successful use and policy share a fixed denominator.
An empty or inconsistent cohort has no rate. -/
def rates (U : Finset V) (w : V → Attempt) (d : Axis) :
    Option (ℚ × ℚ × ℚ) :=
  if U.Nonempty ∧ ∀ v ∈ U, (w v).Valid then
    some ((installed U w d).card / (U.card : ℚ), (users U w d).card / (U.card : ℚ),
      (required U w d).card / (U.card : ℚ))
  else none

omit [DecidableEq V] in
theorem has_rates (U : Finset V) (w : V → Attempt) (d : Axis) :
    (rates U w d).isSome = true ↔ U.Nonempty ∧ ∀ v ∈ U, (w v).Valid := by
  by_cases ok : U.Nonempty ∧ ∀ v ∈ U, (w v).Valid <;> simp [rates, ok]

/-- A uniform fully equipped client can realize arbitrary use sets by
connecting to services with different single profiles. -/
def witness (A B : Finset V) (v : V) : Attempt :=
  let lane : Lane := if v ∈ B then .pq else .classical
  let group : Group := if v ∈ A then .hybrid else .classical
  ⟨fun _ => true,
    ⟨[.hybrid, .classical], [.hybrid, .classical], [.pq, .classical], none, false⟩,
    optional, [⟨group, [lane], lane⟩]⟩

theorem witness_valid (A B : Finset V) (v : V) : (witness A B v).Valid := by
  simp [Attempt.Valid, witness]

theorem witness_users (ha : A ⊆ U) (hb : B ⊆ U) :
    users U (witness A B) .key = A ∧ users U (witness A B) .auth = B := by
  constructor <;> ext v <;>
    by_cases a : v ∈ A <;> by_cases b : v ∈ B <;>
    simp [users, Attempt.used, Attempt.result, witness, a, b, Client.run,
      Client.compatible, Client.timely, Policy.accepts, optional, Axis.test,
      Profile.hybrid, Profile.pqAuth] <;> first | exact ha a | exact hb b

/-- Sharp range for exact marginal counts. Each integer in the interval
is realizable by actual runs of the selection model. -/
theorem attainable_iff {V : Type} [LinearOrder V] {U : Finset V} (hm : m ≤ U.card) :
    (∃ w : V → Attempt, (∀ v ∈ U, (w v).Valid) ∧
      (users U w .key).card = m ∧ (users U w .auth).card = n ∧
      (covered U w).card = k) ↔
      n + m - U.card ≤ k ∧ k ≤ min n m := by
  constructor
  · rintro ⟨w, _, h, rfl, rfl⟩
    rw [← h]
    exact (Adoption.Coverage.attainable_iff
      (show users U w .key ⊆ U from filter_subset _ _)).mp
      ⟨users U w .auth, filter_subset _ _, rfl, rfl⟩
  · intro interval
    obtain ⟨A, ha, size⟩ := exists_subset_card_eq hm
    rw [← size] at interval
    obtain ⟨B, hb, count, both⟩ := (Adoption.Coverage.attainable_iff ha).mpr interval
    obtain ⟨key, auth⟩ := witness_users ha hb
    exact ⟨witness A B, fun v _ => witness_valid A B v, by rw [key, size],
      by rw [auth, count], by rw [covered, key, auth, both]⟩

/-- Sharp guarantee from two lower bounds, without any coincidence or
independence assumption on the observed sets. -/
theorem guaranteed_iff (hm : m ≤ U.card) (hn : n ≤ U.card) (pos : 0 < k) :
    (∀ w : V → Attempt, (∀ v ∈ U, (w v).Valid) →
      m ≤ (users U w .key).card → n ≤ (users U w .auth).card →
      k ≤ (covered U w).card) ↔ U.card + k ≤ m + n := by
  rw [← Threshold.common_iff hm hn pos]
  constructor
  · intro all A ha ma B hb nb
    obtain ⟨key, auth⟩ := witness_users ha hb
    have h := all (witness A B) (fun v _ => witness_valid A B v)
      (by rw [key]; exact ma) (by rw [auth]; exact nb)
    rwa [covered, key, auth] at h
  · intro all w _ ma nb
    exact all _ (filter_subset _ _) ma _ (filter_subset _ _) nb

end Deployment

end NetworkPQC.TLS
