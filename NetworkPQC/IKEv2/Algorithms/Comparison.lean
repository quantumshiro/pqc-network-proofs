module

public import NetworkPQC.IKEv2.Algorithms.Main

@[expose] public section

/-!
# Reusing one IKEv2 datagram table under different fragmentation budgets

Fixed 1232-byte IKE ceiling, Curve25519 first and one KE-only ADDKE.
The compact AUTH fixture is 256 bytes before an optional raw signature.
Only size feasibility is compared. Neither authorization nor the security
assumptions of the protocols or algorithms are extended by this table.
-/

namespace NetworkPQC.IKEv2.Algorithms.Comparison

open NetworkPQC.PQC
open NetworkPQC.IKEv2.Algorithms.Examples

/-- The four rows of the compact AUTH comparison. -/
def auths : List (Option Sig) := [none,some .ml44,some .ml65,some .ml87]

def body (auth : Option Sig) := 256 + (auth.map Sig.bytes).getD 0

/-- Keep all other bytes fixed. Only the joint outcome of the two
fragmentation notifications matters in this size comparison. -/
def transport (auth : Option Sig) (both : Bool) (f : Nat) : Transport :=
  let leg := { (ipv6 f).request with authBody := body auth }
  ⟨leg,leg,true,both⟩

theorem transport_none (both : Bool) (f : Nat) :
    transport none both f = (ipv6 f).withFrag true both := rfl

theorem transport_some (s : Sig) (both : Bool) (f : Nat) :
    transport (some s) both f = (signed s f).withFrag true both := rfl

/-- Size of the optimal partition on the reference path. -/
def pieces (n : Nat) : Nat := (ipv6 16).request.path.count n

/-- The two AUTH messages have equal lengths. Each clear INIT uses one
datagram, so the largest protected message determines the peak. -/
def peak (auth : Option Sig) (k : KEM) : Nat :=
  max (pieces (body auth)) (max (pieces (k.ke .request)) (pieces (k.ke .response)))

/-- Two INIT datagrams, one request/response pair for ADDKE, then AUTH.
`reference` establishes that this is exactly the reference execution's
minimum count for every supported cell. -/
def total (auth : Option Sig) (k : KEM) : Nat :=
  2 + (pieces (k.ke .request) + pieces (body auth)) +
    (pieces (k.ke .response) + pieces (body auth))

variable {auth : Option Sig} {k : KEM} {both : Bool} {f d n : Nat}

private theorem body_bounds (ha : auth ∈ auths) : 0 < body auth ∧ body auth ≤ 16 * 1171 := by
  simp [auths] at ha
  rcases ha with rfl | rfl | rfl | rfl <;> decide

private theorem ke_bounds (k : KEM) (dir : Direction) :
    0 < k.ke dir ∧ k.ke dir ≤ 16 * 1171 := by
  cases k <;> cases dir <;> decide

private theorem pieces_le (h : 0 < n ∧ n ≤ 16 * 1171) : pieces n ≤ 16 := by
  change (if n ≤ 1175 then 1 else (n - 1) / 1171 + 1) ≤ 16
  split <;> omega

theorem peak_le (ha : auth ∈ auths) (k : KEM) : peak auth k ≤ 16 :=
  Nat.max_le.mpr ⟨pieces_le (body_bounds ha), Nat.max_le.mpr
    ⟨pieces_le (ke_bounds k .request), pieces_le (ke_bounds k .response)⟩⟩

/-- For any positive fragment budget, SK still fits exactly the same
bodies. When SK does not fit, SKF needs ceil(n / 1171) fragments. -/
private theorem fits_iff (h : 0 < n ∧ n ≤ 16 * 1171) (hf : 0 < f) :
    (ipv6 f).request.path.Fits both n ↔ pieces n ≤ if both then f else 1 := by
  change (0 < n ∧ n ≤ min 32768
    (max 1175 ((if both then min f 65535 else 0) * 1171))) ↔
      (if n ≤ 1175 then 1 else (n - 1) / 1171 + 1) ≤ if both then f else 1
  cases both <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    <;> split <;> omega

private theorem messages :
    (transport auth both f).admits (add k) = true ↔
      (ipv6 f).request.path.Fits both (body auth) ∧
      (ipv6 f).request.path.Fits both (k.ke .request) ∧
      (ipv6 f).request.path.Fits both (k.ke .response) := by
  have known : KEM.lookup k.method = some k := KEM.lookup_iff.mpr rfl
  simp [Transport.admits, Leg.endpoints, add, Choice.extra, effective, initialKE,
    Transport.Carries, transport, Transport.both, known, ipv6]

/-- Exact peak condition, including one-sided negotiation and the case
where one unfragmented datagram per protected message is sufficient. -/
theorem admits_iff (ha : auth ∈ auths) (hf : 0 < f) :
    (transport auth both f).admits (add k) = true ↔
      peak auth k ≤ if both then f else 1 := by
  rw [messages, fits_iff (body_bounds ha) hf, fits_iff (ke_bounds k .request) hf,
    fits_iff (ke_bounds k .response) hf, peak, Nat.max_le, Nat.max_le]

/-- A feasible cell uses exactly its reference total. -/
theorem datagrams_eq (ha : auth ∈ auths) (hf : 0 < f) :
    (transport auth both f).datagrams (add k) =
      if peak auth k ≤ (if both then f else 1) then some (total auth k) else none := by
  have known : KEM.lookup k.method = some k := KEM.lookup_iff.mpr rfl
  have extra : (add k).extra = [k.method] := rfl
  simp only [Transport.datagrams, admits_iff ha hf, extra, Leg.count, known,
    Option.map_some, Option.getD_some]
  rfl

/-- All 24 supported cells fit with both notifications and 16 fragments.
Outside `auths`, the arithmetic functions are not a feasibility check. -/
theorem reference (ha : auth ∈ auths) (k : KEM) :
    (transport auth true 16).datagrams (add k) = some (total auth k) := by
  rw [datagrams_eq ha (by decide)]
  simp [peak_le ha k]

theorem datagrams_iff (ha : auth ∈ auths) (hf : 0 < f) :
    (transport auth both f).datagrams (add k) = some n ↔
      n = total auth k ∧ peak auth k ≤ (if both then f else 1) := by
  rw [datagrams_eq ha hf]
  by_cases h : peak auth k ≤ (if both then f else 1) <;> simp [h,eq_comm]

/-- Exact budget test for the comparison UI. This covers every total
budget, both negotiation outcomes and all positive local fragment caps
(including 1..65535). The path model already clamps the field to 65535. -/
theorem budgets_iff (ha : auth ∈ auths) (hf : 0 < f) :
    ((transport auth both f).datagrams (add k)).any (fun m => decide (m ≤ d)) = true ↔
      total auth k ≤ d ∧ peak auth k ≤ (if both then f else 1) := by
  rw [datagrams_eq ha hf]
  by_cases h : peak auth k ≤ (if both then f else 1) <;> simp [h]

/-- Equivalently, for a separately authorized trace with this choice,
the test characterizes existence of layouts within the aggregate cap.
It makes no claim that the given choice will be selected or authorized. -/
theorem within_iff {x : Init} {rs : List Round} {a : Auth} {p : Policy} {pq : Method → Bool}
    (ha : auth ∈ auths) (hf : 0 < f) (ok : authorize p pq x rs a = true)
    (chosen : x.choice = add k) :
    (transport auth both f).Within x rs d ↔
      total auth k ≤ d ∧ peak auth k ≤ (if both then f else 1) := by
  rw [← Transport.datagrams_iff ok, chosen]
  exact budgets_iff ha hf

/-- The cells in each row follow `KEM.all`. Each pair is (peak, total). -/
theorem table : (auths.map fun a => KEM.all.map fun method => (peak a method, total a method)) =
    [[(1,6),(2,7),(2,8),(4,10),(8,16),(13,24)],
     [(3,10),(3,11),(3,12),(4,14),(8,20),(13,28)],
     [(4,12),(4,13),(4,14),(4,16),(8,22),(13,30)],
     [(5,14),(5,15),(5,16),(5,18),(8,24),(13,32)]] := by decide

end NetworkPQC.IKEv2.Algorithms.Comparison
