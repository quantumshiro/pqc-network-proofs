import NetworkPQC.IKEv2.Algorithms.Main
import NetworkPQC.SSH.Algorithms.Main

/-!
# Fragmentation and reserve capacity as binary protocol events

The IKEv2 event asks whether the fixed sequence of messages admits
a datagram layout. The SSH events test initial method selection and
selection after withdrawal of at most one KEM family. They do not
assume the messages actually arrive or authentication succeeds.
-/

namespace Paper.ProtocolEvents

set_option autoImplicit false

section IKEv2

open NetworkPQC.IKEv2.Algorithms
open NetworkPQC.IKEv2.Algorithms.Examples (ipv6 add)

/-- The initiator advertises fragmentation. The responder does so
exactly when x is true. The fixed INIT reservation covers all Notify
payloads and both directions retain the synthetic 256-byte AUTH body. -/
def ikeTransport (x : Bool) : Transport :=
  {ipv6 16 with responderFrag := x}

def ikeKEM (y : Bool) : KEM := if y then .ml512 else .ml768

/-- One ADDKE after Curve25519. A loss-free layout covers both directions
of IKE_SA_INIT, IKE_INTERMEDIATE and IKE_AUTH. -/
def ike (x y : Bool) : Bool :=
  ((ikeTransport x).datagrams (add (ikeKEM y))).isSome

/-- The ML-KEM-768 request exceeds the unfragmented limit by 17 bytes.
The split uses the smaller payload capacity of an SKF datagram. -/
theorem ike_sizes :
    (ikeTransport true).request.path.budget = 1232 ∧ sk = 57 ∧ skf = 61 ∧
    (ikeTransport true).request.path.plain = 1175 ∧
    (ikeKEM true).ke .request = 808 ∧ (ikeKEM true).ke .response = 776 ∧
    (ikeKEM false).ke .request = 1192 ∧ (ikeKEM false).ke .response = 1096 ∧
    (ikeTransport false).thresholds (ikeKEM false) = (1249,1153) ∧
    (ikeTransport true).request.path.partition ((ikeKEM false).ke .request) =
      [1171,21] := by
  decide +kernel

theorem ike_packets (x : Bool) :
    (ikeTransport x).both = x ∧
    (ikeTransport x).packets (ikeKEM true) = (some 1, some 1) ∧
    (ikeTransport x).packets (ikeKEM false) =
      (if x then some 2 else none, some 1) ∧
    (ikeTransport x).request.authBody = 256 ∧
    (ikeTransport x).response.authBody = 256 := by
  cases x <;> decide +kernel

/-- Both INITs and both AUTHs take one datagram each. Only the ADDKE
request can require an extra datagram in these four cases. -/
theorem ike_datagrams (x y : Bool) :
    (ikeTransport x).datagrams (add (ikeKEM y)) =
      (if y then some 6 else if x then some 7 else none) := by
  cases x <;> cases y <;> decide +kernel

theorem ike_eq (x y : Bool) : ike x y = (x || y) := by
  rw [ike, ike_datagrams]
  cases x <;> cases y <;> rfl

end IKEv2

section SSH

open NetworkPQC.SSH.Algorithms (Lengths target)
open NetworkPQC.SSH.Algorithms.Examples (full sn ml choice exact_reserve)

/-- Separate local limits on the uncompressed KEX INIT and REPLY
payloads. Keep both peers' menus and the composite host scheme fixed. -/
def sshBudget (x y : Bool) : Lengths :=
  ⟨if x then 1221 else 1195, if y then 5015 else 4966⟩

def sshAny (x y : Bool) : Bool :=
  (choice (sshBudget x y)).isSome

theorem ssh_sizes :
    sn.payload .mldsa44Ed25519 = ⟨1195,4966⟩ ∧
    ml.payload .mldsa44Ed25519 = ⟨1221,5015⟩ := by
  decide +kernel

/-- The exact sntrup name is common to both menus even at the smaller
budgets. The ML-KEM/X25519 name has higher priority when it also fits. -/
theorem ssh_choice (x y : Bool) :
    choice (sshBudget x y) = some (if x && y then ml.name else sn.name) := by
  cases x <;> cases y <;> decide +kernel

theorem sshAny_eq (x y : Bool) : sshAny x y = true := by
  rw [sshAny, ssh_choice]
  rfl

private def withdrawals : List (Finset NetworkPQC.SSH.Algorithms.Group) :=
  [∅, {.classical}, {.mlkem}, {.sntrup}]

private theorem withdrawals_iff (X : Finset NetworkPQC.SSH.Algorithms.Group) :
    X ∈ withdrawals ↔ X.card ≤ 1 := by
  constructor
  · intro h
    simp [withdrawals] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide
  · intro h
    by_cases zero : X.card = 0
    · rw [Finset.card_eq_zero.mp zero]
      exact List.mem_cons_self
    obtain ⟨g,rfl⟩ := Finset.card_eq_one.mp (show X.card = 1 by omega)
    cases g <;> decide

/-- Re-run the actual filtered negotiation for every permitted
withdrawal. Removing a family removes all aliases and parameter sets. -/
def sshReserveAt (b : Lengths) : Bool :=
  withdrawals.all fun X => ((full.restrict ((target b).remove X)).choose full).isSome

theorem sshReserveAt_iff (b : Lengths) :
    sshReserveAt b = true ↔
      ∀ X : Finset NetworkPQC.SSH.Algorithms.Group, X.card ≤ 1 →
        ((full.restrict ((target b).remove X)).choose full).isSome = true := by
  simp only [sshReserveAt, List.all_eq_true, withdrawals_iff]

/-- Connect the finite procedure to the repository's general reserve
threshold before specializing the two directional budgets. -/
theorem ssh_exact_reserve (b : Lengths) :
    sshReserveAt b = true ↔ 1221 ≤ b.init ∧ 5015 ≤ b.reply :=
  (sshReserveAt_iff b).trans (exact_reserve b)

def sshReserve (x y : Bool) : Bool :=
  sshReserveAt (sshBudget x y)

theorem sshReserve_eq (x y : Bool) : sshReserve x y = (x && y) := by
  rw [Bool.eq_iff_iff, sshReserve, ssh_exact_reserve]
  cases x <;> cases y <;> decide

end SSH

end Paper.ProtocolEvents
