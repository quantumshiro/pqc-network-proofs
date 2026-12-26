import NetworkPQC.BGP.Ingress

/-!
# Synthetic canonical-frame regressions

One-byte and two-byte tokens isolate the reader. Actual ML-DSA messages
are checked independently in Tests/Interop.lean.
-/

namespace NetworkPQC.Examples.Frames

open BGP BGP.Packet Octets

def net : Prefix := ⟨.ipv6, List.replicate 64 false ++ [true]⟩
def nh : Bytes := List.replicate 15 0 ++ [1]
def session : Session := ⟨64498, 64497, true, false⟩
def db : Snapshot Nat := fun _ =>
  ⟨true, [⟨net, 65, 64497⟩], [⟨64497, 5, 100⟩]⟩

def token : Lane → Bytes
  | .classical => [4,5]
  | .pq => [7]

def check : Crypto Nat Bytes where
  size _ := List.length
  verify pk m bs := decide (pk = 100 ∧ m.target = 64498 ∧ m.nlri = net ∧
    m.previous = [] ∧ m.path = [{asn := 64497}] ∧ bs = token m.lane)

def frame (mode : Phase) : Frame :=
  let blockFor (l : Lane) := if mode.requires l then some [⟨5, token l⟩] else none
  ⟨⟨net, [{asn := 64497}], blockFor .classical, blockFor .pq, false, 0⟩, nh⟩

theorem round_trip (p : Phase) :
    receive check p db session (frame p).bytes = some (frame p) := by
  apply (receive_iff (c := check) (fun _ => rfl)).mpr
  cases p <;> decide

/-- A /65 has seven unused low bits. Changing one of these bits would
decode to the same significant prefix. The canonical byte check rejects it. -/
def altered := (frame .dual).bytes.set 60 129

set_option maxRecDepth 4096 in
theorem padding :
    (frame .dual).bytes[60]? = some 128 ∧
    candidate altered = frame .dual ∧
    receive check .dual db session altered = none ∧
    receive check .dual db session (frame .pqOnly).bytes = none ∧
    receive check .pqOnly db session (frame .dual).bytes = some (frame .dual) := by decide

theorem empty_rejected (p : Phase) : receive check p db session [] = none := by cases p <;> decide

namespace Trace

open Routing Ingress Control

def cfg : Config Nat := ⟨db, fun _ _ => ⟨true, false⟩⟩
def start : Network Nat Bytes := boot (fun _ => .legacy) (fun _ => cfg)
def label : Slot := (net, 64497)
def winner : Route Bytes := ⟨64497, (frame .dual).update⟩

def accepted : Inputs Nat :=
  [(64498, .announce (label, (frame .dual).bytes)),
   (64498, .advance .dual), (64499, .withdraw label), (64498, .advance .pqOnly)]

def selected (events : Inputs Nat) :=
  select (replay check start events 64498) net [64497] (fun _ => 0)

set_option maxRecDepth 4096 in
theorem retained : selected accepted = some winner := by decide

theorem actual_bytes :
    Witness check start accepted 64498 winner :=
  selected_bytes (phases := fun _ => .legacy) (cfg := fun _ => cfg)
    (es := accepted) (node := 64498) (net := net) (peers := [64497])
    (score := fun _ => 0) (fun _ => rfl) retained

set_option maxRecDepth 4096 in
theorem replacement :
    selected (accepted ++ [(64498, .announce (label, altered))]) = none ∧
    selected (accepted ++ [(64498, .announce (label, (frame .legacy).bytes))]) = none ∧
    selected (accepted ++ [(64498, .refresh 1 { cfg with db := fun _ => ⟨false, [], []⟩ }),
      (64498, .refresh 2 cfg)]) = none := by decide

end Trace

end NetworkPQC.Examples.Frames
