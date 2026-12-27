module

public import NetworkPQC.IKEv2.Algorithms.Migration
public import NetworkPQC.PQC.Signature

@[expose] public section

/-!
# Synthetic initial IKE SA comparisons

1280-byte IPv6 datagrams, no extension headers, UDP and no non-ESP
marker. Both directions leave 1232 bytes for IKE. The compact 256-byte
AUTH body and its independent trust label are test inputs, not a claim
that a PQ signature or a certificate chain fits in 256 bytes.
-/

namespace NetworkPQC.IKEv2.Algorithms.Examples

open NetworkPQC.PQC

def ipv6 (fragments : Nat) : Transport :=
  let leg : Leg := ⟨1232,172,⟨1232,fragments,32768⟩,256⟩
  ⟨leg,leg,true,true⟩

def oneSided : Transport := { ipv6 16 with responderFrag := false }

def add (k : KEM) : Choice := ⟨31,[some k.method]⟩

def compare : List (Option Nat × Option Nat) := KEM.all.map (ipv6 16).packets
def totals : List (Option Nat) := KEM.all.map (fun k => (ipv6 16).datagrams (add k))

theorem directional :
    compare = [(some 1,some 1),(some 2,some 1),(some 2,some 2),
      (some 2,some 4),(some 4,some 8),(some 7,some 13)] ∧
    totals = [some 6,some 7,some 8,some 10,some 16,some 24] := by decide

theorem tight :
    oneSided.thresholds .ml768 = (1249,1153) ∧
    (ipv6 2).thresholds .ml768 = (657,609) ∧
    oneSided.packets .ml768 = (none,some 1) ∧
    (ipv6 2).request.path.partition 1192 = [1171,21] ∧
    (ipv6 2).request.path.partition 2342 = [1171,1171] ∧
    (ipv6 2).request.path.packets true 2343 = none := by decide

/-- Changing only the first-message ceiling cannot make INIT fragmentable.
The 1392-byte request consists of 28 + 172 + 1192 octets. -/
def initAt (budget : Nat) : Transport :=
  let l := { (ipv6 16).request with initBudget := budget }
  ⟨l,l,true,true⟩

theorem early_vs_extra :
    (ipv6 16).datagrams ⟨36,[]⟩ = none ∧
    (initAt 1391).datagrams ⟨36,[]⟩ = none ∧
    (initAt 1392).datagrams ⟨36,[]⟩ = some 4 ∧
    (ipv6 16).datagrams (add .ml768) = some 7 ∧
    (ipv6 16).datagrams ⟨31,[some 9000]⟩ = none := by decide

def peers : Peer := ⟨true,31 :: KEM.all.map KEM.method⟩
def optional : Proposal := ⟨[31],[[some 36,none]]⟩

def choices (t : Transport) (p : Policy) : List Choice :=
  plansUDP t peers peers optional p KEM.ml true 3

/-- Same inventories and AUTH label. With just one fragmentation notification,
only NONE survives when the exchange policy is permissive. -/
theorem partial_rollout :
    plans peers peers optional strict (classify KEM.ml) true 3 = [add .ml768] ∧
    choices oneSided ⟨false,true⟩ = [⟨31,[none]⟩] ∧
    choices oneSided strict = [] ∧
    choices (ipv6 2) strict = [add .ml768] ∧
    plansUDP (ipv6 2) peers peers optional strict KEM.ml false 3 = [] := by decide

/-- The INIT request with ML-KEM-512 is exactly 1232 bytes before
advertising fragmentation. Its eight-byte Notify is not free. -/
def notify (on : Bool) : Transport :=
  let l := { (ipv6 16).request with initOther := 396 + if on then 8 else 0 }
  { oneSided with request := l, initiatorFrag := on }

theorem notification_cost :
    plansWithin (notify false) peers peers ⟨[35],[]⟩ strict KEM.ml true 2 4 = [⟨35,[]⟩] ∧
    plansWithin (notify true) peers peers ⟨[35],[]⟩ strict KEM.ml true 2 4 = [] := by decide

/-- Example with two separate ADDKEs. Only ML-KEM is trusted by this
policy, but the selected HQC round is mandatory for completion. -/
def pairOffer : Proposal := ⟨[31],[[some 36],[some KEM.hqc3.method]]⟩
def pair : Choice := ⟨31,[some 36,some KEM.hqc3.method]⟩

def twoRounds (fragments rtts packets : Nat) : List Choice :=
  plansWithin (ipv6 fragments) peers peers pairOffer strict KEM.ml true rtts packets

theorem two_budgets :
    (ipv6 8).datagrams pair = some 19 ∧
    twoRounds 7 4 19 = [] ∧ twoRounds 8 3 19 = [] ∧
    twoRounds 8 4 18 = [] ∧ twoRounds 8 4 19 = [pair] := by decide

def responseLimit (bytes : Nat) : Transport :=
  let t := ipv6 8
  { t with response := { t.response with path := { t.response.path with maxInner := bytes } } }

theorem memory_boundary :
    (responseLimit 8985).packets .hqc3 = (some 4,none) ∧
    (responseLimit 8986).packets .hqc3 = (some 4,some 8) := by decide

/-- Add one raw signature to the assumed 256 other inner bytes in each
AUTH. This fixture includes no certificate chain. -/
def signed (s : Sig) (fragments : Nat) : Transport :=
  let leg := { (ipv6 fragments).request with authBody := 256 + s.bytes }
  ⟨leg,leg,true,true⟩

def signedTotals : List (Option Nat) :=
  [Sig.ml44,.ml65,.ml87].map (fun s => (signed s 16).datagrams (add .ml768))

theorem auth_bottleneck :
    signedTotals = [some 11,some 13,some 15] ∧
    (signed .ml65 3).Carries .ml768 ∧
    choices (signed .ml44 3) strict = [add .ml768] ∧
    choices (signed .ml65 3) strict = [] ∧
    choices (signed .ml65 4) strict = [add .ml768] := by decide

/-- Planning assumes a complete execution can be constructed. The actual
gate still rejects an incomplete event or a failed authentication. -/
def actual (done verified : Bool) : Bool :=
  let x : Init := ⟨103,peers,peers,optional,add .ml768⟩
  let rs : List Round := [⟨{ expected 0 36 with completed := done },11,12⟩]
  authorizeUDP (signed .ml44 3) strict KEM.ml x rs ⟨bindTo x rs 1,verified,true⟩

theorem completion :
    actual true true = true ∧ actual false true = false ∧ actual true false = false := by
  decide

end NetworkPQC.IKEv2.Algorithms.Examples
