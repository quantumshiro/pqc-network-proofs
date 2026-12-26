import NetworkPQC.BGP.Deployment
import NetworkPQC.BGP.Lookup
import NetworkPQC.BGP.RPKI

/-!
# Synthetic, kernel-evaluated migration regressions

These are small symbolic traces with a table of authorized toy tokens,
not implementations of any signature algorithm. The independent OpenSSL
interoperability test exercises the actual ML-DSA adapter.
-/

namespace NetworkPQC.Examples

open BGP BGP.Routing BGP.Export NetworkPQC.Control

def v4 : Prefix := ⟨.ipv4, [true, false, true, false]⟩
def moreSpecific : Prefix := ⟨.ipv4, v4.bits ++ [true]⟩
def v6 : Prefix := {v4 with afi := .ipv6}
def root : VRP := ⟨v4, 4, 64496⟩
def other : VRP := ⟨v4, 5, 64499⟩

theorem coverage_vectors :
    rov [root] v6 64496 = .notFound ∧
    rov [root] moreSpecific 64496 = .invalid ∧
    rov [root] v4 64499 = .invalid ∧
    rov [root, other] moreSpecific 64499 = .valid ∧
    rov [other, root] v4 64496 = .valid ∧
    rov [{root with origin := 0}] v4 0 = .invalid := by decide

def edge : Session := ⟨64498, 64497, true, true⟩
def path : Path := [{asn := 64497}, {asn := 64496}]

def key1 : Binding Nat := ⟨64496, 1, 11⟩
def key2 : Binding Nat := ⟨64497, 2, 12⟩
def good : View Nat := ⟨true, [root], [key1, key2]⟩
def db : Snapshot Nat := fun _ => good

def offset : Lane → Nat
  | .classical => 0
  | .pq => 10

def inner (l : Lane) : Segment Nat := ⟨1, 1 + offset l⟩
def outer (l : Lane) : Segment Nat := ⟨2, 2 + offset l⟩

def signer : Signer Nat := fun l h _ =>
  if h.asn = 64496 then some (inner l) else some (outer l)

def tokenCheck (pk : Nat) (m : Message Nat) (token : Nat) : Bool :=
  let l := m.lane
  (decide (pk = 11) && decide (token = (inner l).sig) &&
    decide (m = ⟨64497, [{asn := 64496}], [], l, v4⟩)) ||
  (decide (pk = 12) && decide (token = (outer l).sig) &&
    decide (m = ⟨64498, path, [inner l], l, v4⟩))

def toy : Crypto Nat Nat := ⟨tokenCheck, fun l _ => if l = .pq then 2420 else 72⟩

def both := generate signer .dual v4 edge.receiver path
def oldOnly : Update Nat := { both with pq := none }
def newOnly : Update Nat := { both with classical := none }
def wrongPQ : Update Nat := { both with pq := some [⟨2, 999⟩, inner .pq] }
def shortPQ : Update Nat := { both with pq := some [outer .pq] }
def missingOriginPQ : Snapshot Nat := fun l =>
  if l = .pq then {good with vrps := []} else good

def allSuites : Lane → Bool := fun _ => true

theorem genuine_round_trip :
    admit toy .dual db edge both = true ∧
    admit toy .pqOnly db edge newOnly = true ∧
    admit toy .legacy db edge oldOnly = true ∧
    both.bytes toy = 5137 ∧ newOnly.bytes toy = 4946 := by decide

/-- A passing RFC-style result does not imply post-quantum verification.
This witness uses a *genuine* classical lane in the toy world. -/
theorem disjunction_insufficient :
    baseline toy db allSuites edge wrongPQ = .valid ∧
    verified toy db edge wrongPQ .pq = false ∧
    admit toy .dual db edge wrongPQ = false ∧
    admit toy .pqOnly db edge wrongPQ = false ∧
    baseline toy db allSuites edge oldOnly = .valid ∧
    admit toy .pqOnly db edge oldOnly = false := by decide

theorem unsupported_or_malformed :
    baseline toy db (fun _ => false) edge both = .unsigned ∧
    baseline toy db allSuites edge shortPQ = .withdraw ∧
    admit toy .legacy db edge shortPQ = false ∧
    baseline toy db allSuites edge {both with asPathPresent := true} = .withdraw ∧
    baseline toy db allSuites {edge with peer := 64496} both = .withdraw ∧
    baseline toy db allSuites {edge with receiver := 64496} both = .withdraw := by decide

theorem binds_fields :
    admit toy .pqOnly db {edge with receiver := 64499} both = false ∧
    admit toy .pqOnly db edge {both with path := [{asn := 64497, count := 3}, {asn := 64496}]} =
      false ∧
    admit toy .pqOnly db edge {both with pq := some [outer .pq, ⟨2, 11⟩]} = false ∧
    admit toy .pqOnly db edge {both with nlri := v6} = false ∧
    admit toy .pqOnly db edge {both with path := [{asn := 64497, count := 0}, {asn := 64496}]} =
      false := by decide

theorem path_is_not_origin_authorization :
    baseline toy missingOriginPQ allSuites edge newOnly = .valid ∧
    admit toy .pqOnly missingOriginPQ edge newOnly = false ∧
    admit toy .dual missingOriginPQ edge both = false ∧
    admit toy .legacy missingOriginPQ edge both = true := by decide

theorem cannot_fit_on_basic_link :
    baseline toy db allSuites {edge with extended := false} both = .tooLarge ∧
    admit toy .dual db {edge with extended := false} both = false ∧
    admit toy .legacy db {edge with extended := false} oldOnly = true := by decide

def cfg (view : Snapshot Nat := db) : Config Nat := ⟨view, fun _ _ => ⟨true, true⟩⟩
def start : RIB Nat Nat := initial .legacy 0 (cfg db)
def oldRoute : Route Nat := ⟨64497, oldOnly⟩
def newRoute : Route Nat := ⟨64497, both⟩
def g := gate toy 64498
def trace (xs : List (Action Nat Nat)) := run g start xs
def before : List (Action Nat Nat) := [.announce oldRoute]
def cut : List (Action Nat Nat) := before ++ [.advance .dual]
def after : List (Action Nat Nat) := cut ++ [.announce newRoute, .advance .pqOnly]
def revoke : List (Action Nat Nat) := after ++
  [.refresh 5 (cfg missingOriginPQ), .refresh 4 (cfg db), .advance .legacy, .announce oldRoute]

theorem migration_trace :
    (trace before).table oldRoute.slot = some oldRoute ∧
    (trace cut).table oldRoute.slot = none ∧
    (trace after).phase = .pqOnly ∧
    select (trace after) v4 [64497] (fun _ => 0) = some newRoute ∧
    (trace revoke).table oldRoute.slot = none ∧
    (trace revoke).version = 5 ∧ (trace revoke).phase = .pqOnly := by decide

/-- A phase-only implementation which retains, without rechecking, the old
table violates the current-policy invariant. -/
theorem stale_table_counterexample :
    ¬Valid g {(trace before) with phase := .dual} := by
  intro h
  have hh := (h oldRoute.slot oldRoute (by decide)).2
  exact (by decide : g.check .dual (trace before).data oldRoute ≠ true) hh

/-- Correct revalidation cannot give current-route freshness. A still-valid
historical update can be replayed after a withdrawal. -/
theorem replay_boundary :
    (trace (after ++ [.withdraw newRoute.slot])).table newRoute.slot = none ∧
    (trace (after ++ [.withdraw newRoute.slot, .announce newRoute])).table newRoute.slot =
      some newRoute := by decide

/-- RFC 8207's operational distinction between selection and forwarding.
A low score is not a filter. A more specific entry wins over a less specific
one if a second, unfiltered table leaks it into the candidate set. -/
def childRoute : Route Nat := ⟨64497, {oldOnly with nlri := moreSpecific}⟩
def destination : Prefix := ⟨.ipv4, moreSpecific.bits ++ List.replicate 27 false⟩

def contaminated : RIB Nat Nat :=
  {(trace after) with table := fun k =>
    if k = childRoute.slot then some childRoute else (trace after).table k}

def preference (r : Route Nat) : Nat := if r.update.nlri = v4 then 1000000 else 0

theorem longest_match_counterexample :
    preference childRoute < preference newRoute ∧
    admit toy .pqOnly db edge childRoute.update = false ∧
    Lookup.resolve contaminated destination [v4, moreSpecific] [64497] preference =
      some childRoute ∧
    Lookup.resolve (trace (after ++ [.announce childRoute])) destination
      [v4, moreSpecific] [64497] preference = some newRoute := by decide

open Authority RPKI

def resources : Resources := ⟨[v4], [64496, 64497]⟩
def stamp (l : Lane) : Metadata := ⟨l, 1, 0, 9⟩
def pub (issuer subject : Lane) : Publication Nat Nat Bool :=
  ⟨1, resources, .via (stamp issuer) 2 resources true
    (.leaf (stamp .pq) (.router subject key1) true)⟩

def repo (ps : List (Publication Nat Nat Bool)) : Repository Nat Nat Bool where
  time := 3
  anchored := fun _ i _ => decide (i = 1)
  revoked := fun _ _ => false
  verify := fun _ _ _ valid => valid
  publications := ps
  ready := fun _ => true

theorem trust_path_vectors :
    ((repo [pub .pq .pq]).view .pq).keys = [key1] ∧
    ((repo [pub .classical .pq]).view .pq).keys = [] ∧
    ((repo [pub .pq .classical]).view .pq).keys = [] ∧
    (({(repo [pub .pq .pq]) with time := 9}).view .pq).keys = [] ∧
    (({(repo [pub .pq .pq]) with revoked := fun i _ => decide (i = 2)}).view .pq).keys = [] ∧
    ((repo [{(pub .pq .pq) with scope := ⟨[v4], [64497]⟩}]).view .pq).keys = [] := by decide

end NetworkPQC.Examples
