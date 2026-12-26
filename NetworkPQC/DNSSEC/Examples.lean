module

public import NetworkPQC.DNSSEC.Cache
public import NetworkPQC.DNSSEC.Deployment
public import NetworkPQC.DNSSEC.Transport

@[expose] public section

/-!
# Small, fully evaluable positive paths and counterexamples

The oracle below models two distinct key roles per zone, two lanes,
and an independent registry of allowed statements. The classical lane
recognizes nonzero tokens but offers no semantic guarantee.
-/

namespace NetworkPQC.DNSSEC.Examples

open Adoption Deployment Cache

def ksk (i : Nat) (l : Lane) : Key := ⟨l, 2*i, true⟩
def zsk (i : Nat) (l : Lane) : Key := ⟨l, 2*i + 1, true⟩

def keys (i : Nat) : List Key :=
  [ksk i .classical, zsk i .classical, ksk i .pq, zsk i .pq]

def ref (i : Nat) (l : Lane) : Nat := 2*i + if l = .pq then 1 else 0

def records (i : Nat) : List Nat := [ref i .classical, ref i .pq]

def label (z : Zone) : Nat := z.headD 0

def signedStatement : Statement → Bool
  | .ds _ child rs => decide (rs = records (label child))
  | .dnskey z ks => decide (ks = keys (label z))
  | .answer _ data => decide (data = 42)

def world : World where
  issued _ m s := s.token = 1 ∧ signedStatement m = true
  delegated z k := k = ksk (label z) k.lane
  trusted z k := k ∈ keys (label z)
  authorized _ data := data = 42

def validator (now : Nat) : Validator where
  now := now
  anchor k := decide (k = zsk 0 k.lane)
  matchesDS z n k := decide (n = ref (label z) k.lane ∧ k = ksk (label z) k.lane)
  verify k m s := decide (s.token = 1) && (decide (k.lane = .classical) || signedStatement m)

/-- The PQ hypothesis actually holds for this toy validator on all inputs. -/
theorem pq_sound (now : Nat) : Sound (validator now) world .pq where
  root k lane ok := by
    simp only [validator, decide_eq_true_eq, lane] at ok
    simp [world, ok, keys, label]
  recorded z k m s _ ok := by
    obtain ⟨lane, _, _, verified⟩ := (Validator.check_iff _).mp ok
    simpa [validator, world, lane] using verified
  delegate z child k rs s record key _ _ _ _ matched := by
    simp only [validator, decide_eq_true_eq] at matched
    exact matched.2
  keyset z k ks s next _ _ issued _ member := by
    have eq : ks = keys (label z) := of_decide_eq_true issued.2
    rw [eq] at member
    exact member
  publish _ data _ _ _ _ issued := by
    change data = 42
    exact of_decide_eq_true issued.2

def sig (token : Nat := 1) : RRSIG := ⟨0, 100, 60, token⟩

def hop (i : Nat) (pqDS : Nat := 1) : Delegation where
  label := i
  records := records i
  keys := keys i
  select l := ⟨ref i l, ksk i l, zsk i l, sig (if l = .pq then pqDS else 1), sig 1⟩

def query : Query := ⟨[2, 1], .a⟩

def answer (data : Nat) (pqDS : Nat := 1) : Response :=
  ⟨zsk 0, [hop 1, hop 2 pqDS], data, fun _ => sig 1⟩

theorem dual_success :
    (validator 10).accepts .dual query (answer 42) = true ∧
    world.authorized query (answer 42).data :=
  ⟨by decide, (pq_sound 10).pq_accept (p := .dual) rfl (by decide)⟩

/-- A perfectly usable child answer signature cannot repair a missing
PQ signature on the parent's DS RRset. -/
theorem partial_delegation :
    (validator 10).check .pq (zsk 2 .pq) (.answer query 42) (sig 1) = true ∧
    (validator 10).accepts .legacy query (answer 42 0) = true ∧
    (validator 10).accepts .dual query (answer 42 0) = false ∧
    (validator 10).accepts .pqOnly query (answer 42 0) = false := by decide

/-- Even when PQ is sound, accepting either lane admits an unauthorized answer. -/
theorem either_insufficient :
    Sound (validator 10) world .pq ∧
    (validator 10).either query (answer 7) = true ∧
    ¬world.authorized query (answer 7).data ∧
    (validator 10).accepts .dual query (answer 7) = false :=
  ⟨pq_sound 10, by decide, by change (7 : Nat) ≠ 42; decide, by decide⟩

def node (k : Key) : Nat := k.id / 2

def survey (middle : Nat) : Survey Nat where
  population := {0, 1, 2, 3, 4, 5}
  installed := {0, 1, 2, 3, 4}
  signed := [0, middle, 2]
  verified := [3]
  policies := [(3, .pqOnly)]

theorem equal_rates :
    (survey 1).rates = some (5/6, 4/6, 1/6) ∧
    (survey 4).rates = some (5/6, 4/6, 1/6) ∧
    (survey 1).counts = (survey 4).counts := by decide +kernel

theorem placement_matters :
    sites node (answer 42) = {0, 1, 2} ∧
    (replay node (validator 10) (survey 1).signers).evidence query (answer 42) .pq = true ∧
    (replay node (validator 10) (survey 4).signers).evidence query (answer 42) .pq = false := by
  decide

def cached (r : Response) : Snapshot :=
  ⟨10, query, r, fun _ _ => ⟨30, 40⟩⟩

/-- Old cached approval would still be returned after activation of the
strict policy. Rechecking makes the safety versus availability cost explicit. -/
theorem stale_decision :
    (cached (answer 7)).reuse (validator 10) .legacy 20 query = true ∧
    (cached (answer 7)).recheck (validator 20) .pqOnly query = false ∧
    ¬world.authorized query (answer 7).data ∧
    (cached (answer 7)).reuse (validator 10) .legacy 40 query = false :=
  ⟨by decide, by decide, by change (7 : Nat) ≠ 42; decide, by decide⟩

/-- The chain remains cryptographically verifiable. Only the old PQ
delegation's cache entry has hit its TTL, so a new lookup is required. -/
def shortDelegation : Snapshot :=
  let d : Delegation := { hop 2 with select := fun l =>
      let a := (hop 2).select l
      if l = .pq then { a with dsSig := { a.dsSig with expiration := 15 } } else a }
  cached { answer 42 with steps := [hop 1, d] }

theorem cache_miss :
    shortDelegation.recheck (validator 14) .dual query = true ∧
    (validator 15).accepts .dual query shortDelegation.response = true ∧
    shortDelegation.recheck (validator 15) .legacy query = true ∧
    shortDelegation.recheck (validator 15) .dual query = false ∧
    (cached (answer 42)).recheck (validator 15) .dual query = true := by decide

def demand : Demand := ⟨query, [answer 42]⟩

theorem zero_loss_service :
    Service node (validator 10) (survey 1) {3} [demand] 0 := by
  refine ⟨(secured_iff _ _).mpr (by decide), ?_⟩
  intro failed _ size d member
  have empty : failed = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero size)
  rw [empty, Finset.sdiff_empty]
  rw [List.mem_singleton] at member
  subst d
  exact ⟨answer 42, by simp [demand], by decide⟩

/-- No active site can replace this particular middle authority. -/
theorem one_failure_fatal :
    ¬Service node (validator 10) (survey 1) {3} [demand] 1 := by
  intro ok
  obtain ⟨resp, valid, sitesLive, _⟩ := service_sound node (validator 10)
    (failures := {1}) (d := demand) (pq_sound 10) ok (by decide) (by decide) (by simp)
  simp only [demand, List.mem_singleton] at valid
  subst resp
  exact (by decide : ¬sites node (answer 42) ⊆ (survey 1).signers \ {1}) sitesLive

/-- Synthetic per-exchange sizes. Only the last exchange changes. -/
def traffic (retry : Nat) : List Transport.Exchange :=
  [⟨400, 0, 1232, 0⟩, ⟨500, 2460, 1232, retry⟩]

theorem transport_loss :
    Transport.complete (traffic 0) false = true ∧
    Transport.complete (traffic 0) true = false ∧
    Transport.complete (traffic 4096) true = true := by decide

end NetworkPQC.DNSSEC.Examples
