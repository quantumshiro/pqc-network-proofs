module

public import NetworkPQC.DNSSEC.Delegation

@[expose] public section

/-!
# DNSSEC cache lifetime and a change in validation policy

Time is a linear natural-number clock. TTL fields below are the remaining
values at snapshot time. Signatures have an inclusive validity endpoint,
while an object with zero TTL is never reused from this cache.
-/

namespace NetworkPQC.DNSSEC.Cache

/-- Upper bounds on retention from the received RRset and its signature. -/
structure Received where
  rrset : Nat
  rrsig : Nat

def lifetime (stored : Nat) (ttl : Received) (sig : RRSIG) : Nat :=
  min (min ttl.rrset ttl.rrsig) (min sig.originalTTL (sig.expiration - stored))

def fresh (stored now : Nat) (ttl : Received) (sig : RRSIG) : Bool :=
  decide (stored ≤ now ∧ now < stored + lifetime stored ttl sig)

/-- RFC 4035 section 5.3.3. The experiment uses the largest permitted TTL. -/
theorem fresh_iff (stored now : Nat) (ttl : Received) (sig : RRSIG) :
    fresh stored now ttl sig = true ↔
      stored ≤ now ∧ now < stored + ttl.rrset ∧ now < stored + ttl.rrsig ∧
      now < stored + sig.originalTTL ∧ now < sig.expiration := by
  rw [fresh, decide_eq_true_eq]
  unfold lifetime
  omega

/-- Sharp worst-case deadline for a collection of old objects with a
common bound on the *effective* lifetime and latest possible receipt.
It is sharp even when signature inception was checked on receipt. -/
theorem drained_iff {last cap now : Nat} (past : last ≤ now) :
    (∀ stored ttl sig, stored ≤ last → sig.current stored = true →
      lifetime stored ttl sig ≤ cap → fresh stored now ttl sig = false) ↔
      last + cap ≤ now := by
  constructor
  · intro drained
    let sig : RRSIG := ⟨last, last + cap, cap, 1⟩
    let ttl : Received := ⟨cap, cap⟩
    have eq : lifetime last ttl sig = cap := by simp [lifetime, ttl, sig]
    have old := drained last ttl sig (Nat.le_refl last) (by simp [RRSIG.current, sig]) (Nat.le_of_eq eq)
    simp only [fresh, decide_eq_false_iff_not, eq] at old
    omega
  · intro waited stored ttl sig latest _ bounded
    simp only [fresh, decide_eq_false_iff_not]
    omega

/-- A conservative cache model retains each selected DS and DNSKEY RRset
with its own received TTLs, alongside the final answer. -/
def chainRecords (l : Lane) (z : Zone) : List Delegation → List (Statement × RRSIG)
  | [] => []
  | d :: ds =>
    let child := d.label :: z
    (.ds z child d.records, (d.select l).dsSig) ::
      (.dnskey child d.keys, (d.select l).keySig) :: chainRecords l child ds

structure Snapshot where
  stored : Nat
  query : Query
  response : Response
  ttl : Statement → RRSIG → Received

def Snapshot.records (c : Snapshot) (l : Lane) : List (Statement × RRSIG) :=
  (.answer c.query c.response.data, c.response.answerSig l) ::
    chainRecords l [] c.response.steps

def Snapshot.live (c : Snapshot) (now : Nat) (l : Lane) : Bool :=
  (c.records l).all fun (m, s) => fresh c.stored now (c.ttl m s) s

/-- Thought experiment. An application reuses a previous positive decision
under the old policy for as long as the old proof remains in cache. -/
def Snapshot.reuse (c : Snapshot) (previous : Validator) (old : Phase)
    (now : Nat) (q : Query) : Bool :=
  decide (q = c.query) && decide (c.stored = previous.now) &&
    previous.accepts old c.query c.response && old.passes (c.live now)

/-- Recheck the exact query under the current trust store and policy,
including the cache lifetime of every required selected RRset. -/
def Snapshot.recheck (c : Snapshot) (v : Validator) (p : Phase) (q : Query) : Bool :=
  decide (q = c.query) && p.passes (c.live v.now) && v.accepts p q c.response

variable {c : Snapshot} {v : Validator} {p : Phase} {q : Query}

theorem recheck_iff :
    c.recheck v p q = true ↔ q = c.query ∧ v.accepts p q c.response = true ∧
      ∀ l, p.requires l = true → ∀ a ∈ c.records l,
        fresh c.stored v.now (c.ttl a.1 a.2) a.2 = true := by
  simp only [Snapshot.recheck, Bool.and_eq_true, decide_eq_true_eq, Phase.passes_iff,
    Snapshot.live, List.all_eq_true]
  exact ⟨fun ⟨⟨key, live⟩, pass⟩ => ⟨key, pass, live⟩,
    fun ⟨key, pass, live⟩ => ⟨⟨key, live⟩, pass⟩⟩

theorem recheck_sound {world : World} (h : Sound v world .pq)
    (strict : p.requires .pq = true) (hit : c.recheck v p q = true) :
    world.authorized q c.response.data :=
  h.pq_accept strict (recheck_iff.mp hit).2.1

/-- If the final old answer has drained, the old classical cache decision
cannot be reused. No bound on the other RRsets is needed for this result. -/
theorem no_legacy_reuse {previous : Validator} {last cap now : Nat}
    (latest : c.stored ≤ last) (waited : last + cap ≤ now)
    (bounded : lifetime c.stored
      (c.ttl (.answer c.query c.response.data) (c.response.answerSig .classical))
      (c.response.answerSig .classical) ≤ cap) :
    c.reuse previous .legacy now q = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  simp only [Snapshot.reuse, Phase.passes, Snapshot.live, Snapshot.records,
    List.all_cons, Bool.and_eq_true] at hit
  have live := hit.2.1
  simp only [fresh, decide_eq_true_eq] at live
  omega

/-- A stricter policy loses a cache hit exactly when the PQ path or one
of its cached components is missing from a still-usable classical entry. -/
theorem dual_miss_iff (old : c.recheck v .legacy q = true) :
    c.recheck v .dual q = false ↔
      v.evidence q c.response .pq = false ∨ c.live v.now .pq = false := by
  simp only [Snapshot.recheck, Validator.accepts, Phase.passes, Bool.and_eq_true] at old ⊢
  cases c.live v.now .pq <;> simp [old.1.1, old.1.2, old.2]

end NetworkPQC.DNSSEC.Cache
