module

public import NetworkPQC.DNSSEC.Algorithms.Chain

@[expose] public section

/-!
# A synthetic two-delegation trace

The labels in DNSSEC.Examples stand for org. and example.org. A
classically signed response carries one question and an OPT without
options. Every RR owner points to the question. Each child publishes a
KSK and a ZSK per lane. Each lane adds one signature per required set.
-/

namespace NetworkPQC.DNSSEC.Algorithms.Scenario

open PQC Deployment Examples

/-- The terminating root label and one length octet per label. -/
def nameBytes (z : Zone) : Nat :=
  1 + (z.map fun label => 1 + if label = 1 then 3 else 7).sum

/-- Header, QNAME, QTYPE, QCLASS and the mandatory part of the OPT. -/
def base (z : Zone) := 12 + nameBytes z + 2 + 2 + 11

def classicalSig (z : Zone) := rr 2 (sigRdata (nameBytes z) 64)

def dsReply (parent : Zone) (d : Delegation) : Reply :=
  let child := d.label :: parent
  let record := rr 2 (dsRdata 32)
  ⟨base child + record + classicalSig parent,2,nameBytes parent,0,1,record,1232⟩

def keyReply (child : Zone) (d : Delegation) : Reply :=
  let count (l : Lane) := (d.keys.filter fun k => decide (k.lane = l)).length
  ⟨base child + count .classical * rr 2 (keyRdata 64) + classicalSig child,
    2,nameBytes child,count .pq,1,0,1232⟩

def aReply (q : Query) : Reply :=
  ⟨base q.apex + rr 2 4 + classicalSig q.apex,2,nameBytes q.apex,0,1,0,1232⟩

def layout : Layout := ⟨dsReply,keyReply,fun q _ => aReply q⟩

theorem accounts : layout.CountsDNSKEY :=
  ⟨fun _ _ => le_rfl,fun _ _ => Nat.zero_lt_one,fun _ _ => le_rfl⟩

def leafDS := dsReply [1] (hop 2)
def leafKeys := keyReply [2,1] (hop 2)
def leafA := aReply query

theorem trace :
    layout.replies query (answer 42) =
      [dsReply [] (hop 1),keyReply [1] (hop 1),leafDS,leafKeys,leafA] ∧
    leafDS = ⟨187,2,5,0,1,48,1232⟩ ∧
    leafKeys = ⟨307,2,13,2,1,0,1232⟩ ∧
    leafA = ⟨163,2,13,0,1,0,1232⟩ := by decide

/-- The rollover calculation keeps the two PQ keys already present and
adds a second PQ KSK signing the new DNSKEY set. -/
theorem sizes (s : Sig) :
    leafA.total s = 206 + s.bytes ∧
    leafDS.total s = 270 + s.bytes ∧
    leafKeys.total s = 382 + 2 * s.pkBytes + s.bytes ∧
    (leafKeys.overlap s).total s = 441 + 3 * s.pkBytes + 2 * s.bytes := by
  rw [Reply.overlap_total, trace.2.1, trace.2.2.1, trace.2.2.2]
  simp only [Reply.total_eq,Reply.fixed,dnskey,rrsig,rr,keyRdata,sigRdata]
  omega

theorem answer_udp_iff (s : Sig) : leafA.requiredTCP s = 0 ↔ s = .fn512 := by
  cases s with
  | slh h p => cases h <;> cases p <;> decide
  | _ => decide

theorem key_needs_retry (s : Sig) :
    1232 < leafKeys.total s ∧ leafKeys.total s ≤ ceiling ∧
    leafKeys.requiredTCP s = leafKeys.total s := by
  cases s with
  | slh h p => cases h <;> cases p <;> decide
  | _ => decide

/-- Smaller keys can win when many keys share a single signature. -/
theorem five_keys (h : SLHHash) (n : Nat) :
    let pool := {leafKeys with keys := n}
    pool.total (.slh h .s128) < pool.total .ml44 ↔ 5 ≤ n := by
  dsimp only
  rw [Reply.slh128_vs_ml44]
  change 5436 * 1 < 1280 * n ↔ _
  omega

theorem rollover_impossible_iff (s : Sig) :
    (leafKeys.overlap s).requiredTCP s = impossible ↔
      ∃ h, s = .slh h .f192 ∨ s = .slh h .f256 := by
  cases s with
  | slh h p => cases h <;> cases p <;> simp [Reply.impossible_iff,(sizes _).2.2.2] <;> decide
  | _ =>
    simp [Reply.impossible_iff,(sizes _).2.2.2]
    decide

/-- A single KSK signature fits at the protocol ceiling. Two validly
sized RDATA fields can still make the complete RRset undeliverable. -/
theorem rollover_regression (h : SLHHash) (tcp : Nat) :
    let s := Sig.slh h .f192
    (leafKeys.exchange s ceiling).arrives true = true ∧
      ((leafKeys.overlap s).exchange s tcp).arrives true = false := by
  dsimp only
  rw [Reply.requiredTCP_iff, ← Bool.not_eq_true, Reply.requiredTCP_iff,
    (rollover_impossible_iff _).mpr ⟨h,.inl rfl⟩]
  obtain ⟨_,fits,eq⟩ := key_needs_retry (.slh h .f192)
  rw [eq,min_self]
  exact ⟨fits,by unfold impossible; omega⟩

/-- The two largest fast profiles even fail the test on raw signature
size alone, for every old DNSKEY response carrying a PQ signature. -/
theorem fast_overlap {r : Reply} (signed : 0 < r.signatures) (h : SLHHash) :
    (r.overlap (.slh h .f192)).requiredTCP (.slh h .f192) = impossible ∧
    (r.overlap (.slh h .f256)).requiredTCP (.slh h .f256) = impossible := by
  constructor <;> apply Reply.overlap_impossible _ _ _ signed <;> cases h <;> decide

structure Row where
  algorithm : String
  keyBytes : Nat
  signatureBytes : Nat
  answer : Nat
  ds : Nat
  dnskey : Nat
  overlap : Nat
  deriving Repr

def row (s : Sig) : Row :=
  ⟨s.name,s.pkBytes,s.bytes,leafA.total s,leafDS.total s,leafKeys.total s,
    (leafKeys.overlap s).total s⟩

def table : List Row := Sig.all.map row

/-- A small answer still needs its delegation chain on a cache miss. -/
theorem small_answer :
    (leafA.exchange .fn512 0).arrives true = true ∧
    Transport.complete (layout.traffic .fn512 0 query (answer 42)) false = true ∧
    Transport.complete (layout.traffic .fn512 0 query (answer 42)) true = false ∧
    Transport.complete (layout.traffic .fn512 2842 query (answer 42)) true = true := by
  decide

end NetworkPQC.DNSSEC.Algorithms.Scenario
