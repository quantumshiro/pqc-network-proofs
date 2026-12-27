module

public import NetworkPQC.DNSSEC.Transport
public import NetworkPQC.PQC.Signature

@[expose] public section

/-!
# DNSSEC sizes at the boundary of a single DNS message

The input is a layout of the required records. Owner is the actual
encoded owner length, possibly a pointer. The RRSIG signer name is
uncompressed. Count binary field sizes, excluding the TCP length prefix.
All limits are effective DNS payload limits, after transport overheads.
-/

namespace NetworkPQC.DNSSEC.Algorithms

open PQC Transport

/-- The two-octet length field limits an individual DNS message. -/
def ceiling : Nat := 65535

/-- Larger than every permitted TCP payload, hence an infeasible threshold. -/
def impossible : Nat := ceiling + 1

def keyRdata (pk : Nat) := 4 + pk
def sigRdata (signer sig : Nat) := 18 + signer + sig
def dsRdata (digest : Nat) := 4 + digest

def rr (owner rdata : Nat) := owner + 10 + rdata
def dnskey (owner : Nat) (s : Sig) := rr owner (keyRdata s.pkBytes)
def rrsig (owner signer : Nat) (s : Sig) := rr owner (sigRdata signer s.bytes)

/-- Each PQ RDATA field is encodable in isolation. This says nothing
about fitting the DNSKEY RRset and its covering signatures together. -/
theorem rdata_fits (s : Sig) {signer : Nat} (valid : signer ≤ 255) :
    keyRdata s.pkBytes ≤ ceiling ∧ sigRdata signer s.bytes ≤ ceiling := by
  have bounds := s.byte_bounds
  unfold keyRdata sigRdata ceiling
  omega

/-- Original counts the baseline records, including renewed signatures
of unchanged length. Other counts extra octets independent of PQ key
and signature sizes, for instance a DS with a fixed digest length. -/
structure Reply where
  original : Nat
  owner : Nat
  signer : Nat
  keys : Nat
  signatures : Nat
  other : Nat
  udp : Nat
  deriving DecidableEq, Repr

namespace Reply

variable (r : Reply) (s : Sig) (tcp : Nat)

def fixed := r.original + r.other

def extra :=
  r.other + r.keys * dnskey r.owner s + r.signatures * rrsig r.owner r.signer s

def total := r.original + r.extra s

def exchange : Exchange :=
  ⟨r.original,r.extra s,min ceiling r.udp,min ceiling tcp⟩

def limit := min ceiling (max r.udp tcp)

theorem total_eq :
    r.total s = r.fixed + r.keys * dnskey r.owner s +
      r.signatures * rrsig r.owner r.signer s := by
  simp [total,extra,fixed,Nat.add_assoc]

theorem sig_lower (present : 0 < r.signatures) :
    rrsig r.owner r.signer s ≤ r.total s := by
  rw [total_eq]
  exact le_trans (Nat.le_mul_of_pos_left _ present) (Nat.le_add_left ..)

/-- A DNSKEY and a covering RRSIG from one catalog profile contribute
at least 1563 raw octets and 42 required fixed octets, even before any
name lengths, question, header or other records are counted. -/
theorem dnskey_lower (key : 0 < r.keys) (sig : 0 < r.signatures) :
    1605 ≤ r.total s := by
  have raw : 1563 ≤ s.pkBytes + s.bytes := by
    cases s with
    | slh h p => cases h <;> cases p <;> decide
    | _ => decide
  have oneKey := Nat.le_mul_of_pos_left (dnskey r.owner s) key
  have oneSig := Nat.le_mul_of_pos_left (rrsig r.owner r.signer s) sig
  rw [total_eq]
  have need : 1605 ≤ dnskey r.owner s + rrsig r.owner r.signer s := by
    unfold dnskey rrsig rr keyRdata sigRdata
    omega
  omega

theorem exchange_fits :
    (r.exchange s tcp).arrives true = true ↔ r.total s ≤ r.limit tcp := by
  simp only [exchange,Exchange.arrives,Exchange.size,ite_true,Bool.or_eq_true,
    decide_eq_true_eq,limit,total]
  omega

theorem original_fits :
    (r.exchange s tcp).arrives false = true ↔ r.original ≤ r.limit tcp := by
  simp only [exchange,Exchange.arrives,Exchange.size,Bool.false_eq_true,ite_false,
    Nat.add_zero,Bool.or_eq_true,decide_eq_true_eq,limit]
  omega

/-- Return the full message size when UDP is inadequate. A failed UDP
response contributes no payload to the TCP retry. -/
def requiredTCP :=
  if ceiling < r.total s then impossible
  else if r.total s ≤ r.udp then 0 else r.total s

theorem requiredTCP_iff :
    (r.exchange s tcp).arrives true = true ↔ r.requiredTCP s ≤ min ceiling tcp := by
  rw [exchange_fits,limit,requiredTCP]
  unfold impossible
  split_ifs <;> omega

theorem impossible_iff : r.requiredTCP s = impossible ↔ ceiling < r.total s := by
  rw [requiredTCP]
  unfold impossible
  split_ifs <;> constructor <;> intro h <;> first | contradiction | omega

theorem udp_iff : r.requiredTCP s = 0 ↔ r.total s ≤ min ceiling r.udp := by
  rw [requiredTCP]
  unfold impossible
  split_ifs <;> constructor <;> intro h <;> first | contradiction | omega

/-- Exactly one of the following causes a transport regression from a
working original response. The new reply exceeds the DNS message ceiling,
or it fits the protocol but neither transport can carry it. -/
theorem regression_iff :
    ((r.exchange s tcp).arrives false = true ∧ (r.exchange s tcp).arrives true = false) ↔
      r.original ≤ r.limit tcp ∧
        (ceiling < r.total s ∨ r.total s ≤ ceiling ∧ max r.udp tcp < r.total s) := by
  rw [original_fits,← Bool.not_eq_true,exchange_fits,limit]
  omega

/-- The residual room must be checked even when the requested count
is zero. Subtraction in Nat saturates at zero. -/
theorem copies_iff (base width count budget : Nat) (pos : 0 < width) :
    base + count * width ≤ budget ↔ base ≤ budget ∧ count ≤ (budget - base) / width := by
  rw [Nat.le_div_iff_mul_le pos]
  omega

def beforeKeys := r.fixed + r.signatures * rrsig r.owner r.signer s
def beforeSignatures := r.fixed + r.keys * dnskey r.owner s

theorem signature_limit_iff :
    (r.exchange s tcp).arrives true = true ↔
      r.beforeSignatures s ≤ r.limit tcp ∧
      r.signatures ≤ (r.limit tcp - r.beforeSignatures s) / rrsig r.owner r.signer s := by
  rw [exchange_fits,total_eq]
  exact copies_iff _ _ _ _ (by unfold rrsig rr; omega)

theorem key_limit_iff :
    (r.exchange s tcp).arrives true = true ↔
      r.beforeKeys s ≤ r.limit tcp ∧
      r.keys ≤ (r.limit tcp - r.beforeKeys s) / dnskey r.owner s := by
  rw [exchange_fits,total_eq,Nat.add_right_comm]
  exact copies_iff _ _ _ _ (by unfold dnskey rr; omega)

/-- Retain the old keys and add one new key. Re-sign the updated
DNSKEY set with both keys, which may use different algorithms. -/
def overlap : Reply :=
  { r with original := r.total s, other := 0, keys := 1, signatures := 1 }

theorem overlap_total (new : Sig) :
    (r.overlap s).total new = r.total s + dnskey r.owner new +
      rrsig r.owner r.signer new := by
  simp [overlap,total_eq,fixed,Nat.add_assoc]

/-- This obstruction is independent of compression, preexisting records
and the public key sizes. The two signatures alone exceed the ceiling. -/
theorem overlap_impossible (new : Sig) (signed : 0 < r.signatures)
    (large : ceiling < s.bytes + new.bytes) :
    (r.overlap s).requiredTCP new = impossible := by
  rw [impossible_iff,overlap_total]
  have old := r.sig_lower s signed
  unfold rrsig rr sigRdata at old ⊢
  omega

theorem overlap_loss_iff (new : Sig) :
    ((r.exchange s tcp).arrives true = true ∧
      ((r.overlap s).exchange new tcp).arrives true = false) ↔
    r.total s ≤ r.limit tcp ∧
      r.limit tcp - r.total s < dnskey r.owner new + rrsig r.owner r.signer new := by
  rw [exchange_fits,← Bool.not_eq_true,exchange_fits,overlap_total]
  change (_ ∧ ¬ _ ≤ r.limit tcp) ↔ _
  omega

/-- Compare profiles after cancelling all unchanged fields. -/
theorem total_le_iff (u : Sig) :
    r.total s ≤ r.total u ↔
    r.keys * s.pkBytes + r.signatures * s.bytes ≤
      r.keys * u.pkBytes + r.signatures * u.bytes := by
  simp only [total_eq,dnskey,rrsig,rr,keyRdata,sigRdata,Nat.mul_add]
  omega

/-- Over all record layouts a profile dominates on size exactly when
neither of its two variable-length fields is larger. -/
theorem all_le_iff (u : Sig) :
    (∀ e : Reply, e.total s ≤ e.total u) ↔ s.pkBytes ≤ u.pkBytes ∧ s.bytes ≤ u.bytes := by
  simp only [total_le_iff]
  constructor
  · intro h
    exact ⟨by simpa using h ⟨0,2,1,1,0,0,1232⟩,by simpa using h ⟨0,2,1,0,1,0,1232⟩⟩
  · rintro ⟨keys,sigs⟩ e
    exact Nat.add_le_add (Nat.mul_le_mul_left _ keys) (Nat.mul_le_mul_left _ sigs)

/-- A smaller public key can be outweighed by a larger signature.
The inequality is independent of owner name compression and base size. -/
theorem slh128_vs_ml44 (hash : SLHHash) :
    r.total (.slh hash .s128) < r.total .ml44 ↔
      5436 * r.signatures < 1280 * r.keys := by
  rw [← not_le,total_le_iff]
  change (¬r.keys * 1312 + r.signatures * 2420 ≤ r.keys * 32 + r.signatures * 7856) ↔ _
  omega

end Reply

end NetworkPQC.DNSSEC.Algorithms
