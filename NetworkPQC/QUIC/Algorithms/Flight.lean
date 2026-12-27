module

public import NetworkPQC.QUIC.Algorithms.Bounds

@[expose] public section

/-!
# First server flight under a QUIC anti-amplification limit

All ClientHello datagrams are credited to one unvalidated path before
the server sends anything. Separate ack-eliciting Initial datagrams
from Handshake datagrams. No coalescing, further input or validation
during the response. Every size below is a UDP payload or a TLS byte
count as indicated.
-/

namespace NetworkPQC.QUIC.Algorithms

/-- TLS byte counts before QUIC framing. 'encrypted' is the subsequent
server Handshake stream. It can exclude a variable part to be added later. -/
structure Exchange where
  client : ℕ
  server : ℕ
  encrypted : ℕ
  deriving Repr, DecidableEq

/-- Recommended initial congestion window in RFC 9002 section 7.2.
This assumes the chosen payload maximum is max_datagram_size. -/
def Layout.initialWindow (d : Layout) :=
  min (10 * d.limit) (max 14720 (2 * d.limit))

namespace Exchange

variable (x : Exchange) (d : Layout)

def received := d.wire 1200 x.client

def response := d.pack 1200 x.server ++ d.pack 0 x.encrypted

def fits := check start (flight (x.received d) (x.response d))

theorem response_sum :
    (x.response d).sum = d.wire 1200 x.server + d.wire 0 x.encrypted := by
  rw [response,List.sum_append]; rfl

theorem fits_iff :
    x.fits d = true ↔
      d.wire 1200 x.server + d.wire 0 x.encrypted ≤ 3 * x.received d := by
  rw [fits,flight_iff,response_sum]

/-- The smallest additional input in bytes. Additional traffic must
independently meet the requirements for legal QUIC datagrams. -/
def shortfall := extra ⟨x.received d,0,false⟩ (x.response d).sum

theorem shortfall_iff (b : ℕ) :
    check start (flight (x.received d + b) (x.response d)) = true ↔ x.shortfall d ≤ b :=
  minimum_extra _ _ _

/-- Least size of the whole TLS ClientHello under this packetization
policy, keeping the server response fixed. -/
def minimumClient : ℕ :=
  match (x.response d).sum with
  | 0 => 0
  | m+1 => d.room 1200 (m / 3) + 1

theorem client_iff (n : ℕ) :
    ({x with client := n} : Exchange).fits d = true ↔ x.minimumClient d ≤ n := by
  rw [fits,flight_iff]
  change (x.response d).sum ≤ 3 * d.wire 1200 n ↔ _
  unfold minimumClient
  cases (x.response d).sum with
  | zero => simp
  | succ m =>
    change _ ↔ d.room 1200 (m / 3) + 1 ≤ n
    have := d.wire_le_iff d.minimum n (m / 3)
    omega

theorem extra_client_iff (n : ℕ) :
    ({x with client := x.client + n} : Exchange).fits d = true ↔
      x.minimumClient d - x.client ≤ n := by
  rw [client_iff]; omega

theorem credit_grows_iff (y : Exchange) :
    3 * x.received d < 3 * y.received d ↔ d.room 1200 (x.received d) < y.client := by
  have h : x.received d < y.received d ↔ _ := d.grows_iff d.minimum x.client y.client
  exact Iff.trans (by omega) h

/-- The new server cost may change at both encryption levels. No
monotonicity of that cost is required. -/
theorem regression_iff (y : Exchange) (prior : x.fits d = true) (larger : x.client ≤ y.client) :
    y.fits d = false ↔
      3 * x.received d - (x.response d).sum + 3 * (y.received d - x.received d) <
        (y.response d).sum - (x.response d).sum := by
  have le : x.received d ≤ y.received d := d.wire_mono d.minimum larger
  rw [fits,flight_iff] at prior
  rw [← Bool.not_eq_true,fits,flight_iff]
  omega

def addAuth (a : ℕ) : Exchange := {x with encrypted := x.encrypted + a}

/-- Convert a UDP payload allowance into room for raw credential bytes.
Return none if even zero such bytes cannot be accommodated. -/
def quota (credit : ℕ) : Option ℕ :=
  let first := d.wire 1200 x.server
  let available := d.room 0 (credit - first)
  if first ≤ credit ∧ x.encrypted ≤ available then some (available - x.encrypted) else none

theorem quota_iff (a credit : ℕ) :
    ((x.addAuth a).response d).sum ≤ credit ↔
      ∃ limit, x.quota d credit = some limit ∧ a ≤ limit := by
  rw [response_sum]
  change d.wire 1200 x.server + d.wire 0 (x.encrypted + a) ≤ credit ↔ _
  have h := d.wire_le_iff (Nat.zero_le _) (x.encrypted + a)
    (credit - d.wire 1200 x.server)
  by_cases base : d.wire 1200 x.server ≤ credit ∧
      x.encrypted ≤ d.room 0 (credit - d.wire 1200 x.server)
  · simp [quota,base.1,base.2]; omega
  · simp [quota,base]; omega

def authBudget := x.quota d (3 * x.received d)

theorem auth_iff (a : ℕ) :
    (x.addAuth a).fits d = true ↔ ∃ limit, x.authBudget d = some limit ∧ a ≤ limit := by
  rw [fits,flight_iff]
  exact x.quota_iff d a _

/-- A second, independent bound on in-flight bytes. All response packets
are in flight at once, with no earlier outstanding bytes, ACKs, losses,
key discard, recovery or probe exceptions. -/
def cappedBudget (window : ℕ) := x.quota d (min (3 * x.received d) window)

theorem capped_iff (window a : ℕ) :
    ((x.addAuth a).fits d = true ∧ ((x.addAuth a).response d).sum ≤ window) ↔
      ∃ limit, x.cappedBudget d window = some limit ∧ a ≤ limit := by
  rw [fits,flight_iff,← Nat.le_min]
  exact x.quota_iff d a _

/-- Extra client bytes cease to enlarge the joint budget once the
congestion window is binding. Keep the server flight unchanged. -/
theorem saturated (window n : ℕ) (le : x.client ≤ n) (bound : window ≤ 3 * x.received d) :
    ({x with client := n} : Exchange).cappedBudget d window = x.cappedBudget d window := by
  have larger : window ≤ 3 * ({x with client := n} : Exchange).received d :=
    Nat.le_trans bound (Nat.mul_le_mul_left 3 (d.wire_mono d.minimum le))
  rw [cappedBudget,cappedBudget,Nat.min_eq_right larger,Nat.min_eq_right bound]
  rfl

/-- Existence of a layout with a minimal datagram count at each stage. -/
def Possible : Prop :=
  ∃ c s h, d.Minimal 1200 x.client c ∧ d.Minimal 1200 x.server s ∧
    d.Minimal 0 x.encrypted h ∧ check start (flight c.sum (s ++ h)) = true

/-- Every layout with those same counts passes the byte check. -/
def Guaranteed : Prop :=
  ∀ c s h, d.Minimal 1200 x.client c → d.Minimal 1200 x.server s →
    d.Minimal 0 x.encrypted h → check start (flight c.sum (s ++ h)) = true

theorem possible_iff :
    x.Possible d ↔ d.low 1200 x.server + d.low 0 x.encrypted ≤ 3 * d.high 1200 x.client := by
  constructor
  · rintro ⟨c,s,h,hc,hs,hh,pass⟩
    rw [flight_iff,List.sum_append] at pass
    have := hc.bounds.2
    have := hs.bounds.1
    have := hh.bounds.1
    omega
  · intro bound
    obtain ⟨c,hc,ec⟩ := Layout.attain_high d.minimum x.client
    obtain ⟨s,hs,es⟩ := Layout.attain_low d.minimum x.server
    obtain ⟨h,hh,eh⟩ := Layout.attain_low (Nat.zero_le d.limit) x.encrypted
    exact ⟨c,s,h,hc,hs,hh,by rwa [flight_iff,List.sum_append,ec,es,eh]⟩

theorem guaranteed_iff :
    x.Guaranteed d ↔ d.high 1200 x.server + d.high 0 x.encrypted ≤ 3 * d.low 1200 x.client := by
  constructor
  · intro all
    obtain ⟨c,hc,ec⟩ := Layout.attain_low d.minimum x.client
    obtain ⟨s,hs,es⟩ := Layout.attain_high d.minimum x.server
    obtain ⟨h,hh,eh⟩ := Layout.attain_high (Nat.zero_le d.limit) x.encrypted
    have pass := all c s h hc hs hh
    rwa [flight_iff,List.sum_append,ec,es,eh] at pass
  · intro bound c s h hc hs hh
    rw [flight_iff,List.sum_append]
    have := hc.bounds.1
    have := hs.bounds.2
    have := hh.bounds.2
    omega

theorem sandwich :
    (x.Guaranteed d → x.fits d = true) ∧ (x.fits d = true → x.Possible d) := by
  have hc : d.Minimal 1200 x.client (d.pack 1200 x.client) := ⟨d.pack_carries d.minimum _,rfl⟩
  have hs : d.Minimal 1200 x.server (d.pack 1200 x.server) := ⟨d.pack_carries d.minimum _,rfl⟩
  have hh : d.Minimal 0 x.encrypted (d.pack 0 x.encrypted) :=
    ⟨d.pack_carries (Nat.zero_le _) _,rfl⟩
  exact ⟨fun a => a _ _ _ hc hs hh,fun b => ⟨_,_,_,hc,hs,hh,b⟩⟩

end Exchange

end NetworkPQC.QUIC.Algorithms
