import SharedBounds
import ProtocolLaws
import Transit

/-!
# Shared configuration and a shared transit signer

For individual protocol checks the specified pair law is the same
as in ProtocolLaws. The first input is now common to all checks.
In the routing case this single input is represented by one actual
signer in the candidate lists of the global activation test.
-/

namespace Paper.Shared

open Finset Paper.Probability Paper.ParallelServices
open Paper.ProtocolLaws Paper.ProtocolEvents Paper.Scale

set_option autoImplicit false

theorem sample_mean (r : ℚ) (hr : 0 ≤ r ∧ r ≤ 1) (f : Bool → ℚ) :
    mean (sample r hr) f = (1-r)*f false + r*f true := by
  simp [mean, sample]

/- A homogeneous response, with a common input sampled from a binary law. -/
section Binary

variable {W : Type} (r : ℚ) (hr : 0 ≤ r ∧ r ≤ 1)
    (ν : Law W) (T : Bool → W → Bool) (d : ℕ)

def localLaws (_ : Bool) (_ : Fin d) := ν
def localEvents (x : Bool) (_ : Fin d) := T x

/-- The same product law for each pair as for a single attempt with X
and Y independent. This puts no constraint on dependence among the Ys
given X. -/
theorem same_pair (P : Law (Bool × (Fin d → W)))
    (paired : Paired (sample r hr) (localLaws ν d) P) (i : Fin d)
    (F : Bool × W → Bool) :
    P.prob (fun u => F (u.1, u.2 i)) = ((sample r hr).product ν).prob F := by
  rw [paired i F, attach_prob, Law.prob, Law.product, sum_product]
  apply sum_congr rfl
  intro x _
  unfold Law.prob localLaws
  rw [mul_sum]
  apply sum_congr rfl
  intro w _
  split <;> simp

def full (p : Bool → ℚ) := (1-r)*p false ^ d + r*p true ^ d
def marginal (p : Bool → ℚ) := (1-r)*p false + r*p true
def least (p : Bool → ℚ) :=
  marginal r (fun x => max 0 (1 - (d : ℚ)*(1-p x)))

theorem binary_rates (p : Bool → ℚ) (h : ∀ x, ν.prob (T x) = p x) :
    (conditional (sample r hr) (localLaws ν d)).prob (allPass (localEvents T d)) =
      full r d p ∧
    (copies (sample r hr) (localLaws ν d)).prob (copiesPass (localEvents T d)) =
      marginal r p ^ d := by
  have rates := equal_rates (sample r hr) (localLaws ν d) (localEvents T d) p
    (fun x _ => h x)
  rw [sample_mean, sample_mean] at rates
  exact rates

theorem binary_range (pos : 0 < d) (p : Bool → ℚ) (h : ∀ x, ν.prob (T x) = p x)
    (a : ℚ) :
    (∃ P, Paired (sample r hr) (localLaws ν d) P ∧
      P.prob (allPass (localEvents T d)) = a) ↔ least r d p ≤ a ∧ a ≤ marginal r p := by
  rw [equal_range (sample r hr) (localLaws ν d) (localEvents T d) pos p (fun x _ => h x),
      sample_mean, sample_mean]
  rfl

end Binary

section Protocols

def rate (e : Event) (x : Bool) := right.prob (e.test x)

theorem rows :
    (rate .dnssec false,rate .dnssec true) = (1,1/4) ∧
    (rate .tls13 false,rate .tls13 true) = (1/4,3/4) ∧
    (rate .quic1 false,rate .quic1 true) = (0,3/4) ∧
    (rate .ikev2 false,rate .ikev2 true) = (3/4,1) ∧
    (rate .ssh false,rate .ssh true) = (1,1) ∧
    (rate .reserve false,rate .reserve true) = (0,3/4) := by decide +kernel

theorem single (e : Event) :
    marginal (4/5) (rate e) = (left.product right).prob (check id id e.test) := by
  cases e <;> decide +kernel

theorem protocol_rates (e : Event) (d : ℕ) :
    (conditional left (localLaws right d)).prob (allPass (localEvents e.test d)) =
        full (4/5) d (rate e) ∧
    (copies left (localLaws right d)).prob (copiesPass (localEvents e.test d)) =
        (left.product right).prob (check id id e.test) ^ d := by
  rw [← single]
  exact binary_rates _ _ _ _ _ _ (fun _ => rfl)

theorem protocol_range (e : Event) {d : ℕ} (pos : 0 < d) (a : ℚ) :
    (∃ P, Paired left (localLaws right d) P ∧
      P.prob (allPass (localEvents e.test d)) = a) ↔
      least (4/5) d (rate e) ≤ a ∧ a ≤ marginal (4/5) (rate e) :=
  binary_range _ _ _ _ _ pos _ (fun _ => rfl) a

/-- With a common DNSKEY rollover state, the lower endpoint stops
falling after two resolvers. Every value up to 2/5 is attainable. -/
theorem dns_range {d : ℕ} (ge : 2 ≤ d) (a : ℚ) :
    (∃ P, Paired left (localLaws right d) P ∧
      P.prob (allPass (localEvents dns d)) = a) ↔ 1/5 ≤ a ∧ a ≤ 2/5 := by
  have hd : (2 : ℚ) ≤ d := by exact_mod_cast ge
  have low : least (4/5) d (rate .dnssec) = 1/5 := by
    simp only [least, marginal]
    rw [show rate .dnssec false = 1 by decide +kernel,
      show rate .dnssec true = 1/4 by decide +kernel,
      max_eq_right (by linarith only),max_eq_left (by linarith only [hd])]
    ring
  have claim := protocol_range .dnssec (show 0 < d by omega) a
  rw [low, show marginal (4/5) (rate .dnssec) = 2/5 by decide +kernel] at claim
  exact claim

theorem dns_ten :
    (conditional left (localLaws right 10)).prob (allPass (localEvents dns 10)) =
      1/5 + 4/5 * (1/4 : ℚ)^10 ∧
    (copies left (localLaws right 10)).prob (copiesPass (localEvents dns 10)) =
      (2/5 : ℚ)^10 := by
  obtain ⟨one,many⟩ := protocol_rates .dnssec 10
  exact ⟨one.trans (by decide +kernel),many.trans (by decide +kernel)⟩

/-- Client 0 offers only SHAKE. Client 1 offers only SHA2. -/
def clients (_ : Bool) (i : Fin 2) : Law Bool :=
  if i = 0 then sample 0 (by decide +kernel) else sample 1 (by decide +kernel)

theorem tls_copies :
    (copies left clients).prob (copiesPass (localEvents tls 2)) = 4/25 := by
  rw [copies_prob,Fin.prod_univ_two]
  decide +kernel

/-- One server cannot use two distinct single-scheme profiles at once,
regardless of dependence between clients with the prescribed pair laws. -/
theorem tls_conflict (P : Law (Bool × (Fin 2 → Bool))) (ok : Paired left clients P) :
    P.prob (allPass (localEvents tls 2)) = 0 := by
  obtain ⟨π,marg,recover⟩ := disintegrate left clients P (by decide) ok
  have none (x : Bool) : (π x).prob (every (localEvents tls 2 x)) = 0 := by
    have h := ((joint_range (clients x) (localEvents tls 2 x) _).mp ⟨_,marg x,rfl⟩).2.2
    refine le_antisymm ?_ ((π x).bounds _).1
    cases x
    · exact (h 1).trans (by decide +kernel)
    · exact (h 0).trans (by decide +kernel)
  rw [recover,attach_prob]
  simp only [allPass,none,mul_zero,sum_const_zero]

end Protocols

section Routing

def transit := sample (99/100) (by decide +kernel)
def privateLaws := localLaws Example.outages

theorem transit_rates (d : ℕ) :
    (conditional transit (privateLaws d)).prob (Transit.event d) = full (99/100) d Transit.rate ∧
    (copies transit (privateLaws d)).prob (copiesPass (localEvents Transit.success d)) =
      (4999497/5000000 : ℚ)^d := by
  rw [Transit.event_eq, show (4999497/5000000 : ℚ) =
    marginal (99/100) Transit.rate by decide +kernel]
  unfold transit privateLaws
  exact binary_rates (99/100) (by decide +kernel) Example.outages
    Transit.success d Transit.rate Transit.probability

theorem transit_range {d : ℕ} (pos : 0 < d) (a : ℚ) :
    (∃ P, Paired transit (privateLaws d) P ∧ P.prob (Transit.event d) = a) ↔
      least (99/100) d Transit.rate ≤ a ∧ a ≤ 4999497/5000000 := by
  rw [Transit.event_eq, show (4999497/5000000 : ℚ) =
    marginal (99/100) Transit.rate by decide +kernel]
  unfold transit privateLaws
  exact binary_range (99/100) (by decide +kernel) Example.outages
    Transit.success d pos Transit.rate Transit.probability a

theorem transit_threshold (d : ℕ) :
    399/400 ≤ (conditional transit (privateLaws d)).prob (Transit.event d) ↔ d ≤ 24 := by
  rw [(transit_rates d).1]
  have down : 0 ≤ Transit.rate false ∧ Transit.rate false ≤ 1 := by decide +kernel
  have up : 0 ≤ Transit.rate true ∧ Transit.rate true ≤ 1 := by decide +kernel
  have mono : Antitone (fun k => full (99/100) k Transit.rate) := by
    intro i j ij
    exact add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one down.1 down.2 ij) (by decide +kernel))
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one up.1 up.2 ij) (by decide +kernel))
  have yes : 399/400 ≤ full (99/100) 24 Transit.rate := by decide +kernel
  have no : full (99/100) 25 Transit.rate < 399/400 := by decide +kernel
  refine ⟨fun h => ?_,fun h => yes.trans (mono h)⟩
  by_contra bad
  exact (not_lt_of_ge h) ((mono (show 25 ≤ d by omega)).trans_lt no)

/-- With the same pair laws, the 99.75% guarantee and the conditional
product first fail at the same count. The probabilities themselves differ. -/
theorem transit_guarantee {d : ℕ} (pos : 0 < d) :
    (∀ P, Paired transit (privateLaws d) P → 399/400 ≤ P.prob (Transit.event d)) ↔
    d ≤ 24 := by
  refine ⟨fun h => (transit_threshold d).mp (h _ (conditional_paired transit (privateLaws d))),?_⟩
  intro hd P paired
  have bound : (d : ℚ) ≤ 24 := by exact_mod_cast hd
  apply le_trans _ ((transit_range pos _).mp ⟨P,paired,rfl⟩).1
  simp only [least,marginal,Transit.rate, Bool.false_eq_true, ↓reduceIte]
  have down := le_max_right (0 : ℚ) (1 - d * (1 - 49992/50000 : ℚ))
  have up := le_max_right (0 : ℚ) (1 - d * (1 - 9999/10000 : ℚ))
  linarith only [bound,down,up]

/-- Perfectly correlated local outcomes can still meet the target at
any positive size. The guarantee quantifies over every permitted law. -/
theorem transit_possible {d : ℕ} (pos : 0 < d) :
    ∃ P, Paired transit (privateLaws d) P ∧ P.prob (Transit.event d) = 4999497/5000000 := by
  apply (transit_range pos _).mpr
  have h := (transit_range pos _).mp ⟨_,conditional_paired transit (privateLaws d),rfl⟩
  exact ⟨h.1.trans h.2,le_rfl⟩

/-- The service-level target of the disjoint example, now with the
same transit signer in all 111,111 primary paths. No independence
between different services is required. -/
def transitTarget (u : Transit.Outcome 111111) :=
  ServiceShare.attains (localEvents Transit.success 111111 u.1) (999/1000) u.2

theorem transit_share (x : ℚ) :
    (∃ P, Paired transit (privateLaws 111111) P ∧ P.prob transitTarget = x) ↔
      72015881/80000000 ≤ x ∧ x ≤ 1 := by
  have law := share_range transit (privateLaws 111111)
    (localEvents Transit.success 111111) (by decide) Transit.rate
    (fun z _ => Transit.probability z) (q := 999/1000) (by decide +kernel) x
  rw [ServiceShare.Example.target_allowance] at law
  unfold transit at law
  rw [sample_mean, sample_mean] at law
  refine law.trans (and_congr ?_ ?_)
  · exact iff_of_eq (congrArg (fun u : ℚ => u ≤ x) (by decide +kernel))
  · exact iff_of_eq (congrArg (fun u : ℚ => x ≤ u) (by decide +kernel))

end Routing

end Paper.Shared
