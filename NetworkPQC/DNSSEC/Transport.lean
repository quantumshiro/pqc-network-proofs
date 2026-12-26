module

public import NetworkPQC.DNSSEC.Deployment

@[expose] public section

/-!
# Truncation and the capacity to obtain a complete positive DNSSEC chain

Each exchange has its own effective payload limits. The TCP limit is zero
when the retry cannot complete. Sizes are supplied for the required parts
of one DNS response, excluding optional additional data.
-/

namespace NetworkPQC.DNSSEC.Transport

open Deployment

structure Exchange where
  original : Nat
  extra : Nat
  udp : Nat
  tcp : Nat
  deriving DecidableEq, Repr

def Exchange.size (e : Exchange) (addPQ : Bool) : Nat :=
  e.original + if addPQ then e.extra else 0

def Exchange.arrives (e : Exchange) (addPQ : Bool) : Bool :=
  decide (e.size addPQ ≤ e.udp) || decide (e.size addPQ ≤ e.tcp)

def complete (xs : List Exchange) (addPQ : Bool) : Bool :=
  xs.all fun e => e.arrives addPQ

theorem complete_iff (xs : List Exchange) (addPQ : Bool) :
    complete xs addPQ = true ↔ ∀ e ∈ xs, e.size addPQ ≤ max e.udp e.tcp := by
  simp [complete, Exchange.arrives, le_max_iff]

/-- A chain can be blocked at the parent, child apex, or answer exchange.
The sum of sizes of distinct exchanges is irrelevant to this test. -/
theorem regression_iff (xs : List Exchange) :
    (complete xs false = true ∧ complete xs true = false) ↔
      (∀ e ∈ xs, e.original ≤ max e.udp e.tcp) ∧
      ∃ e ∈ xs, max e.udp e.tcp < e.original + e.extra := by
  rw [← Bool.not_eq_true, complete_iff, complete_iff]
  simp [Exchange.size]

/-- Extra bytes include at least one full ML-DSA-44 signature per
the individual Internet-Draft. This premise need only hold on one reply. -/
theorem needs_tcp {xs : List Exchange} {e : Exchange} (member : e ∈ xs)
    (full : 2420 ≤ e.extra) (budget : e.udp ≤ 1232) (ok : complete xs true = true) :
    e.original + 2420 ≤ e.tcp := by
  have fits := (complete_iff _ _).mp ok e member
  simp only [Exchange.size, ite_true] at fits
  omega

/-- 'traffic' is an external trace of required exchanges for each candidate.
Filtering here precedes both the signer-cut and the joint planning tests. -/
def deliverable (traffic : Query → Response → List Exchange) (d : Demand) : Demand :=
  { d with candidates := d.candidates.filter fun r => complete (traffic d.query r) true }

theorem deliverable_iff (traffic : Query → Response → List Exchange) (d : Demand)
    (site : Site) (v : Validator) (active : Finset Nat) :
    CanServe site v active (deliverable traffic d) ↔
    ∃ r ∈ d.candidates, complete (traffic d.query r) true = true ∧
      v.evidence d.query r .pq = true ∧ sites site r ⊆ active := by
  simp only [CanServe, deliverable, List.mem_filter, replay_iff]
  constructor
  · rintro ⟨r, ⟨member, fits⟩, proof⟩
    exact ⟨r, member, fits, proof⟩
  · rintro ⟨r, member, fits, proof⟩
    exact ⟨r, ⟨member, fits⟩, proof⟩

end NetworkPQC.DNSSEC.Transport
