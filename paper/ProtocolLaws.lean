import Response
import ProtocolEvents
import ReserveEvents
import Availability

/-!
# Instantiating the same coupling theorem for six protocols

The events describe different questions. Each pair of marginal laws
belongs to one experiment only. Equal rates in the examples make the
effect of the truth table visible.
-/

namespace Paper.ProtocolLaws
open Paper.Probability Paper.Response Paper.ProtocolEvents

set_option autoImplicit false

/-- The earlier six-AS candidate result also fits the affine theorem. -/
theorem bgp (μ : Law Order) (ν : Law Outage) (m : ℕ)
    (scope : ∀ Z ∈ ν.states, Z ⊆ Paper.ProbabilityExample.base) :
    Affine μ ν (passes m) onlyFour (live m) (1 - ν.prob loseFour) 1 := by
  intro π joint
  rw [one_mul, availability_identity μ ν scope m joint]

variable {I J : Type} (μ : Law I) (ν : Law J) (E : I → Bool) (F : J → Bool)

def check (T : Table) (z : I × J) := T (E z.1) (F z.2)

/-- Overlap and a low cap must not coincide. -/
theorem dns_law : Affine μ ν E F (check E F dns) 1 (-1) := by
  have h := binary μ ν E F dns
  rw [show offset dns (μ.prob E) (ν.prob F) = 1 by simp [offset, bit, dns_eq],
    show slope dns = -1 by decide +kernel] at h
  exact h

/-- The single server scheme and the single offered scheme must agree. -/
theorem tls_law : Affine μ ν E F (check E F tls) (1 - μ.prob E - ν.prob F) 2 := by
  have h := binary μ ν E F tls
  rw [show offset tls (μ.prob E) (ν.prob F) = 1 - μ.prob E - ν.prob F by
        simp [offset,bit,tls_eq]; ring, show slope tls = 2 by decide +kernel] at h
  exact h

/-- Two key shares and the smaller authentication flight are both required. -/
theorem quic_law : Affine μ ν E F (check E F quic) 0 1 := by
  have h := binary μ ν E F quic
  rw [show offset quic (μ.prob E) (ν.prob F) = 0 by simp [offset,bit,quic_eq],
    show slope quic = 1 by decide +kernel] at h
  exact h

/-- For this ADDKE exchange, bilateral fragmentation or the smaller
request suffices. -/
theorem ike_law : Affine μ ν E F (check E F ike) (μ.prob E + ν.prob F) (-1) := by
  have h := binary μ ν E F ike
  rw [show offset ike (μ.prob E) (ν.prob F) = μ.prob E + ν.prob F by
        simp [offset,bit,ike_eq], show slope ike = -1 by decide +kernel] at h
  exact h

theorem ssh_any : Affine μ ν E F (check E F sshAny) 1 0 := by
  have h := binary μ ν E F sshAny
  rw [show offset sshAny (μ.prob E) (ν.prob F) = 1 by
        simp [offset,bit,sshAny_eq], show slope sshAny = 0 by decide +kernel] at h
  exact h

/-- On these four inputs, the SSH reserve and QUIC feasibility checks
have the same truth table, despite their different meanings. -/
theorem ssh_reserve : Affine μ ν E F (check E F sshReserve) 0 1 := by
  rw [show sshReserve = quic by funext x y; rw [sshReserve_eq,quic_eq]]
  exact quic_law μ ν E F

def Attain (T : Table) (a : ℚ) : Prop :=
  ∃ π, μ.Couples ν π ∧ π.prob (check E F T) = a

/-- All formulas refer to the complete laws, not just the two indicator
distributions. The same results apply to finer sample spaces. -/
theorem protocol_ranges (a : ℚ) :
    let r := μ.prob E
    let s := ν.prob F
    let l := lower r s
    let h := upper r s
    (Attain μ ν E F dns a ↔ 1-h ≤ a ∧ a ≤ 1-l) ∧
    (Attain μ ν E F tls a ↔ 1-r-s+2*l ≤ a ∧ a ≤ 1-r-s+2*h) ∧
    (Attain μ ν E F quic a ↔ l ≤ a ∧ a ≤ h) := by
  have j := (Law.joint_range μ ν E F _).mp ⟨_, Law.product_couples μ ν, rfl⟩
  have valid : lower (μ.prob E) (ν.prob F) ≤ upper (μ.prob E) (ν.prob F) :=
    j.1.trans j.2
  dsimp only
  unfold Attain
  have d := (dns_law μ ν E F).range a
  have t := (tls_law μ ν E F).range a
  have q := (quic_law μ ν E F).range a
  dsimp only at d t q
  rw [d,t,q]
  rw [min_eq_right (by linarith),max_eq_left (by linarith),
    min_eq_left (by linarith),max_eq_right (by linarith),
    min_eq_left (by linarith),max_eq_right (by linarith)]
  simp only [neg_one_mul, ← sub_eq_add_neg, one_mul, zero_add, iff_self, and_self]

theorem product_values :
    let r := μ.prob E
    let s := ν.prob F
    (μ.product ν).prob (check E F dns) = 1 - r*s ∧
    (μ.product ν).prob (check E F tls) = 1 - r - s + 2*r*s ∧
    (μ.product ν).prob (check E F quic) = r*s := by
  dsimp only
  rw [(dns_law μ ν E F).independent, (tls_law μ ν E F).independent,
    (quic_law μ ν E F).independent]
  exact ⟨by ring, by ring, by ring⟩

/-- Synthetic proportions. Different protocols use different input labels. -/
def sample (p : ℚ) (ok : 0 ≤ p ∧ p ≤ 1) : Law Bool where
  states := {false,true}
  mass b := if b then p else 1-p
  nonneg b _ := by cases b <;> simp [ok.1,ok.2]
  total := by simp

def left := sample (4/5) (by decide +kernel)
def right := sample (3/4) (by decide +kernel)

theorem inputs : left.prob id = 4/5 ∧ right.prob id = 3/4 := by decide +kernel

inductive Event where
  | dnssec | tls13 | quic1 | ikev2 | ssh | reserve
  deriving Repr, DecidableEq

def Event.test : Event → Table
  | .dnssec => dns
  | .tls13 => tls
  | .quic1 => quic
  | .ikev2 => ike
  | .ssh => sshAny
  | .reserve => sshReserve

/-- Percentages: minimum, independent, maximum. -/
def Event.row : Event → ℕ × ℕ × ℕ
  | .dnssec => (25,40,45)
  | .tls13 => (55,65,95)
  | .quic1 => (55,60,75)
  | .ikev2 => (80,95,100)
  | .ssh => (100,100,100)
  | .reserve => (55,60,75)

def Report (e : Event) : Prop :=
  let T := e.test
  let v := e.row
  (left.product right).prob (check id id T) = (v.2.1 : ℚ)/100 ∧
    ∀ a, Attain left right id id T a ↔ (v.1 : ℚ)/100 ≤ a ∧ a ≤ (v.2.2 : ℚ)/100

/-- All intermediate rational percentages are attained with the two
input laws held fixed. No lattice spacing on joint probabilities is assumed. -/
theorem example_report (e : Event) : Report e := by
  have law := binary left right id id e.test
  have endpoints :
      let f := fun u => offset e.test (4/5) (3/4) + Response.slope e.test * u
      f (4/5 * (3/4)) = (e.row.2.1 : ℚ)/100 ∧
      min (f (lower (4/5) (3/4))) (f (upper (4/5) (3/4))) = (e.row.1 : ℚ)/100 ∧
      max (f (lower (4/5) (3/4))) (f (upper (4/5) (3/4))) = (e.row.2.2 : ℚ)/100 := by
    cases e <;> decide +kernel
  dsimp only at endpoints
  constructor
  · have ind := law.independent
    rw [inputs.1,inputs.2] at ind
    exact ind.trans endpoints.1
  · intro a
    have h := law.range a
    dsimp only at h
    rw [inputs.1,inputs.2,endpoints.2.1,endpoints.2.2] at h
    exact h

end Paper.ProtocolLaws
