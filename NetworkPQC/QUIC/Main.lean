module

public import NetworkPQC.QUIC.Budget
public import NetworkPQC.TLS.Handshake
public import Mathlib.Algebra.BigOperators.Group.List.Basic

@[expose] public section

/-!
# Can a protected TLS server flight be sent before address validation?

Sizes are whole UDP payloads, including packet overhead and retransmissions.
The client and server flight sizes are inputs. Additional QUIC packet and
congestion-control constraints are outside this decision procedure.
-/

namespace NetworkPQC.QUIC

/-- One path, a known amount received, then a batch of transmissions
with no intervening validation or input. -/
def outgoing (sizes : List ℕ) : List (Event Unit) :=
  sizes.map fun b => ⟨(),.transmit b⟩

def flight (received : ℕ) (sizes : List ℕ) : List (Event Unit) :=
  ⟨(),.receive received⟩ :: outgoing sizes

theorem outgoing_demand (sizes : List ℕ) :
    demand () (outgoing sizes) = sizes.sum := by
  induction sizes with
  | nil => rfl
  | cons b bs ih => simp [outgoing, demand, Action.need] at ih ⊢; exact ih

/-- Fragmentation does not change the answer when total UDP payload
is unchanged. Actual packet boundaries can change padding and overhead. -/
theorem flight_iff (received : ℕ) (sizes : List ℕ) :
    check start (flight received sizes) = true ↔ sizes.sum ≤ 3*received := by
  rw [check_iff start_safe, budget_iff start_safe]
  have all (f : Unit → Prop) : (∀ p, f p) ↔ f () := ⟨fun h => h (),fun h _ => h⟩
  rw [all]
  simp [flight, demand, Action.need, outgoing_demand, start, fresh, Account.Covers,
    Nat.sub_eq_zero_iff_le]

theorem minimum_extra (received : ℕ) (sizes : List ℕ) (b : ℕ) :
    check start (flight (received+b) sizes) = true ↔
      extra ⟨received,0,false⟩ sizes.sum ≤ b := by
  rw [flight_iff, extra_iff]
  simp [Account.Covers, Action.apply]

/-- If an old schedule fits, migration blocks this flight exactly when
the response growth exceeds the original headroom plus the new credit. -/
theorem regression_iff {rx added : ℕ} {old new : List ℕ}
    (ok : check start (flight rx old) = true) (grow : old.sum ≤ new.sum) :
    check start (flight (rx+added) new) = false ↔
      3*rx - old.sum + 3*added < new.sum - old.sum := by
  rw [flight_iff] at ok
  rw [← Bool.not_eq_true, flight_iff]
  omega

/-- Retransmissions cost credit even when the first flight was lost.
All retransmissions here occur before further input or validation. -/
theorem retransmit_iff (rx : ℕ) (first repeated : List ℕ) :
    check start (flight rx (first ++ repeated)) = true ↔
      first.sum + repeated.sum ≤ 3*rx := by
  rw [flight_iff,List.sum_append]

/-- A projected TLS negotiation and this particular server-flight
constraint must both succeed. This is not a test of handshake completion. -/
def offer (c : TLS.Client) (s : List TLS.Profile) (rx : ℕ)
    (sizes : TLS.Profile → List ℕ) : Option TLS.Profile :=
  (c.run TLS.strict s).filter fun x => check start (flight rx (sizes x))

theorem offer_iff (c : TLS.Client) (s : List TLS.Profile) (rx : ℕ)
    (sizes : TLS.Profile → List ℕ) (x : TLS.Profile) :
    offer c s rx sizes = some x ↔ c.run TLS.optional s = some x ∧
      x.Protected ∧ (sizes x).sum ≤ 3*rx := by
  rw [offer, Option.filter_eq_some_iff, TLS.Client.strict_run_iff, flight_iff, and_assoc]

/-- Plan the input budget before a still unknown server preference
ordering. Every compatible first choice has to work. -/
theorem all_orders_iff (c : TLS.Client) (s : List TLS.Profile) (rx : ℕ)
    (sizes : TLS.Profile → List ℕ) :
    (∀ order, s.Perm order → (offer c order rx sizes).isSome = true) ↔
      (∃ x ∈ s, c.compatible x = true) ∧ ∀ x ∈ s, c.compatible x = true →
        c.timely x = true ∧ x.Protected ∧ (sizes x).sum ≤ 3*rx := by
  constructor
  · intro ok
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp (ok s (.refl _))
    have optional := ((offer_iff ..).mp hx).1
    exact ⟨⟨x,List.mem_of_find?_eq_some (Option.filter_eq_some_iff.mp optional).1,
      ((c.run_iff _ _ _).mp optional).1.1⟩, by
        intro y mem hy
        obtain ⟨a,b,rfl⟩ := List.append_of_mem mem
        obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp (ok (y :: a ++ b) List.perm_middle)
        obtain ⟨chosen,safe,fits⟩ := (offer_iff ..).mp hz
        have eq := (Option.filter_eq_some_iff.mp chosen).1
        have yz : y = z := by simpa [List.find?,hy] using eq
        subst z
        exact ⟨((c.run_iff _ _ _).mp chosen).2.1,safe,fits⟩⟩
  · rintro ⟨existsOne,each⟩ order perm
    have every := (c.all_orders_iff TLS.optional s).mpr ⟨existsOne,by
      intro x hx hc
      obtain ⟨timely,safe,_⟩ := each x hx hc
      exact ⟨timely,by simp [TLS.optional, TLS.Policy.accepts],safe⟩⟩
    obtain ⟨x,chosen,safe⟩ := every order perm
    have found := (Option.filter_eq_some_iff.mp chosen).1
    have mem := perm.mem_iff.mpr (List.mem_of_find?_eq_some found)
    exact Option.isSome_iff_exists.mpr ⟨x,(offer_iff ..).mpr
      ⟨chosen,safe,(each x mem ((c.run_iff _ _ _).mp chosen).1.1).2.2⟩⟩

end NetworkPQC.QUIC
