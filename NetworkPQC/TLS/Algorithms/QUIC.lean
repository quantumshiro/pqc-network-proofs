module

public import NetworkPQC.TLS.Algorithms.Selection
public import NetworkPQC.QUIC.Algorithms.Profiles

@[expose] public section

/-!
# Charging the complete TLS authentication messages to QUIC

Framing.handshakeOther here excludes both entire authentication
messages. Add DER and handshake overhead exactly once, then pass the
raw key and signature lengths to the existing QUIC flight calculation.
QUIC carries handshake bytes directly, without TLS record headers.
-/

namespace NetworkPQC.TLS.Algorithms.Bridge

open NetworkPQC.QUIC.Algorithms

variable (c : Chain) (a : Auth) (f : Framing) (d : Layout)
  (o : Offer) (gs : List Hybrid) (g : Hybrid)

/-- Check the complete sequence of identities before reusing Auth.bytes.
No restriction is imposed on the other fields of individual certificates. -/
def Represents : Prop :=
  c.anchor = .pq a.anchor ∧ c.middle.map Subject.scheme = a.intermediates.map Scheme.pq ∧
    c.leaf.scheme = .pq a.leaf

instance : Decidable (Represents c a) := by unfold Represents; infer_instance

theorem raw_eq (h : Represents c a) : c.rawBytes = a.bytes := by
  rw [Chain.raw_exact,h.1,h.2.2]
  have same := congrArg (List.map (fun x : Scheme => x.key + x.signature)) h.2.1
  simp only [List.map_map, Function.comp_def] at same
  rw [same]
  rfl

theorem profile_eq (h : Represents c a) : c.profile .hybrid = a.profile := by
  simp only [Chain.profile,Chain.signers,h.1,h.2.1,h.2.2,List.map_cons,List.map_map,
    Function.comp_def,Scheme.lane,Auth.profile,List.map_const',List.replicate_succ]

def framed : Framing := {f with handshakeOther := f.handshakeOther + c.overhead}

theorem billed (h : Represents c a) :
    ((framed c f).offered gs g).addAuth a.bytes = (f.offered gs g).addAuth c.authBytes := by
  rw [c.decomposition,raw_eq c a h]
  simp [framed,Framing.offered,Exchange.addAuth,Nat.add_assoc]

theorem fits_iff (h : Represents c a) :
    (((framed c f).offered gs g).addAuth a.bytes).fits d = true ↔
      ∃ budget, (f.offered gs g).authBudget d = some budget ∧ c.authBytes ≤ budget := by
  rw [billed c a f gs g h,Exchange.auth_iff]

/-- If handshakeOther excludes both authentication messages, charging
only the raw fields gives a false positive exactly in this interval.
This compares packet budgets alone, independently of certificate validity. -/
theorem omitted_overhead_iff (h : Represents c a) :
    (((f.offered gs g).addAuth a.bytes).fits d = true ∧
      (((framed c f).offered gs g).addAuth a.bytes).fits d = false) ↔
      ∃ budget, (f.offered gs g).authBudget d = some budget ∧
        a.bytes ≤ budget ∧ budget < c.authBytes := by
  rw [← Bool.not_eq_true,Exchange.auth_iff,fits_iff c a f d gs g h]
  cases hb : (f.offered gs g).authBudget d <;> simp

/-- Also respect a separate bound on total outstanding datagram bytes. -/
theorem capped_iff (h : Represents c a) (window : ℕ) :
    let x := ((framed c f).offered gs g).addAuth a.bytes
    (x.fits d = true ∧ (x.response d).sum ≤ window) ↔
      ∃ budget, (f.offered gs g).cappedBudget d window = some budget ∧ c.authBytes ≤ budget := by
  dsimp only
  rw [billed c a f gs g h,Exchange.capped_iff]

def attempt : Option Profile :=
  if Represents c a ∧ o.schemes c = true ∧ c.valid = true then
    (framed c f).attempt d o.client gs g a
  else none

/-- The QUIC packetization test and the TLS certificate test agree on
the same budget. The antecedent of the underlying QUIC attempt excludes
a retry for missing group shares. -/
theorem attempt_iff :
    attempt c a f d o gs g = some a.profile ↔
      Represents c a ∧ gs.Nodup ∧ g ∈ gs ∧ Group.hybrid ∈ o.client.shares ∧
        ∃ budget, (f.offered gs g).authBudget d = some budget ∧
          o.attempt c .hybrid strict budget = some a.profile := by
  constructor
  · intro got
    unfold attempt at got
    split at got
    · rename_i checks
      rw [Framing.attempt_iff,← Exchange.auth_iff,fits_iff c a f d gs g checks.1] at got
      obtain ⟨unique,mem,share,run,budget,b,le⟩ := got
      refine ⟨checks.1,unique,mem,share,budget,b,?_⟩
      rw [← profile_eq c a checks.1, Offer.strict_iff, profile_eq c a checks.1]
      exact ⟨checks.2.1,c.valid_iff.mp checks.2.2,le,run,a.profile_protected⟩
    · contradiction
  · rintro ⟨links,unique,mem,share,budget,b,run⟩
    rw [← profile_eq c a links,Offer.strict_iff,profile_eq c a links] at run
    have valid : Represents c a ∧ o.schemes c = true ∧ c.valid = true :=
      ⟨links,run.1,c.valid_iff.mpr run.2.1⟩
    rw [attempt,ite_eq_left valid,Framing.attempt_iff,← Exchange.auth_iff,fits_iff c a f d gs g links]
    exact ⟨unique,mem,share,run.2.2.2.1,budget,b,run.2.2.1⟩

end NetworkPQC.TLS.Algorithms.Bridge
