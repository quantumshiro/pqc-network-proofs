module

public import NetworkPQC.TLS.Handshake
public import Mathlib.Data.List.Induction

@[expose] public section

/-!
# Evidence along a lineage of TLS 1.3 resumptions

Only completed, baseline-valid connections and resumption PSKs from
a prior certificate handshake are in scope. The trust rules below are
explicit hypotheses about a deployment. They describe the evidence a
policy can rely on, not a proof of any cryptographic primitive.
-/

namespace NetworkPQC.TLS.Resumption

/-- The server's actual selection. A PSK can be used with no new share. -/
inductive Mode where
  | psk
  | share (group : Group)
  deriving DecidableEq, Repr

def Mode.fresh : Mode → Bool
  | .psk => false
  | .share g => decide (g = .hybrid)

/-- Evidence available to the next connection in one ticket lineage.
Key material and authentication of the intended peer are distinct. -/
structure Evidence where
  key : Bool
  peer : Bool
  deriving DecidableEq, Repr

def initial (x : Profile) : Evidence := ⟨x.hybrid, x.pqAuth⟩
def Evidence.backed (e : Evidence) : Bool := e.key && e.peer

/-- PSK authentication has no new server CertificateVerify. To infer
the peer identity from a PSK we require *both* prior guarantees. -/
def Evidence.next (e : Evidence) (m : Mode) : Evidence :=
  ⟨e.key || m.fresh, e.backed⟩

def after (x : Profile) (ms : List Mode) : Evidence :=
  ms.foldl Evidence.next (initial x)

theorem after_snoc (x : Profile) (ms : List Mode) (m : Mode) :
    after x (ms ++ [m]) = (after x ms).next m := by
  simp [after]

theorem Evidence.next_backed (e : Evidence) (m : Mode) :
    (e.next m).backed = e.backed := by
  cases e with
  | mk k a => cases k <;> simp [Evidence.next, Evidence.backed]

theorem backed_iff (x : Profile) (ms : List Mode) :
    (after x ms).backed = true ↔ x.Protected := by
  induction ms using List.reverseRecOn with
  | nil => simp [after, initial, Evidence.backed, Profile.protected_iff]
  | append_singleton ms m ih => rw [after_snoc, Evidence.next_backed, ih]

theorem key_iff (x : Profile) (ms : List Mode) :
    (after x ms).key = true ↔ x.Confidential ∨ ∃ m ∈ ms, m.fresh = true := by
  induction ms using List.reverseRecOn with
  | nil => simp [after, initial, Profile.confidential_iff]
  | append_singleton ms m ih =>
    rw [after_snoc, Evidence.next, Bool.or_eq_true, ih]
    simp [or_assoc]

theorem peer_iff (x : Profile) (ms : List Mode) (m : Mode) :
    (after x (ms ++ [m])).peer = true ↔ x.Protected := by
  rw [after_snoc]
  exact backed_iff _ _

/-- Independent semantic judgements on histories. The key claim concerns
secrecy against a passive observer for completed honest connections. -/
structure Claims where
  secret : List Mode → Prop
  peer : List Mode → Prop

/-- The key schedule and storage have to preserve key secrecy through
resumption. A fresh PQ/T share can independently supply passive secrecy.
The PSK authenticates the intended peer only under the previous key and
peer claims and baseline security conditions including PSK binding. -/
structure Claims.Sound (c : Claims) (x : Profile) : Prop where
  fullKey : x.Confidential → c.secret []
  fullPeer : x.Authenticated → c.peer []
  derive : ∀ ms m, c.secret ms → c.secret (ms ++ [m])
  establish : ∀ ms m, m.fresh = true → c.secret (ms ++ [m])
  authenticate : ∀ ms m, c.secret ms → c.peer ms → c.peer (ms ++ [m])

theorem sound {c : Claims} {x : Profile} (h : c.Sound x) (ms : List Mode) :
    ((after x ms).key = true → c.secret ms) ∧
      ((after x ms).peer = true → c.peer ms) := by
  induction ms using List.reverseRecOn with
  | nil =>
    exact ⟨fun ok => h.fullKey (x.confidential_iff.mpr ok),
      fun ok => h.fullPeer (x.authenticated_iff.mpr ok)⟩
  | append_singleton ms m ih =>
    rw [after_snoc]
    constructor
    · intro key
      rcases Bool.or_eq_true_iff.mp key with old | new
      · exact h.derive ms m (ih.1 old)
      · exact h.establish ms m new
    · intro peer
      obtain ⟨key,auth⟩ := Bool.and_eq_true_iff.mp peer
      exact h.authenticate ms m (ih.1 key) (ih.2 auth)

/-- Sharpness is relative to these trust rules. An unconstrained
deployment may supply other evidence (e.g. a separate authentication). -/
def minimal (x : Profile) : Claims :=
  ⟨fun ms => (after x ms).key = true, fun ms => (after x ms).peer = true⟩

theorem minimal_sound (x : Profile) : (minimal x).Sound x where
  fullKey h := x.confidential_iff.mp h
  fullPeer h := x.authenticated_iff.mp h
  derive ms m old := by
    simp only [minimal, after_snoc, Evidence.next, Bool.or_eq_true] at *
    exact Or.inl old
  establish ms m new := by simp [minimal, after_snoc, Evidence.next, new]
  authenticate ms m k a := by
    simp only [minimal, after_snoc, Evidence.next, Evidence.backed, Bool.and_eq_true] at *
    exact ⟨k,a⟩

/-- All sound interpretations entail both assurances at the end exactly
when the certificate handshake gave both. This applies even if *every*
subsequent resumption selected a fresh hybrid group. -/
theorem joint_iff (x : Profile) (ms : List Mode) :
    (∀ c : Claims, c.Sound x → c.secret ms ∧ c.peer ms) ↔ x.Protected := by
  rw [← backed_iff x ms, Evidence.backed, Bool.and_eq_true]
  constructor
  · exact fun h => h _ (minimal_sound x)
  · exact fun ⟨k,a⟩ _ h => ⟨(sound h ms).1 k, (sound h ms).2 a⟩

theorem root_run_iff (c : Client) (s : List Profile) (x : Profile) (ms : List Mode) :
    c.run strict s = some x ↔ c.run optional s = some x ∧
      ∀ claims : Claims, claims.Sound x → claims.secret ms ∧ claims.peer ms := by
  rw [joint_iff, Client.strict_run_iff]

end NetworkPQC.TLS.Resumption
