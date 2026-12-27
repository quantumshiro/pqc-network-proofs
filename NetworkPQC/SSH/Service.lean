module

public import NetworkPQC.SSH.Upgrade
public import NetworkPQC.SSH.Rekey

@[expose] public section

/-!
# From SSH algorithm coverage to authenticated service

Algorithm compatibility is necessary for service. Sufficiency requires
the matching peers to actually complete the exchange, with a trusted host
key and a valid transport signature. The latter premise is explicit.
-/

namespace NetworkPQC.SSH.Fleet

def Bound (a b : Offer) (r : Receipt) : Prop :=
  r.exchange.client = a.restricted hardened ∧ r.exchange.server = b

/-- Provisioning obligation for the selected suite. There is no
assumption of successful selection or of the desired security facts. -/
def Provisioned (v : Verifier) (peer : Peer) (a b : Offer) : Prop :=
  ∀ x, (a.restricted hardened).choose b = some x →
    ∃ r : Receipt, Bound a b r ∧ r.exchange.suite = x ∧
      v.completed r.exchange = true ∧ v.trusted peer x.host r.exchange.hostKey = true ∧
      v.verify x.host r.exchange.hostKey (v.digest r.exchange) r.signature = true

/-- A connection has a witnessed safe initial exchange. All subsequent
successful strict rekey prefixes retain independent guarantees for both
directions, including prefixes with just one NEWKEYS message. -/
def Service (v : Verifier) (w : World) (peer : Peer) (a b : Offer) : Prop :=
  ∃ r : Receipt, Bound a b r ∧ accept v peer hardened r = true ∧
    ∀ es, Throughout (Safe w peer) v peer hardened (initial v r) es

variable {v : Verifier} {w : World} {peer : Peer} {a b : Offer}

theorem service_requires (h : Service v w peer a b) : canMatch a b = true := by
  obtain ⟨r,⟨left,right⟩,ok,_⟩ := h
  have chosen := (accept_iff.mp ok).1
  rw [left,right] at chosen
  exact Option.isSome_iff_exists.mpr ⟨_,chosen⟩

theorem service_iff (sound : Sound v w) (ready : Provisioned v peer a b) :
    Service v w peer a b ↔ canMatch a b = true := by
  refine ⟨service_requires,?_⟩
  intro h
  obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨r,bound,rfl,done,pinned,auth⟩ := ready x hx
  have safe := (Offer.restricted_iff.mp (Offer.selected hx).1).2
  have ok : accept v peer hardened r = true := accept_iff.mpr
    ⟨by rw [bound.1,bound.2]; exact hx,done,pinned,auth,safe⟩
  have initialOK := safe_of_hardened sound ok
  exact ⟨r,bound,ok,fun _ =>
    (throughout_iff (fun _ passed => safe_of_hardened sound passed) (by trivial)).mpr
      ⟨initialOK,initialOK⟩⟩

variable {C S : Type} [DecidableEq C] [DecidableEq S]
    {U X : Finset C} {V Y : Finset S} {c : C → Offer} {s : S → Offer}
    {client : C → Verifier} {name : S → Peer}

/-- The server name for each requested role and the client's verifier
remain fixed. Provisioning is checked on original and extended offers. -/
def Prepared (U : Finset C) (V : Finset S) (c : C → Offer) (s : S → Offer)
    (client : C → Verifier) (name : S → Peer) (w : World) : Prop :=
  ∀ i ∈ U, Sound (client i) w ∧
    ∀ j ∈ V, ∀ left ∈ [c i,extend (c i)], ∀ right ∈ [s j,extend (s j)],
      Provisioned (client i) (name j) left right

def Covered (U : Finset C) (V : Finset S) (c : C → Offer) (s : S → Offer)
    (client : C → Verifier) (name : S → Peer) (w : World) (X : Finset C) (Y : Finset S) : Prop :=
  ∀ i ∈ U, ∀ j ∈ V, Service (client i) w (name j) (update c X i) (update s Y j)

theorem covered_iff (prep : Prepared U V c s client name w) :
    Covered U V c s client name w X Y ↔ Mesh U V c s X Y := by
  unfold Covered Mesh
  refine forall_congr' fun i => forall_congr' fun hi => forall_congr' fun j =>
    forall_congr' fun hj => ?_
  obtain ⟨sound,ready⟩ := prep i hi
  apply service_iff sound
  exact ready j hj _ (by unfold update; split <;> simp) _ (by unfold update; split <;> simp)

theorem minimum_service_iff {k : ℕ} (hc : ∀ i ∈ U, kind (c i) ≠ .unavailable)
    (hs : ∀ j ∈ V, kind (s j) ≠ .unavailable)
    (prep : Prepared U V c s client name w) :
    (∃ X ⊆ singles U c, ∃ Y ⊆ singles V s, X.card + Y.card ≤ k ∧
      Covered U V c s client name w X Y) ↔ cost U V c s ≤ k := by
  simp only [covered_iff prep]
  exact minimum_added_iff hc hs

theorem arbitrary_service_iff {k : ℕ} (hc : ∀ i ∈ U, kind (c i) ≠ .unavailable)
    (hs : ∀ j ∈ V, kind (s j) ≠ .unavailable)
    (prep : Prepared U V c s client name w)
    (budget : k ≤ (singles U c).card + (singles V s).card) :
    (∀ X ⊆ singles U c, ∀ Y ⊆ singles V s, k ≤ X.card + Y.card →
      Covered U V c s client name w X Y) ↔
    (∀ i ∈ U, ∀ j ∈ V, canMatch (c i) (s j) = true) ∨
      (singles U c).card + (singles V s).card ≤ k + 1 := by
  simp only [covered_iff prep]
  exact arbitrary_added_iff hc hs budget

end NetworkPQC.SSH.Fleet
