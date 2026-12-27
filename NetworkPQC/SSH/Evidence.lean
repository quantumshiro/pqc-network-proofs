module

public import NetworkPQC.SSH.Negotiation

@[expose] public section

/-!
# Successful SSH transport exchanges and their evidence

Each natural number denotes a stable abstract identity, not a byte
encoding. The reconstructed transcript is local. In particular the
client and server proposals are the two actual KEXINIT payloads projected
to algorithm lists, and 'context' stands for the remaining hash inputs.
An external validator is responsible for key possession, exchange checks,
canonical parsing, transcript binding and the name-to-key trust decision.
-/

namespace NetworkPQC.SSH

abbrev Peer := Nat

structure Transcript where
  client : Offer
  server : Offer
  suite : Suite
  hostKey : Nat
  context : Nat
  deriving DecidableEq, Repr

structure Receipt where
  exchange : Transcript
  signature : Nat
  deriving DecidableEq, Repr

structure Verifier where
  completed : Transcript → Bool
  trusted : Peer → Host → Nat → Bool
  digest : Transcript → Nat
  verify : Host → Nat → Nat → Nat → Bool

def accept (v : Verifier) (peer : Peer) (p : Policy) (r : Receipt) : Bool :=
  let x := r.exchange
  decide (x.client.choose x.server = some x.suite) &&
    v.completed x && v.trusted peer x.suite.host x.hostKey &&
    v.verify x.suite.host x.hostKey (v.digest x) r.signature && p.allows x.suite

/-- Honest peer, correct host key and protected session material are
external facts. No trust follows from the method label alone. -/
structure World where
  owns : Peer → Host → Nat → Prop
  endorsed : Peer → Transcript → Prop
  secret : Peer → Transcript → Prop

def Safe (w : World) (peer : Peer) (r : Receipt) : Prop :=
  w.owns peer r.exchange.suite.host r.exchange.hostKey ∧
    w.endorsed peer r.exchange ∧ w.secret peer r.exchange

structure Sound (v : Verifier) (w : World) : Prop where
  pin : ∀ i h k, v.trusted i h k = true → w.owns i h k
  auth : ∀ i x s, w.owns i x.suite.host x.hostKey → x.suite.host.composite = true →
    v.verify x.suite.host x.hostKey (v.digest x) s = true → w.endorsed i x
  key : ∀ i x, w.endorsed i x → x.suite.kex.hybrid = true →
    v.completed x = true → w.secret i x

variable {v : Verifier} {peer : Peer} {p : Policy} {r : Receipt} {w : World}

theorem accept_iff :
    accept v peer p r = true ↔
      r.exchange.client.choose r.exchange.server = some r.exchange.suite ∧
      v.completed r.exchange = true ∧
      v.trusted peer r.exchange.suite.host r.exchange.hostKey = true ∧
      v.verify r.exchange.suite.host r.exchange.hostKey (v.digest r.exchange) r.signature = true ∧
      p.allows r.exchange.suite = true := by
  simp [accept,and_assoc]

theorem tightening_iff :
    accept v peer hardened r = true ↔
    accept v peer permissive r = true ∧ r.exchange.suite.kex.hybrid = true ∧
      r.exchange.suite.host.composite = true := by
  simp only [accept_iff,hardened_iff]
  have h : permissive.allows r.exchange.suite = true := by
    simp [permissive,Policy.allows,Policy.keyOK,Policy.hostOK]
  simp [h,and_assoc]

theorem safe_of_hardened (sound : Sound v w) (ok : accept v peer hardened r = true) :
    Safe w peer r := by
  obtain ⟨_,done,bound,verified,good⟩ := accept_iff.mp ok
  obtain ⟨key,host⟩ := (hardened_iff _).mp good
  have owns := sound.pin _ _ _ bound
  have endorsed := sound.auth _ r.exchange _ owns host verified
  exact ⟨owns,endorsed,sound.key _ _ endorsed key done⟩

/-- Proposals can omit software-supported methods. Observations of use
refer to accepted exchanges, not to checking a signature in isolation. -/
def Within (ad inventory : Offer) : Prop :=
  (∀ k ∈ ad.exchanges, k ∈ inventory.exchanges) ∧
  (∀ h ∈ ad.hosts, h ∈ inventory.hosts)

def Used (v : Verifier) (peer : Peer) (p : Policy) (log : List Receipt) (x : Suite) : Prop :=
  ∃ r ∈ log, accept v peer p r = true ∧ r.exchange.suite = x

theorem used_requires_support {client server : Offer} {log : List Receipt} {x : Suite}
    (inv : ∀ r ∈ log, Within r.exchange.client client ∧ Within r.exchange.server server)
    (used : Used v peer p log x) :
    client.advertises x ∧ server.advertises x ∧ p.allows x = true := by
  obtain ⟨r,hr,ok,rfl⟩ := used
  obtain ⟨⟨ck,ch⟩,sk,sh⟩ := inv r hr
  obtain ⟨chosen,_,_,_,pass⟩ := accept_iff.mp ok
  obtain ⟨⟨k,h⟩,k',h'⟩ := Offer.selected chosen
  exact ⟨⟨ck _ k,ch _ h⟩,⟨sk _ k',sh _ h'⟩,pass⟩

end NetworkPQC.SSH
