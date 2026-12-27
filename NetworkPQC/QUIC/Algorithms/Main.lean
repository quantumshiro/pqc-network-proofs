module

public import NetworkPQC.QUIC.Algorithms.Profiles

@[expose] public section

/-!
# Synthetic KEM and certificate comparisons

All examples reserve 64 bytes for QUIC framing per UDP payload. The
uncompressed TLS byte counts outside the variable fields are synthetic.
Only the three Hybrid constructors participate in TLS selection.
-/

namespace NetworkPQC.QUIC.Algorithms.Examples

open PQC Hybrid

def path : Layout := ⟨1286,64,by decide,by decide⟩
def small : Layout := ⟨1136,64,by decide,by decide⟩
def other : Framing := ⟨280,98,650⟩
def client : TLS.Client := ⟨[.hybrid],[.hybrid],[.pq],none,false⟩

def base (g : Hybrid) := other.single g.shares
def model (g : HQC) := other.single (g.hypothetical 32)

def signed (x : Exchange) (s : Sig) := x.addAuth (Auth.direct s).bytes

/-- Client UDP bytes, server Initial UDP bytes, raw authentication
budget and minimum additional received bytes for a direct ML-DSA-44 case. -/
def row (x : Exchange) :=
  (x.received path, path.wire 1200 x.server, x.authBudget path,
    (signed x .ml44).shortfall path)

def standardized := Hybrid.all.map fun g => row (base g)
def hypothetical := HQC.all.map fun g => row (model g)

theorem comparison :
    standardized = [(2550,1290,some 5390,276),(2550,1323,some 5357,287),
      (2550,2550,some 4194,696)] ∧
    hypothetical = [(2691,5250,some 1981,1455),(5250,10650,some 4194,696),
      (7950,16050,some 6766,0)] := by decide +kernel

theorem certificate_sizes :
    ([Sig.ml44,.ml65,.ml87,.slh .sha2 .s128,.fn512,.fn1024].map fun s =>
      (Auth.direct s).bytes) = [6152,8570,11846,15744,2229,4353] ∧
    (Auth.mk .ml44 [.ml44] .ml44).bytes = 9884 := by decide +kernel

/-- The same received amount covers all three client shares. Replacing the
first share by a longer one only increases the credit above 2132 bytes. -/
theorem gain_threshold (g : Shares) :
    (base x25519MLKEM768).received path < (other.single g).received path ↔
      2132 < g.client := by
  have limit : path.room 1200 ((base x25519MLKEM768).received path) = 2422 := by decide
  rw [Exchange.received,Exchange.received,path.grows_iff path.minimum]
  change path.room 1200 ((base x25519MLKEM768).received path) <
    280 + 10 + g.client ↔ 2132 < g.client
  rw [limit]
  omega

theorem at_floor :
    (Hybrid.all.map fun g => ((base g).received small,small.wire 1200 (base g).server,
      (base g).authBudget small)) =
      [(2400,2400,some 3894),(2400,2400,some 3894),(2400,2400,some 3894)] := by decide +kernel

/-- The smallest increase to the TLS stream differs from the required
increase in credited UDP bytes because of the Initial datagram floor. -/
theorem padding_threshold (n : ℕ) :
    let x := signed (base x25519MLKEM768) .ml44
    x.shortfall path = 276 ∧ x.minimumClient path = 2573 ∧
      (({x with client := x.client + n} : Exchange).fits path = true ↔ 1067 ≤ n) := by
  intro x
  rw [Exchange.extra_client_iff]
  have h : x.minimumClient path - x.client = 1067 := by unfold x; decide
  rw [h]
  exact ⟨by unfold x; decide,by unfold x; decide,Iff.rfl⟩

/-- A larger server share consumes more allowance, even though a larger
client share still fits into the padding on the same two datagrams. -/
theorem size_regression :
    (signed (base x25519MLKEM768) .fn1024).fits path = true ∧
    (signed (base secP384r1MLKEM1024) .fn1024).fits path = false ∧
    (signed (base secP384r1MLKEM1024) .fn1024).shortfall path = 53 ∧
    fitting (base x25519MLKEM768) path = [.fn512,.fn1024] ∧
    fitting (base secP384r1MLKEM1024) path = [.fn512] := by decide +kernel

/-- A second share in the same ClientHello can change the amplification
decision, even though the negotiated group and certificate are identical. -/
def two := [x25519MLKEM768,secP256r1MLKEM768]
def wide := [x25519MLKEM768,secP384r1MLKEM1024]

theorem extra_share :
    let a := Auth.direct .ml44
    other.attempt path client [x25519MLKEM768] x25519MLKEM768 a = none ∧
    other.attempt path client two x25519MLKEM768 a = some a.profile ∧
    other.attempt path client two secP384r1MLKEM1024 a = none ∧
    other.attempt path client (x25519MLKEM768 :: two) x25519MLKEM768 a = none ∧
    (other.offered two x25519MLKEM768).received path = 3900 ∧
    (other.offered two x25519MLKEM768).authBudget path = some 9248 := by decide +kernel

/-- Equal numbers of offered shares and equal UDP credit do not ensure
the same answer under an unknown server choice. -/
theorem choice_matters :
    let a := Auth.direct .ml65
    (other.offered two x25519MLKEM768).received path =
      (other.offered wide x25519MLKEM768).received path ∧
    (∀ g ∈ two, other.attempt path client two g a = some a.profile) ∧
    other.attempt path client wide x25519MLKEM768 a = some a.profile ∧
    other.attempt path client wide secP384r1MLKEM1024 a = none := by decide +kernel

/-- Same packet counts, variable fragmentation and padding. One share
fails even in the best case. Two cover ML-DSA-44 in the worst case.
For ML-DSA-65 the fixed policy passes but some other layouts fail. -/
theorem distribution :
    let x := other.offered two x25519MLKEM768
    ¬(signed (base x25519MLKEM768) .ml44).Possible path ∧
    (signed x .ml44).Guaranteed path ∧
    (signed x .ml65).fits path = true ∧ ¬(signed x .ml65).Guaranteed path ∧
    (signed (model .hqc5) .ml44).fits path = true ∧
    ¬(signed (model .hqc5) .ml44).Guaranteed path := by
  simp only [Exchange.possible_iff,Exchange.guaranteed_iff]
  decide +kernel

/-- The amplification test alone accepts these flights. The additional
window test excludes them. For the last experiment even ServerHello
alone occupies more than the window. -/
theorem window_limits :
    let x := other.offered Hybrid.all x25519MLKEM768
    let y := model .hqc5
    path.initialWindow = 13500 ∧
    (signed x .ml87).fits path = true ∧
    x.authBudget path = some 13106 ∧
    x.cappedBudget path path.initialWindow = some 10924 ∧
    ((signed x .ml87).response path).sum = 14426 ∧
    (signed y .ml44).fits path = true ∧
    ((signed y .ml44).response path).sum = 23236 ∧
    path.initialWindow < path.wire 1200 y.server ∧
    y.cappedBudget path path.initialWindow = none := by decide +kernel

end NetworkPQC.QUIC.Algorithms.Examples
