import NetworkPQC.BGP.Binding
import NetworkPQC.BGP.PrimitiveLaws
import NetworkPQC.BGP.Codec
import NetworkPQC.BGP.Risk
import LatticeCrypto.MLDSA.Signature
import LatticeCrypto.MLDSA.Concrete.Instance
import VCVio.Algorithms.Keccak

/-!
# A concrete ML-DSA adapter for the experimental BGP profile

Byte-string public keys and signatures use VCVio's ML-DSA codecs. SHAKE
and verification are pure Lean, with no native oracle. 'alg' additionally
wraps key generation and bounded signing for the VCVio game. Failure of
the bounded signing loop returns the empty string, always rejected.
-/

namespace NetworkPQC.BGP.ML

open Octets MLDSA.Concrete OracleSpec OracleComp ENNReal

def shake : Shake where
  shake128 := VCVio.Algorithms.Keccak.shake128
  shake256 := VCVio.Algorithms.Keccak.shake256

/-- Application-specific domain separation for this research profile.
The wire suite octet is reserved for documentation, never for deployment. -/
def context : MLDSA.ParameterSet → String
  | .MLDSA_44 => "networkPQC/BGPsec/ML-DSA-44/v1"
  | .MLDSA_65 => "networkPQC/BGPsec/ML-DSA-65/v1"
  | .MLDSA_87 => "networkPQC/BGPsec/ML-DSA-87/v1"

variable (a : MLDSA.ParameterSet)

theorem context_fits : (context a).toUTF8.size ≤ 255 := by cases a <;> decide

/-- Pure ML-DSA message representative M' from FIPS 204 Algorithms 2 and 3.
VCVio's concrete hashMessage hashes tr followed by these bytes. -/
def framed (msg : Bytes) : Bytes :=
  let ctx := (context a).toUTF8.toList
  0 :: UInt8.ofNat ctx.length :: (ctx ++ msg)

theorem framed_inj {x y : Bytes} (he : framed a x = framed a y) : x = y := by
  simp [framed] at he
  exact he

abbrev PublicKey := MLDSA.PublicKey a.params (shake.primitives a.params)
abbrev Signature := MLDSA.FIPSSignature a.params (shake.primitives a.params)
abbrev Keys := PublicKey a × MLDSA.SecretKey a.params

def encodeKey (pk : PublicKey a) : Bytes :=
  (pkEncode a.params pk.rho pk.t1).data.toList

def decodeKey (raw : Bytes) : PublicKey a :=
  let (rho, t1) := pkDecode a.params raw.toByteArray
  ⟨rho, t1⟩

def encodeSig (sig : Signature a) : Bytes :=
  (sigEncode a.params sig.cTilde sig.z sig.h).data.toList

def decodeSig (raw : Bytes) : Option (Signature a) := do
  let (t, z, h) ← sigDecode a.params raw.toByteArray
  return ⟨t, z, h⟩

def check (pk msg raw : Bytes) : Bool :=
  decide (raw.length = a.params.signatureBytes) &&
  decide (pk.length = a.params.publicKeyBytes) &&
  match decodeSig a raw with
  | none => false
  | some sig =>
    MLDSA.fipsVerify a.params (shake.primitives a.params) concreteNTTRingOps
      (decodeKey a pk) (framed a msg) sig

/-- The caller may supply a distinct verifier for the classical lane.
The pure PQ instance used for interoperability rejects that lane. -/
def crypto (classical : Bytes → Bytes → Bytes → Bool := fun _ _ _ => false) :
    Crypto Bytes Bytes where
  size _ bs := bs.length
  verify pk msg bs :=
    match msg.lane with
    | .classical => classical pk (Wire.encode msg) bs
    | .pq => check a pk (Wire.encode msg) bs

variable (old : Bytes → Bytes → Bytes → Bool)

theorem pq_compatible (pk : Bytes) (m : Message Bytes) (σ : Bytes)
    (hl : m.lane = .pq) :
    (crypto a old).verify pk m σ = check a pk (Wire.encode m) σ := by
  simp only [crypto, hl]

theorem fixed : Wire.Fixed (crypto a old) .pq a.params.signatureBytes := by
  intro pk m bs hl h
  rw [pq_compatible a old pk m bs hl] at h
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

theorem width_floor : WidthFloor (crypto a old) .pq a.params.signatureBytes := by
  intro pk m bs hl h
  exact Nat.le_of_eq (fixed a old pk m bs hl h).symm

/-- Typed FIPS signing correctness for all three parameter sets and all
seeds, messages and masks. Termination within the fuel budget is explicit. -/
theorem verify_generated (seed : MLDSA.Bytes 32) (input : Bytes)
    (mask : MLDSA.Bytes 64) (fuel : Nat) (sig : Signature a) :
    let pr := shake.primitives a.params
    let keys := MLDSA.keyGenFromSeed a.params pr concreteNTTRingOps seed
    MLDSA.fipsSignLoop a.params pr concreteNTTRingOps keys.2 (pr.expandA keys.1.rho)
        (pr.hashMessage keys.2.tr (framed a input)) mask fuel = some sig →
      MLDSA.fipsVerify a.params pr concreteNTTRingOps keys.1 (framed a input) sig = true := by
  intro pr keys success
  have valid : MLDSA.validKeyPair a.params pr concreteNTTRingOps keys.1 keys.2 = true :=
    (MLDSA.validKeyPair_eq_true_iff _ _ _ _ _).mpr ⟨seed, rfl⟩
  exact MLDSA.fipsSign_fipsVerify_correct _ _ _ _ _ _ _ _ _ valid
    (primitive_laws shake _ (approved a)) success

theorem decode_width (bs : Bytes) (sig : Signature a)
    (ok : decodeSig a bs = some sig) : bs.length = a.params.signatureBytes := by
  apply decoded_sig_size
  unfold decodeSig at ok
  cases he : sigDecode a.params bs.toByteArray with
  | none => rw [he] at ok; contradiction
  | some _ => rfl

private theorem first_key (p : MLDSA.Params) (pr : MLDSA.Primitives p)
    (ntt : MLDSA.NTTRingOps) (seed : MLDSA.Bytes 32) :
    (MLDSA.keyGenFromSeed p pr ntt seed).1 =
      ⟨(pr.expandSeed seed).1, (pr.power2RoundVec (pr.keyVector ntt seed)).1⟩ := by
  rfl

/-- Valid public keys lie in the range where the wire codec is exact. -/
theorem valid_key_round_trip (pk : PublicKey a) (sk : MLDSA.SecretKey a.params)
    (valid : MLDSA.validKeyPair a.params (shake.primitives a.params)
      concreteNTTRingOps pk sk = true) :
    decodeKey a (encodeKey a pk) = pk := by
  obtain ⟨seed, gen⟩ := (MLDSA.validKeyPair_eq_true_iff _ _ _ _ _).mp valid
  let pr := shake.primitives a.params
  let rho := (pr.expandSeed seed).1
  let t := pr.keyVector concreteNTTRingOps seed
  let t1 : Vector Power2High a.params.k := (pr.power2RoundVec t).1
  have hpk : (⟨rho, t1⟩ : PublicKey a) = pk :=
    (first_key a.params pr concreteNTTRingOps seed).symm.trans (congrArg Prod.fst gen)
  rw [← hpk]
  have hr : pkDecode a.params (pkEncode a.params rho t1).data.toList.toByteArray = (rho, t1) :=
    pk_round_trip shake _ _ t
  unfold decodeKey encodeKey
  exact congrArg (fun v => (⟨v.1, v.2⟩ : PublicKey a)) hr

/-- Byte-level consequence of typed correctness. The signature round trip
concerns this particular successful result. Key round trip, primitive laws
and both byte widths are discharged here. -/
theorem verify_success (pk : PublicKey a) (sk : MLDSA.SecretKey a.params)
    (m : Message Bytes) (hl : m.lane = .pq) (sig : Signature a)
    (mask : MLDSA.Bytes 64) (fuel : Nat)
    (valid : MLDSA.validKeyPair a.params (shake.primitives a.params)
      concreteNTTRingOps pk sk = true)
    (success : MLDSA.fipsSignLoop a.params (shake.primitives a.params) concreteNTTRingOps sk
      ((shake.primitives a.params).expandA pk.rho)
      ((shake.primitives a.params).hashMessage sk.tr (framed a (Wire.encode m))) mask fuel =
      some sig)
    (sigRT : decodeSig a (encodeSig a sig) = some sig) :
    (crypto a old).verify (encodeKey a pk) m (encodeSig a sig) = true := by
  have keyRT := valid_key_round_trip a pk sk valid
  have keySize : (encodeKey a pk).length = a.params.publicKeyBytes := encoded_pk_size a _ _
  have sigSize := decode_width a _ _ sigRT
  rw [pq_compatible a old _ _ _ hl, check, sigRT, keyRT]
  simp only [sigSize, keySize, decide_true, Bool.true_and]
  exact MLDSA.fipsSign_fipsVerify_correct _ _ _ _ _ _ _ _ _ valid
    (primitive_laws shake _ (approved a)) success

/-- Concrete single-key game, with bounded signing and an explicit failure
symbol. This defines an advantage; it supplies no hardness estimate. -/
def alg (fuel : Nat) : SignatureAlg ProbComp Bytes Bytes (Keys a) Bytes where
  keygen := do
    let keys ← MLDSA.fipsKeyGen a.params (shake.primitives a.params) concreteNTTRingOps
    return (encodeKey a keys.1, keys)
  sign _ keys msg := do
    let sig ← MLDSA.fipsSign a.params (shake.primitives a.params) concreteNTTRingOps
      keys.1 keys.2 (framed a msg) fuel
    return (sig.map (encodeSig a)).getD []
  verify pk msg σ := pure (check a pk msg σ)

/-- The probability inequality has no free checker, codec or width
parameter left on the PQ side. This is a classical oracle experiment. -/
theorem concrete_bound (fuel : Nat)
    (client : Batch.Client unifSpec Bytes Bytes Bytes (Update Bytes))
    {p : Phase} (hp : p ≠ .legacy) (db : Bytes → Snapshot Bytes)
    (s : Session) (env : Risk.Sample Bytes Bytes Bytes → World Bytes Bytes) :
    Batch.probability (alg a fuel) ProbCompRuntime.probComp client
        {o | Risk.unsafeImport (crypto a old) p db s env o} ≤
      Batch.probability (alg a fuel) ProbCompRuntime.probComp client
        {o | Risk.Residual Wire.encode (crypto a old) db s env o} +
      ∑ i : Fin (capacity s.extended 44 [a.params.signatureBytes]),
        SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp
          (Batch.reduce (alg a fuel) client (Risk.pairs Wire.encode s) ([], []) i.val) := by
  apply Risk.unsafe_probability_le (alg a fuel) ProbCompRuntime.probComp client
    Wire.encode ([], []) (check a) (crypto a old) hp db s env _ _ _ (width_floor a old)
  · intros; rfl
  · intro pk m σ hl h
    exact (pq_compatible a old pk m σ hl).symm ▸ h

end NetworkPQC.BGP.ML
