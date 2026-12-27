module

public import NetworkPQC.PQC.Reference
public import HashSig.SLHDSA.Concrete.Codec
public import HashSig.SLHDSA.External.Wire

@[expose] public section

/-!
# A strict pure-mode FIPS 205 verifier for the twelve named profiles

This is a functional interface to VCVio. Its completeness and encoding
properties do not establish any hardness or unforgeability assumption.
-/

namespace NetworkPQC.PQC.SLH

open SLHDSA SLHDSA.Concrete SLHDSA.External

local instance nodeEq (s : FipsParameterSet) : DecidableEq (approvedPrimitives s).Y := by
  cases s <;> exact inferInstanceAs (DecidableEq (Bytes _))

def verify (hash : SLHHash) (params : SLHSet) (pk message context signature : List UInt8) :
    Bool :=
  let s := slhSet hash params
  verifyPureWire s.validatedParams (approvedPrimitives s) (approvedWireCodec s)
    pk message context signature

variable {h : SLHHash} {p : SLHSet} {key msg ctx raw : List UInt8}

theorem canonical_iff :
    verify h p key msg ctx raw = true ↔
      let s := slhSet h p
      ∃ pk signature,
        key = encodeApprovedPublicKey s pk ∧ raw = encodeApprovedSignature s signature ∧
        verifyPure s.validatedParams (approvedPrimitives s) msg signature ctx pk = true := by
  exact verifyPureWire_eq_true_iff (slhSet h p).validatedParams
    (approvedPrimitives _) (approvedWireCodec _) key msg ctx raw

theorem accepted_layout (ok : verify h p key msg ctx raw = true) :
    key.length = (Sig.slh h p).pkBytes ∧ raw.length = (Sig.slh h p).bytes ∧
    ctx.length ≤ 255 := by
  have size := slh_reference h p
  let s := slhSet h p
  refine ⟨?_,?_,?_⟩
  · by_contra bad
    rw [size.2.1] at bad
    have no := verifyPureWire_eq_false_of_publicKey_length_ne s.validatedParams
      (approvedPrimitives s) (approvedWireCodec s) key msg ctx raw bad
    exact Bool.false_ne_true (no.symm.trans ok)
  · by_contra bad
    rw [size.2.2] at bad
    have no := verifyPureWire_eq_false_of_signature_length_ne s.validatedParams
      (approvedPrimitives s) (approvedWireCodec s) key msg ctx raw bad
    exact Bool.false_ne_true (no.symm.trans ok)
  · by_contra! bad
    have no := verifyPureWire_eq_false_of_contextTooLong s.validatedParams
      (approvedPrimitives s) (approvedWireCodec s) key msg ctx raw bad
    exact Bool.false_ne_true (no.symm.trans ok)

/-- VCVio's wire completeness specialized to our profile dispatch. -/
theorem honest_round_trip (hash : SLHHash) (params : SLHSet)
    (message context : List UInt8) (short : context.length ≤ 255) :
    let s := slhSet hash params
    let vp := s.validatedParams
    let alg := approvedPrimitives s
    ∀ (seed : alg.SkSeed) (prf : alg.SkPrf) (pub : alg.PkSeed) (coins : alg.Y),
      let keys := keygenWithSeeds vp alg seed prf pub
      (signPureWithRandomizer vp alg message context keys.1 coins).map
        (fun sig => verify hash params (encodeApprovedPublicKey s keys.2)
          message context (encodeApprovedSignature s sig)) = .ok true := by
  intro s vp alg seed prf pub coins
  exact verifyPureWire_signPureWithRandomizer s.validatedParams
    (approvedPrimitives s) (approvedWireCodec s) message context seed prf pub coins short

end NetworkPQC.PQC.SLH
