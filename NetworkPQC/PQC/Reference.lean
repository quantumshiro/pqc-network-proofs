module

public import NetworkPQC.PQC.Signature
public import HashSig.SLHDSA.Params
public import LatticeCrypto.MLDSA.Params
public import LatticeCrypto.Falcon.Params

@[expose] public section

/-!
# Cross-checking the lightweight catalogue against the pinned VCVio revision

The user-facing numbers can be computed without loading cryptographic
libraries. The equalities below are checked when the project is built.
Only lengths are compared between Falcon and the padded FN-DSA draft.
-/

namespace NetworkPQC.PQC

def slhSet : SLHHash → SLHSet → SLHDSA.FipsParameterSet
  | .sha2, .s128 => .SLHDSA_SHA2_128s
  | .sha2, .f128 => .SLHDSA_SHA2_128f
  | .sha2, .s192 => .SLHDSA_SHA2_192s
  | .sha2, .f192 => .SLHDSA_SHA2_192f
  | .sha2, .s256 => .SLHDSA_SHA2_256s
  | .sha2, .f256 => .SLHDSA_SHA2_256f
  | .shake, .s128 => .SLHDSA_SHAKE_128s
  | .shake, .f128 => .SLHDSA_SHAKE_128f
  | .shake, .s192 => .SLHDSA_SHAKE_192s
  | .shake, .f192 => .SLHDSA_SHAKE_192f
  | .shake, .s256 => .SLHDSA_SHAKE_256s
  | .shake, .f256 => .SLHDSA_SHAKE_256f

theorem slh_coverage :
    SLHSet.all.map (slhSet .sha2) ++ SLHSet.all.map (slhSet .shake) =
      SLHDSA.FipsParameterSet.all := by decide

theorem slh_reference (h : SLHHash) (s : SLHSet) :
    (Sig.slh h s).name = (slhSet h s).name ∧
    (Sig.slh h s).pkBytes = (slhSet h s).params.publicKeyBytes ∧
    (Sig.slh h s).bytes = (slhSet h s).params.signatureBytes := by
  cases h <;> cases s <;> decide +kernel

def mlSet : MLDSA.ParameterSet → Sig
  | .MLDSA_44 => .ml44 | .MLDSA_65 => .ml65 | .MLDSA_87 => .ml87

theorem ml_reference (s : MLDSA.ParameterSet) :
    (mlSet s).pkBytes = s.params.publicKeyBytes ∧
    (mlSet s).bytes = s.params.signatureBytes := by
  cases s <;> decide

def falconSet : Falcon.ParameterSet → Sig
  | .Falcon512 => .fn512 | .Falcon1024 => .fn1024

theorem falcon_reference (s : Falcon.ParameterSet) :
    (falconSet s).pkBytes = s.params.publicKeyBytes ∧
    (falconSet s).bytes = s.params.signatureBytes := by
  cases s <;> decide +kernel

end NetworkPQC.PQC
