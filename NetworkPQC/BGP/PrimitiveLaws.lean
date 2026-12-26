module

public import LatticeCrypto.MLDSA.Concrete.Instance
import LatticeCrypto.MLDSA.Concrete.LawBounds

@[expose] public section

/-!
# Applying VCVio's ML-DSA correctness interface with a pure SHAKE backend

VCVio provides the assembled witness for its native backend in
Extern/MLDSA/Laws.lean. Here we import only the Lean definitions and apply
the library's backend-parametric correctness lemmas. The result holds for
every Shake implementation because these laws concern functional
identities and ranges. They imply no cryptographic security of an XOF.
-/

namespace NetworkPQC.BGP.ML

open MLDSA MLDSA.Concrete

theorem approved (a : ParameterSet) : a.params.isApproved := by
  cases a
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

theorem primitive_laws (x : Shake) (p : Params) (ok : p.isApproved) :
    (x.primitives p).Laws concreteNTTRingOps := by
  refine {
    transform := concreteNTTRingLaws
    sampleInBall_norm := x.sampleInBall_norm p
    expandMask_bound := x.expandMask_get_coeff_mem p ok
    expandS_bound := fun seed => x.expandS_bound seed p
    high_low_decomp := concreteRounding_high_low_decomp p
    highBitsShift_injective := highBitsShift_injective_of_isApproved p ok
    power2Round_decomp := concretePower2Round_high_low_decomp
    lowBits_bound := ?_
    hide_low := ?_
    useHint_makeHint := ?_
    power2Round_bound := ?_
    w1Encode_injective := ?_
    sampleInBall_smul_bound := ?_ }
  · intro r
    rw [polyNorm_eq_cInfNorm]
    apply concreteRounding_lowBits_bound p _ _ r <;>
      rcases ok with rfl | rfl | rfl <;> decide
  · intro r s b hs hl
    rw [polyNorm_eq_cInfNorm] at hs hl
    exact concreteRounding_hide_low_of_isApproved p ok r s b hs hl
  · intro z r hz
    rw [polyNorm_eq_cInfNorm] at hz
    exact concreteRounding_useHint_correct_of_isApproved p ok z r hz
  · intro r
    rw [polyNorm_eq_cInfNorm]
    have h := concretePower2Round_bound r
    rw [concretePower2Round_remainder_eq_low] at h
    exact h
  · apply (w1Encode_injOn p).mono
    intro w hw i j
    obtain ⟨r, he⟩ := hw i
    have eq : w.get i = MLDSA.Concrete.highBits p r := he.symm
    rw [eq]
    exact highBits_coeff_val_lt_width p ok r j
  · intro seed k s small
    apply (LatticeCrypto.PolyVec.cInfNorm_le_iff normOps).mpr
    intro i
    have h := (LatticeCrypto.PolyVec.cInfNorm_le_iff normOps).mp small i
    change polyNorm (s.get i) ≤ p.eta at h
    rw [polyNorm_eq_cInfNorm] at h
    rw [LatticeCrypto.TransformOps.coeffScalarVecMul_get (laws := concreteNTTRingLaws)]
    change polyNorm (x.sampleInBall p seed * s.get i) ≤ p.beta
    rw [polyNorm_eq_cInfNorm]
    exact (LatticeCrypto.cInfNorm_mul_le _ _).trans
      (Nat.mul_le_mul (x.sampleInBall_l1Norm p seed) h)

end NetworkPQC.BGP.ML
