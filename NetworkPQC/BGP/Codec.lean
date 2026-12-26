module

import all LatticeCrypto.MLDSA.Concrete.Encoding
import all LatticeCrypto.MLDSA.Concrete.Rounding
public import LatticeCrypto.MLDSA.Concrete.Instance
public import LatticeCrypto.MLDSA.Concrete.Encoding

@[expose] public section

/-!
# Lengths at the VCVio ML-DSA byte interface

The encoder's public key width follows from the actual bit packing. A
successful signature decoder has already checked its input width.
-/

namespace NetworkPQC.BGP.ML

open MLDSA MLDSA.Concrete

private theorem packed_t1_size (f : Rq) : (polyT1Pack f).size = 320 := by
  rw [polyT1Pack, simpleBitPackPoly_size]
  decide

private theorem packed_vector_size {k : Nat} (v : Vector Power2High k) :
    (packPolyVector v polyT1Pack).size = k * 320 := by
  have chunks (xs : List Rq) :
      (xs.map fun f => (polyT1Pack f).data.toList).flatten.length = xs.length * 320 := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.flatten_cons, List.length_append, Array.length_toList,
        ByteArray.size_data, packed_t1_size, ih, List.length_cons, Nat.succ_mul]
      omega
  rw [← ByteArray.size_data, ← Array.length_toList, packPolyVector_data_toList,
    chunks, Vector.length_toList]

theorem encoded_pk_size (a : ParameterSet) (rho : MLDSA.Bytes 32) (v : Vector Power2High a.params.k) :
    (pkEncode a.params rho v).data.toList.length = a.params.publicKeyBytes := by
  have r : (vectorToByteArray rho).size = 32 := rho.size_toArray
  rw [Array.length_toList, ByteArray.size_data, pkEncode, ByteArray.size_append, r,
    packed_vector_size]
  cases a <;> decide

theorem decoded_sig_size (a : ParameterSet) (raw : List UInt8)
    (ok : (sigDecode a.params raw.toByteArray).isSome = true) :
    raw.length = a.params.signatureBytes := by
  simp only [sigDecode] at ok
  split at ok
  · contradiction
  · next h =>
    have eq := not_not.mp h
    rw [List.size_toByteArray] at eq
    exact eq.trans (by cases a <;> decide)

theorem to_byte_array (b : ByteArray) : b.data.toList.toByteArray = b := by
  exact ByteArray.ext (by rw [List.data_toByteArray, Array.toArray_toList])

private theorem read_first {k : Nat} (v : MLDSA.Bytes k) (tail : ByteArray) :
    byteArrayToVector (vectorToByteArray v ++ tail) 0 k = v := by
  apply Vector.ext
  intro i hi
  simp only [byteArrayToVector, Vector.getElem_ofFn, Nat.zero_add, ba_getElem?_getD,
    ByteArray.data_append, Array.toList_append]
  change (v.toArray.toList ++ tail.data.toList)[i]?.getD 0 = _
  have h : i < v.toArray.toList.length := by simpa only [Array.length_toList, Vector.size_toArray]
  rw [List.getElem?_append_left h, List.getElem?_eq_getElem h, Option.getD_some,
    Array.getElem_toList, Vector.getElem_toArray]

private theorem read_last (head tail : ByteArray) :
    sliceByteArray (head ++ tail) head.size tail.size = tail := by
  apply ByteArray.ext
  apply Array.ext
  · simp only [sliceByteArray, Array.size_ofFn, ByteArray.size_data]
  · intro i hi hj
    have h : head.data.toList.length = head.size := by
      rw [Array.length_toList, ByteArray.size_data]
    simp only [sliceByteArray, Array.getElem_ofFn, ba_getElem?_getD,
      ByteArray.data_append, Array.toList_append]
    rw [List.getElem?_append_right (by rw [h]; omega), h, Nat.add_sub_cancel_left,
      List.getElem?_eq_getElem (by rw [Array.length_toList]; exact hj),
      Option.getD_some, Array.getElem_toList]

private theorem rounded_fits (r : Rq) (i : Fin ringDegree) :
    ((power2RoundHigh r).get i).val < 1024 := by
  rw [power2RoundHigh, Vector.get_ofFn, ZMod.val_natCast]
  have lt : (r.get i).val < 8380417 := ZMod.val_lt (r.get i)
  have small : (power2RoundCoeff (r.get i)).1 < 1024 := by
    simp only [power2RoundCoeff, show power2Scale = 8192 by decide]
    split <;> simp only <;> omega
  rwa [Nat.mod_eq_of_lt (lt_trans small (show 1024 < modulus by decide))]

/-- The compression bound follows from the actual high-part constructor.
No range condition is imposed on the uncompressed key vector. -/
theorem pk_round_trip (x : Shake) (p : Params) (rho : MLDSA.Bytes 32) (t : RqVec p.k) :
    let t1 : Vector Power2High p.k := ((x.primitives p).power2RoundVec t).1
    pkDecode p (pkEncode p rho t1).data.toList.toByteArray = (rho, t1) := by
  intro t1
  simp only [to_byte_array, pkEncode, pkDecode]
  have hr := read_last (vectorToByteArray rho) (packPolyVector t1 polyT1Pack)
  have hrho : (vectorToByteArray rho).size = 32 := rho.size_toArray
  have hwidth : polyT1PackedBytes = 320 := by decide
  rw [hrho, packed_vector_size, ← hwidth] at hr
  simp only [read_first, hr, Prod.mk.injEq, true_and]
  refine unpackPolyVector_packPolyVector t1 polyT1Pack polyT1Unpack
    (fun f => (packed_t1_size f).trans hwidth.symm) ?_
  intro i
  apply simpleBitUnpackPoly_simpleBitPackPoly
  intro j
  change ((t.map MLDSA.Concrete.power2Round |>.map Prod.fst).get i |>.get j).val < 1024
  rw [Vector.get_map, Vector.get_map]
  exact rounded_fits (t.get i) j

end NetworkPQC.BGP.ML
