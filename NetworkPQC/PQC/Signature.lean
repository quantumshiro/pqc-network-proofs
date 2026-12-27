module

public import Std

@[expose] public section

/-!
# Signature profiles at the protocol boundary

Only the algorithm identity and the sizes of a raw signature and public
key are specified here. FIPS 204 and FIPS 205 give the standardized
profiles. The two fixed-length FN-DSA encodings are experimental inputs
from draft-ietf-cose-falcon-07, Table 1. No wire codes are allocated.
-/

namespace NetworkPQC.PQC

inductive SLHHash where
  | sha2 | shake
  deriving DecidableEq, Repr, Inhabited

inductive SLHSet where
  | s128 | f128 | s192 | f192 | s256 | f256
  deriving DecidableEq, Repr, Inhabited

inductive Sig where
  | ml44 | ml65 | ml87
  | slh (hash : SLHHash) (params : SLHSet)
  | fn512 | fn1024
  deriving DecidableEq, Repr, Inhabited

/-- The relevant columns of FIPS 205, Table 2. All entries have lg_w = 4. -/
structure SLHParams where
  n : Nat
  h : Nat
  d : Nat
  a : Nat
  k : Nat
  deriving DecidableEq, Repr

def SLHSet.params : SLHSet → SLHParams
  | .s128 => ⟨16,63,7,12,14⟩
  | .f128 => ⟨16,66,22,6,33⟩
  | .s192 => ⟨24,63,7,14,17⟩
  | .f192 => ⟨24,66,22,8,33⟩
  | .s256 => ⟨32,64,8,14,22⟩
  | .f256 => ⟨32,68,17,9,35⟩

/-- For these six parameter choices the length in blocks of the WOTS+
signature is 2n + 3. Include randomizer, FORS, WOTS+ and all paths. -/
def SLHSet.bytes (s : SLHSet) :=
  let p := s.params
  p.n * (1 + p.k * (p.a + 1) + p.d * (2 * p.n + 3) + p.h)

def SLHSet.name : SLHSet → String
  | .s128 => "128s" | .f128 => "128f" | .s192 => "192s"
  | .f192 => "192f" | .s256 => "256s" | .f256 => "256f"

def SLHSet.all : List SLHSet := [.s128,.f128,.s192,.f192,.s256,.f256]

namespace Sig

def bytes : Sig → Nat
  | .ml44 => 2420 | .ml65 => 3309 | .ml87 => 4627
  | .slh _ p => p.bytes
  | .fn512 => 666 | .fn1024 => 1280

def pkBytes : Sig → Nat
  | .ml44 => 1312 | .ml65 => 1952 | .ml87 => 2592
  | .slh _ p => 2 * p.params.n
  | .fn512 => 897 | .fn1024 => 1793

def name : Sig → String
  | .ml44 => "ML-DSA-44" | .ml65 => "ML-DSA-65" | .ml87 => "ML-DSA-87"
  | .slh .sha2 p => "SLH-DSA-SHA2-" ++ p.name
  | .slh .shake p => "SLH-DSA-SHAKE-" ++ p.name
  | .fn512 => "FN-DSA-512" | .fn1024 => "FN-DSA-1024"

def draft : Sig → Bool
  | .fn512 | .fn1024 => true
  | _ => false

def all : List Sig :=
  [.ml44,.ml65,.ml87] ++ SLHSet.all.map (.slh .sha2) ++
    SLHSet.all.map (.slh .shake) ++ [.fn512,.fn1024]

def parse (key : String) : Option Sig := all.find? (fun s => s.name == key)

theorem mem_all (s : Sig) : s ∈ all := by
  cases s with
  | slh h p => cases h <;> cases p <;> decide
  | _ => decide

theorem all_unique : all.Nodup ∧ all.length = 17 := by decide +kernel

theorem parse_name (s : Sig) : parse s.name = some s := by
  cases s with
  | slh h p => cases h <;> cases p <;> decide +kernel
  | _ => decide +kernel

theorem name_inj {s t : Sig} : s.name = t.name ↔ s = t := by
  constructor
  · intro h
    exact Option.some.inj ((parse_name s).symm.trans ((congrArg parse h).trans (parse_name t)))
  · exact congrArg name

theorem parse_iff {key : String} {s : Sig} : parse key = some s ↔ key = s.name := by
  constructor
  · intro h
    unfold parse at h
    have acc := List.find?_some h
    exact (eq_of_beq acc).symm
  · exact fun h => h.symm ▸ parse_name s

theorem byte_bounds (s : Sig) :
    666 ≤ s.bytes ∧ s.bytes ≤ 49856 ∧ 32 ≤ s.pkBytes ∧ s.pkBytes ≤ 2592 := by
  cases s with
  | slh h p => cases h <;> cases p <;> decide
  | _ => decide

theorem table205 (h : SLHHash) :
    (SLHSet.all.map fun p => ((slh h p).pkBytes,(slh h p).bytes)) =
      [(32,7856),(32,17088),(48,16224),(48,35664),(64,29792),(64,49856)] := by
  cases h <;> decide

/-- Length alone is not an algorithm identifier. -/
theorem same_sizes_distinct (p : SLHSet) :
    (slh .sha2 p).bytes = (slh .shake p).bytes ∧
    (slh .sha2 p).pkBytes = (slh .shake p).pkBytes ∧
    (slh .sha2 p).name ≠ (slh .shake p).name := by
  exact ⟨rfl,rfl,fun eq => by cases name_inj.mp eq⟩

end Sig

end NetworkPQC.PQC
