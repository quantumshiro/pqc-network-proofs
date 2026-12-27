module

public import NetworkPQC.TLS.Resumption.Rotation
public import NetworkPQC.TLS.Resumption.Early
public import NetworkPQC.TLS.Resumption.Cohort
public import NetworkPQC.TLS.Examples

@[expose] public section

/-!
# Executable resumption scenarios

Synthetic completed handshakes and locally attested ticket associations.
Five minutes is an illustrative local age limit, not a TLS requirement.
-/

namespace NetworkPQC.TLS.Resumption.Examples

open NetworkPQC.TLS.Examples

def freshOnly : Rules := ⟨false,true,none⟩
def inherited : Rules := ⟨true,false,none⟩
def both : Rules := ⟨true,true,none⟩

def hop (m : Mode) (issued now : Nat) : Resumption.Attempt :=
  ⟨issued,4,now,⟨true,true,[.classical,.hybrid]⟩,m,true⟩

def resume (x : Profile) (m : Mode) (p : Rules) : Bool :=
  (run p (start x 0) [hop m 0 1]).isSome

/-- Compare inherited guarantees, actual use, then the conjunction. -/
def compare (x : Profile) (m : Mode) : List Bool :=
  [inherited,freshOnly,both].map (resume x m)

theorem split :
    compare complete .psk = [true,false,false] ∧
    compare complete (.share .classical) = [true,false,false] ∧
    compare keyOnly (.share .hybrid) = [false,true,false] ∧
    compare authOnly (.share .hybrid) = [false,true,false] ∧
    compare complete (.share .hybrid) = [true,true,true] := by decide

/-- Fresh key agreement can establish new passive key evidence while
authentication via the old PSK still lacks the required provenance. -/
theorem independent :
    after authOnly [.share .hybrid] = ⟨true,false⟩ ∧
    after keyOnly [.share .hybrid] = ⟨true,false⟩ ∧
    after complete [.psk] = ⟨true,true⟩ := by decide

theorem negotiation :
    (hop .psk 0 1).valid 0 = true ∧
    ({hop .psk 0 1 with offer := ⟨false,true,[.hybrid]⟩}).valid 0 = false ∧
    ({hop (.share .hybrid) 0 1 with offer := ⟨true,true,[.classical]⟩}).valid 0 = false ∧
    ({hop .psk 0 1 with bound := false}).valid 0 = false ∧
    (hop .psk 0 4).valid 0 = false ∧
    ({hop .psk 0 1 with lifetime := 604801}).valid 0 = false := by decide

def renewals : List Resumption.Attempt :=
  [hop (.share .hybrid) 0 3,hop (.share .hybrid) 3 6]

theorem expiry :
    (run freshOnly (start keyOnly 0) renewals).isSome = true ∧
    (run {freshOnly with cap := some 6} (start keyOnly 0) renewals).isSome = false ∧
    (run {freshOnly with cap := some 7} (start keyOnly 0) renewals).isSome = true ∧
    (run both (start keyOnly 0) renewals).isSome = false := by decide

theorem cutover :
    ¬ Cleared freshOnly 100 1000000 ∧
    ¬ Cleared {freshOnly with cap := some 300} 100 399 ∧
    Cleared {freshOnly with cap := some 300} 100 400 ∧
    Cleared both 100 100 := by
  simp [cleared_iff _ (by decide : 100 ≤ 1000000),cleared_iff _ (by decide : 100 ≤ 399),
    cleared_iff _ (by decide : 100 ≤ 400),cleared_iff _ (by decide : 100 ≤ 100),
    freshOnly,both]

def flight : Early.Flight := ⟨0,4,1,true,true,120,200,false,300⟩

def good : Early.Checks := ⟨true,true,true,true,true⟩

def processed (zones : List Nat) : Nat :=
  Early.processed (start complete 0) flight (zones.map fun z => ⟨z,good⟩)

theorem domains :
    processed [1,1,1] = 1 ∧ processed [1,2,1] = 2 ∧
    Early.processed (start complete 0) flight
      [⟨1,{good with ageOK := false}⟩,⟨2,{good with noRetry := false}⟩] = 0 ∧
    Early.permits (start keyOnly 0) flight = false ∧
    Early.permits (start complete 0) {flight with newKeyRequired := true} = false ∧
    Early.permits (start complete 0) {flight with bytes := 201} = false := by decide

def pool : Finset Nat := {1,2,3}
def aligned := Deployment.witness ({1,2} : Finset Nat) {1,2}
def separate := Deployment.witness ({1,2} : Finset Nat) {2,3}

theorem same_counts :
    Cohort.Measured pool aligned (Cohort.followup {1,2}) 2 2 2 ∧
    Cohort.Measured pool separate (Cohort.followup {1,3}) 2 2 2 ∧
    Cohort.assured pool aligned (Cohort.followup {1,2}) = {1,2} ∧
    Cohort.assured pool separate (Cohort.followup {1,3}) = ∅ := by
  unfold Cohort.Measured
  decide

theorem hundred (U : Finset Nat) (pop : U.card = 100) (k : Nat) :
    (∃ w f, Cohort.Measured U w f 80 75 90 ∧ (Cohort.assured U w f).card = k) ↔
      45 ≤ k ∧ k ≤ 75 := by
  rw [Cohort.attainable_iff (by omega) (by omega) (by omega),pop]
  rfl

end NetworkPQC.TLS.Resumption.Examples
