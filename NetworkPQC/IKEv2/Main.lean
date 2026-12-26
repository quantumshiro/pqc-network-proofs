module

public import NetworkPQC.IKEv2.Assurance
public import NetworkPQC.IKEv2.Planning

@[expose] public section

/-!
# IKEv2 initial SA examples

The numbers 1, 2, 3 here are synthetic method labels. Only 2 is
classified as PQ. The INIT messages, authentication evidence and all
local completion events are synthetic fixtures.
-/

namespace NetworkPQC.IKEv2.Examples

def pq (m : Method) : Bool := m == 2
def capable : Peer := ⟨true,[1,2,3]⟩
def old : Peer := ⟨false,[1]⟩
def optional : Proposal := ⟨[1],[[some 2,none]]⟩
def classical : Choice := ⟨1,[none]⟩
def hybrid : Choice := ⟨1,[some 2]⟩
def simple : Init := ⟨100,capable,capable,optional,hybrid⟩

def evidence (x : Init) (rs : List Round) (strong : Bool) : Auth :=
  ⟨bindTo x rs rs.length,true,strong⟩

def validRun (x : Init) (p : Policy) (strong : Bool) : Bool :=
  let rs := exampleRounds x.choice
  authorize p pq x rs (evidence x rs strong)

/-- Both peers support PQ. The alternative NONE is still a valid joint
selection, but strict authorization needs one additional round. -/
theorem optional_boundary :
    plans capable capable optional ⟨false,false⟩ pq true 3 = [hybrid,classical] ∧
    plans capable capable optional strict pq true 2 = [] ∧
    plans capable capable optional strict pq true 3 = [hybrid] ∧
    plans capable capable optional strict pq false 3 = [] := by decide

theorem independent_auth :
    validRun simple ⟨true,false⟩ false = true ∧
    validRun simple strict false = false ∧
    validRun simple strict true = true := by decide

/-- NONE in an ADDKE transform does not make an ADDKE proposal usable
by a peer without IKE_INTERMEDIATE. A separate basic proposal can work. -/
theorem missing_peer :
    plans capable old optional ⟨false,false⟩ pq false 3 = [] ∧
    plans capable old ⟨[1],[]⟩ ⟨false,false⟩ pq false 2 = [⟨1,[]⟩] ∧
    plans capable old ⟨[1],[]⟩ strict pq true 3 = [] := by decide

/-- ADDKE2 and ADDKE5 execute as Message IDs 1 and 2. ADDKE3
explicitly selects NONE. A classical update follows the PQ one. -/
def sparse : Init :=
  ⟨101,capable,capable,⟨[1],[[],[some 2],[none],[],[some 3]]⟩,
    ⟨1,[none,some 2,none,none,some 3]⟩⟩

def one : Round := ⟨expected 0 2,11,12⟩
def two : Round := ⟨expected 1 3,21,22⟩
def test (rs : List Round) := authorize strict pq sparse rs (evidence sparse rs true)

theorem sparse_completed :
    sparse.Agreed ∧ sparse.choice.extra = [2,3] ∧
    run (start sparse.choice) [one.event] = some ⟨1,[3]⟩ ∧
    test [one] = false ∧ test [one,two] = true ∧
    (evidence sparse [one,two] true).bound.authID = 3 := by decide

theorem fail_closed :
    test [two,one] = false ∧
    test [one,{two with event := {two.event with completed := false}}] = false ∧
    test [one,{two with event := {two.event with response := 2}}] = false ∧
    test [one,{two with event := {two.event with responseID := 5}}] = false ∧
    test [one,{two with event := {two.event with requestKey := 0}}] = false ∧
    authorize strict pq sparse [one,two] (evidence sparse [one] true) = false ∧
    authorize strict pq sparse [one,two] (evidence sparse [one,{two with responseTag := 23}]
      true) = false ∧
    authorize strict pq sparse [one,two]
      {evidence sparse [one,two] true with verified := false} = false := by decide

theorem bad_selection :
    plans capable capable ⟨[1],[[some 2],[some 2]]⟩ strict pq true 4 = [] ∧
    slotsOK [[some 2]] [none] = false ∧
    slotsOK [[],[some 2]] [some 2,none] = false ∧
    slotsOK [[some 2]] [] = false := by decide

end NetworkPQC.IKEv2.Examples
