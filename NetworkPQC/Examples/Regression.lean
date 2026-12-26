import NetworkPQC.Threshold.Change
import NetworkPQC.Examples.Nonvacuity
import NetworkPQC.BGP.Retirement
import NetworkPQC.BGP.Placement

/-!
# Losing a protected route during coexistence

One preferred PQ route and one independently admitted legacy fallback
for the same prefix. The size budget is synthetic. The extra bytes are
accounted for in the semantic UPDATE, not the restricted raw packet codec.
The classical verifier is expressly untrusted in this experiment.
-/

namespace NetworkPQC.Examples.Regression

open NetworkPQC.Adoption BGP

def backupSession : Session := {edge with peer := 64496}
def backup : Update Nat := Export.generate signer .legacy v4 64498 [{asn := 64496}]

/-- On the classical lane only, permit one extra verification success
without an export record. No PQ decision is changed. -/
def model : Crypto Nat Nat :=
  {toy with
    verify := fun pk m sig =>
      tokenCheck pk m sig ||
        decide (pk = 11 ∧ m = ⟨64498,[{asn := 64496}],[],.classical,v4⟩ ∧ sig = 1)}

def primary (emit : Phase) : Update Nat :=
  Export.generate signer emit v4 edge.receiver path 60500

def choice (emit : Phase) (mandatory : Bool) : Choice :=
  chooseRoute (admit model .pqOnly db edge (primary emit)) mandatory
    (admit model .legacy db backupSession backup)

theorem fallback :
    admit model .legacy db backupSession backup = true ∧
    admit model .pqOnly db backupSession backup = false ∧
    ¬FreshAt history model db backupSession backup .pq ∧ ¬Safe history backupSession backup := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · rintro ⟨j,hj,_⟩
    exact List.not_mem_nil (show j ∈ [] from hj)
  · intro h
    have sent := h.provenance [] {asn := 64496} [] rfl trivial
    change history.sent 64496 64498 v4 [{asn := 64496}] at sent
    simp [history] at sent

/-- The loss is caused by the combined size. With the same trust data
and the same keys the dual message passes when the extra bytes are absent. -/
theorem coexistence :
    Safe history edge (primary .pqOnly) ∧
    admit model .pqOnly db edge (primary .pqOnly) = true ∧
    admit model .pqOnly db edge both = true ∧
    (primary .pqOnly).bytes model = 65446 ∧
    (primary .dual).bytes model = 65637 ∧
    baseline model db allSuites edge (primary .dual) = .tooLarge ∧
    choice .pqOnly false = .protectedRoute ∧ choice .dual false = .legacyRoute ∧
    choice .pqOnly true = .protectedRoute ∧ choice .dual true = .unavailable := by
  have good := nonvacuous.2.2.2.2
  exact ⟨⟨good.peer,good.loopFreeHere,good.licensed,good.provenance⟩, by decide⟩

/-- Count growth can hide removal of protection at a target. The full
policy set is not increasing: one receiver acquired a legacy exception. -/
def first : Survey ASN :=
  ⟨{64496,64497,64498,64499,64500},{64496,64497,64498},
    [64496,64497],[64498],[(64498,.pqOnly),(64497,.legacy),(64499,.legacy)]⟩

def later : Survey ASN :=
  {first with
    installed := {64496,64497,64498,64499}
    signed := [64496,64497,64499]
    policies := [(64498,.pqOnly),(64498,.legacy),(64497,.pqOnly),(64499,.pqOnly)]}

theorem all_three_grow :
    first.population = later.population ∧ first.Valid ∧ later.Valid ∧
    first.installed ⊆ later.installed ∧ first.signers ⊆ later.signers ∧
    first.installed.card < later.installed.card ∧ first.users.card < later.users.card ∧
    first.required.card < later.required.card ∧
    Secured first {64498} ∧ ¬Secured later {64498} := by
  simp only [secured_iff]
  decide

/-- With all signatures otherwise healthy, the operational step from
legacy to dual drops a route on a 4096-byte link. No attack is required. -/
theorem basic_link :
    admit toy .legacy db {edge with extended := false} oldOnly = true ∧
    admit toy .dual db {edge with extended := false} both = false ∧
    admit toy .dual db {edge with extended := true} both = true := by decide

/-- Identical installed, signing, checking, and mandatory *identities*.
Only the final receiver's classical requirement differs. The sender
advances to PQ-only, while the receiving session may still require both. -/
def census (p : Phase) : Survey ASN :=
  ⟨{64496,64497,64498}, {64496,64497,64498}, [64496,64497], [64498],
    [(64496,.pqOnly),(64497,.pqOnly),(64498,p)]⟩

def offered (emit receiveAt : Phase) : Bool :=
  let links : Deployment.Links Nat := fun _ dst =>
    ⟨db, if dst = 64498 then receiveAt else .pqOnly, true, true, 0⟩
  Placement.service toy links signer emit v4 64498 ∅ [path] (census receiveAt).signers

theorem early_retirement :
    (census .dual).rates = some (1,1,1) ∧ (census .pqOnly).rates = some (1,1,1) ∧
    (census .dual).signers = (census .pqOnly).signers ∧
    (census .dual).required = (census .pqOnly).required ∧
    64498 ∉ (census .dual).acceptsPQAlone ∧ 64498 ∈ (census .pqOnly).acceptsPQAlone ∧
    offered .dual .dual = true ∧ offered .pqOnly .dual = false ∧
    offered .dual .pqOnly = true ∧ offered .pqOnly .pqOnly = true := by decide +kernel

end NetworkPQC.Examples.Regression
