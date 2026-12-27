import NetworkPQC.BGP.Sessions.Planner
import NetworkPQC.Examples.Adoption

/-!
# Directed-session examples

Synthetic one-prefix workloads. The first experiment reuses the
independent export journal and origin-authority witness. The second
compares plans for two alternative origins with a separate journal.
-/

namespace NetworkPQC.BGP.Sessions.Examples

open Adoption Export Measurement Placement Rollout Threshold.Topology
open NetworkPQC.Examples NetworkPQC.Examples.Adoption

def feed : Port := ⟨64496,64497,.ipv4⟩
def route4 : Port := ⟨64497,64498,.ipv4⟩
def route6 : Port := ⟨64497,64498,.ipv6⟩

def normal : Announced :=
  ⟨true,true,fun _ => true,fun _ => true,fun _ => true⟩

def inventory (awaiting : Port) : Book Nat where
  ports := [feed,route4,route6]
  advertised _ _ := normal
  policy e := if e = awaiting then .dual else .pqOnly
  db _ := db
  extra _ := 0

def first := inventory route4
def second := inventory route6

def emit : Signer Nat := fun l => if l = .pq then logged l else signer l

def request : Demand Nat Nat := {workload with sign := emit, emit := .dual}

def observed (b : Book Nat) : Survey ASN :=
  b.measure {64496,64497,64498} {64496,64497,64498} emit toy
    [⟨{asn := 64496},⟨64497,[{asn := 64496}],[],.pq,v4⟩⟩,
     ⟨{asn := 64497},⟨64498,path,[inner .pq],.pq,v4⟩⟩]
    [⟨64496,64497,generate emit .dual v4 64497 [{asn := 64496}]⟩,⟨64497,64498,both⟩]

def measured := observed first

/-- The same five counts, same sets of individual IDs, even the same
multiset of receiver-policy pairs. Only the AFI assignment differs. -/
theorem same_observations :
    measured.Valid ∧ (observed second).Valid ∧
    measured.rates = some (1,1,2/3) ∧ (observed second).rates = measured.rates ∧
    measured.counts = ⟨3,3,2,2⟩ ∧ (observed second).counts = measured.counts ∧
    (observed second).installed = measured.installed ∧
    (observed second).signers = measured.signers ∧
    (observed second).verifiers = measured.verifiers ∧
    (observed second).required = measured.required ∧
    (observed second).acceptsPQAlone = measured.acceptsPQAlone ∧
    (observed second).policies.Perm measured.policies := by
  exact ⟨by decide, by decide, by decide +kernel, by decide +kernel,
    by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, List.Perm.cons _ (List.Perm.swap ..)⟩

theorem placement_matters :
    first.recheck measured [request] 0 = true ∧
    second.recheck measured [request] 0 = true ∧
    first.recheck measured [retire request] 0 = false ∧
    second.recheck measured [retire request] 0 = true ∧
    first.suggest measured [request] 0 (first.pool measured) = some {route4} ∧
    second.suggest measured [request] 0 (second.pool measured) = some ∅ := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

/-- Cached candidate links would pass. The planner rebuilds them before
checking the sender's withdrawal of the classical block. -/
theorem stale_links :
    (retire request).delivered measured.signers = true ∧
    (first.bind (retire request)).delivered measured.signers = false ∧
    ((first.release {route4}).bind (retire request)).delivered measured.signers = true := by
  decide +kernel

theorem trusted_ports : first.TrustedPorts history [request] := by
  refine ⟨discipline_witness,?_,?_⟩
  · intro d hd
    rw [List.mem_singleton.mp hd]
    exact logged_records
  · intro d hd _ _
    rw [List.mem_singleton.mp hd]
    exact trust_witness

theorem certified_change :
    let after := first.release {route4}
    (after.survey measured).Valid ∧
      ProtectedService (after.survey measured) history [after.bind (retire request)] 0 :=
  first.suggest_protected trusted_ports (w := measured) (by decide) (U := first.pool measured)
    (Finset.Subset.refl _) (by decide +kernel)

def reverse4 : Port := ⟨64498,64497,.ipv4⟩

def wrongDirection : Book Nat :=
  {second with
    ports := reverse4 :: second.ports
    advertised := fun a z =>
      if a = 64498 ∧ z = 64497 then {normal with receive := fun f => decide (f = .ipv6)}
      else normal}

def basic : Book Nat :=
  {second with advertised := fun a z =>
    if a = 64498 ∧ z = 64497 then {normal with extended := false} else normal}

/-- The reverse OPEN and the other AFI cannot supply the missing
permission. Neither a policy change nor room at the sender can fix it. -/
theorem no_substitution :
    wrongDirection.enabled route4 = false ∧
    wrongDirection.enabled route6 = true ∧
    wrongDirection.enabled reverse4 = true ∧
    64498 ∉ (observed wrongDirection).verifiers ∧
    wrongDirection.suggest measured [request] 0 (wrongDirection.pool measured) = none ∧
    basic.enabled route4 = true ∧
    basic.suggest measured [request] 0 (basic.pool measured) = none ∧
    ({second with ports := [route4,route6]} : Book Nat).recheck measured [request] 0 = false := by
  decide +kernel

/-! Two synthetic direct origins. The silent port from 64499 never
occurs on a route, but its exception must be removed at the receiver. -/

def direct : Port := ⟨64496,64498,.ipv4⟩
def silent : Port := ⟨64499,64498,.ipv4⟩

def multi : Book Nat where
  ports := [direct,route4,silent]
  advertised _ _ := normal
  policy e := if e = silent then .legacy else .dual
  db _ _ := {good with vrps := [root,{root with origin := 64497}]}
  extra _ := 0

def directCheck : Crypto Nat Nat :=
  {toy with
    verify := fun pk m sig =>
      decide (pk = 11 ∧ m = ⟨64498,[{asn := 64496}],[],m.lane,v4⟩ ∧ sig = (inner m.lane).sig) ||
      decide (pk = 12 ∧ m = ⟨64498,[{asn := 64497}],[],m.lane,v4⟩ ∧ sig = (outer m.lane).sig)}

/-- A separate signing record and export log for both direct origins.
Both authorized messages are recorded for each signing lane. -/
def directHistory : World Nat Nat where
  honest _ := True
  licensed n a := n = v4 ∧ (a = 64496 ∨ a = 64497)
  owns := history.owns
  queried pk m :=
    (pk = 11 ∧ m = ⟨64498,[{asn := 64496}],[],m.lane,v4⟩) ∨
    (pk = 12 ∧ m = ⟨64498,[{asn := 64497}],[],m.lane,v4⟩)
  sent a dst n p := n = v4 ∧ dst = 64498 ∧ (a = 64496 ∨ a = 64497) ∧ p = [{asn := a}]

def directSign : Signer Nat := fun l h m =>
  if h.asn = 64496 ∧ m = ⟨64498,[{asn := 64496}],[],l,v4⟩ then some (inner l)
  else if h.asn = 64497 ∧ m = ⟨64498,[{asn := 64497}],[],l,v4⟩ then some (outer l)
  else none

def origins : Demand Nat Nat :=
  {request with
    paths := [[{asn := 64496}],[{asn := 64497}]]
    verifier := directCheck
    sign := directSign}

def sites : Survey ASN :=
  multi.measure {64496,64497,64498,64499} {64496,64497,64498} directSign directCheck
    [⟨{asn := 64496},⟨64498,[{asn := 64496}],[],.pq,v4⟩⟩,
     ⟨{asn := 64497},⟨64498,[{asn := 64497}],[],.pq,v4⟩⟩]
    [⟨64496,64498,generate directSign .dual v4 64498 [{asn := 64496}]⟩]

def plan (t : Nat) := multi.suggest sites [origins] t (multi.pool sites)

theorem silent_exception :
    sites.Valid ∧ sites.mixed = {64498} ∧ sites.required = ∅ ∧
    (multi.bind origins).delivered sites.signers = true ∧
    multi.recheck sites [origins] 0 = false ∧
    (multi.release {silent}).recheck sites [origins] 1 = true ∧
    multi.suggest sites [origins] 0 {direct,route4} = none := by decide +kernel

/- Substitution used only in concrete kernel checks. The executable
planner keeps mathlib's merge sort for ranking and enumerating sets. -/
variable {V : Type} [LinearOrder V]
private def ordered (s : Multiset V) : List V :=
  Quot.liftOn s (List.insertionSort (· ≤ ·)) fun x y eq =>
    ((List.perm_insertionSort (· ≤ ·) x).trans
      (eq.trans (List.perm_insertionSort (· ≤ ·) y).symm)).eq_of_pairwise'
      (List.pairwise_insertionSort _ x) (List.pairwise_insertionSort _ y)
private theorem sorted (s : Finset V) : s.sort (· ≤ ·) = ordered s.val := by
  change s.val.sort (· ≤ ·) = ordered s.val
  generalize s.val = m
  induction m using Quot.inductionOn with
  | _ x => exact List.mergeSort_eq_insertionSort (· ≤ ·) x

theorem backups :
    plan 0 = some {direct,silent} ∧
    plan 1 = some {direct,route4,silent} ∧
    plan 2 = none ∧
    least (multi.pool sites).card (multi.options sites [origins] 0 (multi.pool sites)) = 2 ∧
    cutNumber (multi.pool sites) (multi.options sites [origins] 0 (multi.pool sites)) = 1 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    simp only [plan, Book.suggest, recommend, shortest, Book.options, Book.duties,
      outages, sorted] <;> decide +kernel

theorem direct_trust : multi.TrustedPorts directHistory [origins] := by
  constructor
  · intro h k pk dst older prev n _ _ query
    simp only [directHistory, Message.mk.injEq, List.cons.injEq] at query ⊢
    rcases query with ⟨_,rfl,⟨rfl,rfl⟩,_,_,rfl⟩ | ⟨_,rfl,⟨rfl,rfl⟩,_,_,rfl⟩
    · exact ⟨rfl,rfl,.inl rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,.inr rfl,rfl,rfl⟩
  · intro d hd
    rw [List.mem_singleton.mp hd]
    change Records directHistory directSign
    intro h m seg _ sig
    unfold directSign at sig
    split at sig
    · rename_i guard
      rw [← Option.some.inj sig, guard.2]
      exact ⟨11,.inl ⟨guard.1,rfl,rfl⟩,.inl ⟨rfl,rfl⟩⟩
    · split at sig
      · rename_i guard
        rw [← Option.some.inj sig, guard.2]
        exact ⟨12,.inr ⟨guard.1,rfl,rfl⟩,.inr ⟨rfl,rfl⟩⟩
      · contradiction
  · intro d _ src _
    refine ⟨?_,trust_witness.bindings⟩
    intro v hv n a matchV
    simp [multi] at hv
    rcases hv with rfl | rfl
    · have verified := trust_witness.resources root (by decide) n a matchV
      exact ⟨verified.1,.inl verified.2⟩
    · have authorized : root.Matches n 64496 :=
        ⟨matchV.1,matchV.2.1,matchV.2.2.1,rfl,by decide,by decide⟩
      have verified := trust_witness.resources root (by decide) n 64496 authorized
      exact ⟨verified.1,.inr matchV.2.2.2.1.symm⟩

/-- For every budget in range, the protection thresholds are two
coordinated changes and three changes for the arbitrary-choice guarantee. -/
theorem two_changes {m : ℕ} (limit : m ≤ (multi.pool sites).card) :
    ((∃ X ⊆ multi.pool sites, X.card ≤ m ∧ multi.ProtectedAfter sites directHistory
      [origins] 0 X) ↔ 2 ≤ m) ∧
    ((∀ X ⊆ multi.pool sites, m ≤ X.card → multi.ProtectedAfter sites directHistory
      [origins] 0 X) ↔ 3 ≤ m) := by
  have size : (multi.pool sites).card = 3 := by decide +kernel
  rw [multi.planned_protection_iff (w := sites) direct_trust silent_exception.1
      (Finset.Subset.refl _) limit,
    multi.arbitrary_protection_iff (w := sites) direct_trust silent_exception.1
      (Finset.Subset.refl _) limit,
    backups.2.2.2.1, backups.2.2.2.2, size]
  omega

def afterBackup := multi.release {direct,route4,silent}

theorem certified_backups :
    (afterBackup.survey sites).Valid ∧
      ProtectedService (afterBackup.survey sites) directHistory
        [afterBackup.bind (retire origins)] 1 :=
  multi.suggest_protected direct_trust (w := sites) silent_exception.1
    (U := multi.pool sites) (Finset.Subset.refl _) backups.2.1

/-- The tiny verifier only accepts messages present in the journal.
This discharges the authenticity assumption in this fixture alone. -/
theorem accepted_after_backup {src : ASN} {u : Update Nat} (afi : u.nlri.afi = .ipv4)
    (ok : afterBackup.accepts ⟨src,64498,u.nlri.afi⟩ directCheck u = true) :
    Safe directHistory (afterBackup.session ⟨src,64498,u.nlri.afi⟩) u := by
  refine multi.suggest_inbound (d := origins) (src := src) direct_trust
    backups.2.1 (by simp) afi ?_ ok
  rintro ⟨j,_,_,pk,_,verified,fresh⟩
  change directCheck.verify pk j.msg j.segment.sig = true at verified
  simp only [directCheck, Bool.or_eq_true, decide_eq_true_eq] at verified
  rcases verified with ⟨hp,hm,_⟩ | ⟨hp,hm,_⟩
  · exact fresh (.inl ⟨hp,hm⟩)
  · exact fresh (.inr ⟨hp,hm⟩)

end NetworkPQC.BGP.Sessions.Examples
