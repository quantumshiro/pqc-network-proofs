import NetworkPQC.BGP.Sessions.Registry
import NetworkPQC.Threshold.Assessment

/-!
# Rechecking the measured signer set under the configured session policies

A single decision procedure uses the same inventory for every candidate
and for the all-ports requirement, including ports outside the paths.
-/

namespace NetworkPQC.BGP.Sessions.Book

open Adoption Deployment Export Placement Rollout Threshold Threshold.Topology

variable {PK S : Type} (b : Book PK) {d : Demand PK S} {ds : List (Demand PK S)}
  {w : Survey ASN} {world : World PK S} {t : ℕ}

/-- The finite lists consumed by the fast cut search. The signer set is
projected only after re-running every suffix's checks under this book. -/
def eligible (d : Demand PK S) : List (List ASN) :=
  (d.paths.filter (protectedPath d.verifier (b.links d.net.afi) d.sign d.emit d.net d.receiver)).map
    fun p => (p.map Hop.asn).filter fun a => decide (a ∉ d.permanent)

theorem eligible_iff (d : Demand PK S) : family (b.eligible d) = (b.bind d).options := by
  have remove (p : Path) :
      ((p.map Hop.asn).filter fun a => decide (a ∉ d.permanent)).toFinset =
        signers p \ d.permanent := by
    ext a
    simp [signers]
  simp only [eligible, family, Demand.options, candidates, bind, List.map_map,
    Function.comp_def, remove]

def recheck (w : Survey ASN) (ds : List (Demand PK S)) (t : ℕ) : Bool :=
  assess (b.survey w) (targets ds) t (ds.map b.eligible)

theorem recheck_iff :
    b.recheck w ds t = true ↔
      targets ds ⊆ (b.survey w).required ∧
      Robust w.signers t (fun live => ∀ d ∈ ds, (b.bind d).delivered live = true) := by
  rw [recheck, assess_iff, Adoption.Ready, secured_iff]
  simp only [Robust, List.forall_mem_map, eligible_iff, Demand.delivered, Placement.service_iff,
    Demand.options]
  rfl

theorem targets_bind (ds : List (Demand PK S)) : targets (ds.map b.bind) = targets ds := by
  simp [targets, bind, Function.comp_def]

/-- For a generated route, trust is needed only at the actual final
port. The database at a key absent from the book can be arbitrary. -/
theorem safe_delivery_iff {live : Finset ASN}
    (disc : Disciplined world .pq) (records : Records world d.sign)
    (trust : ∀ src, (⟨src,d.receiver,d.net.afi⟩ : Port) ∈ b.ports →
      Faithful world .pq (b.db ⟨src,d.receiver,d.net.afi⟩ .pq)) :
    (b.bind d).safe world live ↔ (b.bind d).delivered live = true := by
  rw [Demand.delivered, service, List.any_eq_true]
  constructor
  · rintro ⟨h,hs,member,route,_⟩
    exact ⟨_,member,route⟩
  · rintro ⟨(_|⟨h,hs⟩),member,route⟩
    · contradiction
    refine ⟨h,hs,member,route,?_⟩
    rw [protectedPath, Bool.and_eq_true, traverses, Bool.and_eq_true] at route
    obtain ⟨_,wf,block⟩ := admit_iff.mp route.2.2
    have mem := b.recorded (e := ⟨h.asn,d.receiver,d.net.afi⟩) wf.secure
    obtain ⟨v,hv,hm⟩ := (block .pq route.1).originValid
    refine ⟨wf.peer,wf.noLoop,(trust h.asn mem).resources v hv _ _ hm,?_⟩
    obtain ⟨ss,hb,_⟩ := (block .pq route.1).block
    rw [generate_block] at hb
    split at hb
    · exact build_provenance disc (active_records records _) hb
    · contradiction

structure TrustedPorts (world : World PK S) (ds : List (Demand PK S)) : Prop where
  discipline : Disciplined world .pq
  signatures : ∀ d ∈ ds, Records world d.sign
  origins : ∀ d ∈ ds, ∀ src, (⟨src,d.receiver,d.net.afi⟩ : Port) ∈ b.ports →
    Faithful world .pq (b.db ⟨src,d.receiver,d.net.afi⟩ .pq)

/-- The source of both policy sets and checking sessions is the book.
The safety of arbitrary incoming updates additionally uses 'inbound'. -/
theorem protected_iff (trust : b.TrustedPorts world ds) :
    b.recheck w ds t = true ↔
      ProtectedService (b.survey w) world (ds.map b.bind) t := by
  rw [recheck_iff, ProtectedService, secured_iff, targets_bind]
  simp only [Robust, List.forall_mem_map]
  refine and_congr Iff.rfl (forall_congr' fun failures =>
    forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun d => forall_congr' fun hd => ?_)
  exact (b.safe_delivery_iff trust.discipline (trust.signatures d hd) (trust.origins d hd)).symm

/-- Any admitted input to an in-scope receiver and AFI is covered, even
if its prefix, path and signer set never appeared in the candidate list.
Here the PQ authenticity assumption on external input is essential. -/
theorem rechecked_inbound {src : ASN} {u : Update S}
    (trust : b.TrustedPorts world ds) (result : b.recheck w ds t = true)
    (hd : d ∈ ds) (afi : u.nlri.afi = d.net.afi)
    (auth : ¬FreshAt world d.verifier (b.db ⟨src,d.receiver,u.nlri.afi⟩)
      (b.session ⟨src,d.receiver,u.nlri.afi⟩) u .pq)
    (ok : admit d.verifier (b.policy ⟨src,d.receiver,u.nlri.afi⟩)
      (b.db ⟨src,d.receiver,u.nlri.afi⟩) (b.session ⟨src,d.receiver,u.nlri.afi⟩) u = true) :
    Safe world (b.session ⟨src,d.receiver,u.nlri.afi⟩) u := by
  have record := b.recorded (e := ⟨src,d.receiver,u.nlri.afi⟩) (admit_iff.mp ok).2.1.secure
  refine b.inbound ((secured_iff ..).mpr (b.recheck_iff.mp result).1)
    (mem_targets.mpr ⟨d,hd,rfl⟩) ?_ trust.discipline auth ok
  rw [afi] at record ⊢
  exact trust.origins d hd src record

/-- A local change in the receiver's policy. It neither modifies an
advertisement in flight nor renegotiates the session. -/
def release (X : Finset Port) : Book PK :=
  {b with policy := fun e => if e ∈ X then .pqOnly else b.policy e}

/-- Replaying the same measurements is equivalent to a policy update on
the original survey. The OPEN, check inputs and database are unchanged. -/
theorem measure_release (X : Finset Port) (U I : Finset ASN)
    (sign : Signer S) (c : Crypto PK S) (outgoing : List (Measurement.Signing S))
    (incoming : List (Arrival S)) :
    (b.release X).measure U I sign c outgoing incoming =
      (b.release X).survey (b.measure U I sign c outgoing incoming) := rfl

theorem release_required (X : Finset Port) (w : Survey ASN) :
    (b.survey w).required ⊆ ((b.release X).survey w).required := by
  intro r hr
  obtain ⟨seen,must⟩ := (b.mem_required w r).mp hr
  refine ((b.release X).mem_required w r).mpr ⟨seen,?_⟩
  intro e mem eq
  simp only [release]
  split
  · rfl
  · exact must e mem eq

variable {X : Finset Port} {c : Crypto PK S} {sign : Signer S} {n : Prefix}
  {dst : ASN} {p : Path} {emit : Phase}

theorem relax_required
    (permitted : ∀ e ∈ X, e ∈ b.ports → (b.policy e).requires .pq = true) :
    ((b.release X).survey w).required = (b.survey w).required := by
  apply Finset.Subset.antisymm _ (b.release_required X w)
  intro r hr
  obtain ⟨seen,must⟩ := ((b.release X).mem_required w _).mp hr
  refine (b.mem_required w _).mpr ⟨seen,?_⟩
  intro e mem eq
  by_cases moved : e ∈ X
  · exact permitted e moved mem
  · simpa [release,moved] using must e mem eq

/-- A locally successful dual check already includes a successful PQ
check. This also covers unchanged PQ-only ports. -/
theorem relax_traversal
    (permitted : ∀ e ∈ X, e ∈ b.ports → (b.policy e).requires .pq = true)
    (ok : traverses c (b.links n.afi) sign emit n dst p = true) :
    traverses c ((b.release X).links n.afi) sign emit n dst p = true := by
  induction p generalizing dst with
  | nil => rfl
  | cons h hs ih =>
    rw [traverses, Bool.and_eq_true] at ok ⊢
    refine ⟨ih ok.1,?_⟩
    let e : Port := ⟨h.asn,dst,n.afi⟩
    change admit c ((b.release X).policy e) (b.db e) (b.session e)
      (generate sign emit n dst (h :: hs) (b.extra e)) = true
    simp only [release]
    split
    · next moved =>
      obtain ⟨sz,wf,blocks⟩ := admit_iff.mp ok.2
      refine admit_iff.mpr ⟨sz,wf,?_⟩
      rintro (_|_) need
      · contradiction
      · exact blocks .pq (permitted e moved (b.recorded wf.secure))
    · exact ok.2

/-- At fixed emissions and fixed signing availability, moving any subset
of dual ports to PQ-only preserves the guarantee for *every* loss set. -/
theorem relax_preserves
    (permitted : ∀ e ∈ X, e ∈ b.ports → (b.policy e).requires .pq = true)
    (ok : b.recheck w ds t = true) :
    (b.release X).recheck w ds t = true := by
  obtain ⟨guarded,live⟩ := b.recheck_iff.mp ok
  refine (recheck_iff ..).mpr ⟨Finset.Subset.trans guarded (b.release_required X w),?_⟩
  intro bad sub size d member
  have old := live bad sub size d member
  rw [Demand.delivered, service, List.any_eq_true] at old ⊢
  obtain ⟨(_|⟨h,hs⟩),mem,good⟩ := old
  · contradiction
  rw [protectedPath, Bool.and_eq_true] at good
  refine ⟨h :: hs,mem,Bool.and_eq_true _ _ |>.mpr ⟨?_, b.relax_traversal permitted good.2⟩⟩
  change ((b.release X).policy ⟨h.asn,d.receiver,d.net.afi⟩).requires .pq = true
  simp only [release]
  split
  · rfl
  · exact good.1

end NetworkPQC.BGP.Sessions.Book
