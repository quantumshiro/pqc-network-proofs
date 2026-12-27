import NetworkPQC.BGP.Sessions.Service

/-!
# Exact session dependencies of a PQ-only cutover

At fixed link and trust state, a successfully generated PQ-only path
requires PQ-only acceptance on each suffix. Isolate the receiving
policies that must change from the other causes of rejection.
-/

namespace NetworkPQC.BGP.Sessions

open Adoption Deployment Export Placement Rollout Threshold Threshold.Topology Finset

variable {PK S : Type}

/-- Evaluate retirement at the sender as one transition of the entire
profile for this request, never by removing blocks from forwarded traffic. -/
def retire (d : Demand PK S) : Demand PK S := {d with emit := .pqOnly}

theorem retire_targets (ds : List (Demand PK S)) :
    targets (ds.map retire) = targets ds := by
  simp [targets,retire,Function.comp_def]

namespace Book

variable (b : Book PK) {X : Finset Port} {n : Prefix} {c : Crypto PK S}
  {sign : Signer S} {dst : ASN} {p : Path}

def allPQ : Book PK := {b with policy := fun _ => .pqOnly}

/-- Ports needing a policy change before they accept a PQ-only offer.
Both classical-only and dual-requirement policies are blockers. -/
def need (e : Port) : Finset Port := if b.policy e = .pqOnly then ∅ else {e}

def blockers (afi : AFI) : ASN → Path → Finset Port
  | _, [] => ∅
  | r, h :: hs => b.need ⟨h.asn,r,afi⟩ ∪ blockers afi h.asn hs

theorem need_iff (e : Port) :
    (b.release X).policy e = .pqOnly ↔ b.need e ⊆ X := by
  by_cases old : b.policy e = .pqOnly <;> simp [release,need,old]

def accepts (e : Port) (c : Crypto PK S) (u : Update S) : Bool :=
  admit c (b.policy e) (b.db e) (b.session e) u

theorem release_accepts_iff {u : Update S} (e : Port)
    (pure : u.block .classical = none) :
    (b.release X).accepts e c u = true ↔
      b.allPQ.accepts e c u = true ∧ b.need e ⊆ X := by
  rw [← need_iff]
  change admit c ((b.release X).policy e) (b.db e) (b.session e) u = true ↔
    admit c .pqOnly (b.db e) (b.session e) u = true ∧ (b.release X).policy e = .pqOnly
  cases (b.release X).policy e with
  | pqOnly => simp
  | legacy | dual => rw [reject_missing (l := .classical) rfl pure]; simp

theorem release_traverses_iff :
    traverses c ((b.release X).links n.afi) sign .pqOnly n dst p = true ↔
    traverses c (b.allPQ.links n.afi) sign .pqOnly n dst p = true ∧
      b.blockers n.afi dst p ⊆ X := by
  induction p generalizing dst with
  | nil => simp [traverses, blockers]
  | cons h hs ih =>
    let e : Port := ⟨h.asn,dst,n.afi⟩
    let u := generate sign .pqOnly n dst (h :: hs) (b.extra e)
    simp only [traverses, Bool.and_eq_true,
      blockers, union_subset_iff, ih]
    have pass := b.release_accepts_iff (c := c) (X := X) (u := u) e rfl
    change ((_ ∧ _) ∧ (b.release X).accepts e c u = true) ↔
      (_ ∧ b.allPQ.accepts e c u = true) ∧ b.need e ⊆ X ∧ _
    rw [pass]
    tauto

private theorem pure_protected {h : Hop} {hs : Path} :
    protectedPath c (b.links n.afi) sign .pqOnly n dst (h :: hs) = true ↔
      traverses c (b.links n.afi) sign .pqOnly n dst (h :: hs) = true := by
  rw [protectedPath, Bool.and_eq_true]
  refine ⟨And.right,fun ok => ⟨?_,ok⟩⟩
  obtain ⟨_,pass⟩ := Bool.and_eq_true _ _ |>.mp ok
  have comp := Transition.must_offer (s := b.session ⟨h.asn,dst,n.afi⟩)
    (emit := .pqOnly) (path := h :: hs) (n := n) (sign := sign) pass
  have eq := ((Transition.compatible_iff _ _).mp comp).resolve_left (by decide)
  rw [← eq]
  rfl

theorem release_protected_iff :
    protectedPath c ((b.release X).links n.afi) sign .pqOnly n dst p = true ↔
    protectedPath c (b.allPQ.links n.afi) sign .pqOnly n dst p = true ∧
      b.blockers n.afi dst p ⊆ X := by
  cases p with
  | nil => simp [protectedPath]
  | cons h hs => rw [pure_protected, pure_protected, release_traverses_iff]

/-- A path that fails even when every port accepts PQ alone is excluded.
The test includes actual signer availability after a specific outage. -/
def routes (d : Demand PK S) (live : Finset ASN) : Family Port :=
  let producer := active (d.permanent ∪ live) d.sign
  ((d.paths.filter (protectedPath d.verifier (b.allPQ.links d.net.afi) producer
    .pqOnly d.net d.receiver)).map (b.blockers d.net.afi d.receiver)).toFinset

theorem routes_iff (d : Demand PK S) (live : Finset ASN) :
    Available (b.routes d live) X ↔
      ((b.release X).bind (retire d)).delivered live = true := by
  simp only [routes, Available, List.mem_toFinset, List.mem_map, List.mem_filter,
    Demand.delivered, bind, retire, service, List.any_eq_true, release_protected_iff]
  constructor
  · rintro ⟨_,⟨p,⟨hp,good⟩,rfl⟩,cover⟩
    exact ⟨p,hp,good,cover⟩
  · rintro ⟨p,hp,good,cover⟩
    exact ⟨_,⟨p,⟨hp,good⟩,rfl⟩,cover⟩

/-- Even a silent exception outside the chosen route prevents a guarantee
for every incoming update to a target. -/
def exceptions (R : Finset ASN) : Finset Port :=
  b.ports.toFinset.filter fun e => e.dst ∈ R ∧ (b.policy e).requires .pq = false

theorem release_required_iff (R : Finset ASN) (w : Survey ASN) :
    R ⊆ ((b.release X).survey w).required ↔
      R ⊆ (b.survey w).receivers ∧ b.exceptions R ⊆ X := by
  constructor
  · intro ok
    refine ⟨fun r hr => (b.mem_receivers w r).mpr
      ((((b.release X).mem_required w r).mp (ok hr)).1),?_⟩
    intro e he
    obtain ⟨mem,tar,legacy⟩ := mem_filter.mp he
    have pass := (((b.release X).mem_required w _).mp (ok tar)).2 e
      (List.mem_toFinset.mp mem) rfl
    by_contra outside
    simp [release,outside,legacy] at pass
  · rintro ⟨seen,changed⟩ r hr
    refine ((b.release X).mem_required w r).mpr ⟨(b.mem_receivers w r).mp (seen hr),?_⟩
    intro e he eq
    simp only [release]
    split
    · rfl
    · next outside =>
      exact Bool.eq_true_of_not_eq_false (fun old => outside
        (changed (mem_filter.mpr ⟨List.mem_toFinset.mpr he,eq ▸ hr,old⟩)))

end Book

end NetworkPQC.BGP.Sessions
