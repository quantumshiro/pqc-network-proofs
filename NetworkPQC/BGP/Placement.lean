import NetworkPQC.BGP.Deployment
import NetworkPQC.Threshold.Topology

/-!
# From actual generated BGPsec updates to a coverage problem

'active' varies PQ signing capability. Other link parameters, databases
and signing tapes stay fixed. The final receiver is already enforcing PQ.
We count AS identities, not routers, pCount repetitions or signatures.
-/

namespace NetworkPQC.BGP.Placement

open Export Deployment Threshold Threshold.Topology

variable {PK S : Type} {D : Finset ASN} {path : Path}

def signers (p : Path) : Finset ASN := (p.map Hop.asn).toFinset

theorem covers_iff : signers path ⊆ D ↔ ∀ h ∈ path, h.asn ∈ D := by
  constructor
  · intro sub h mem
    exact sub (List.mem_toFinset.mpr (List.mem_map.mpr ⟨h, mem, rfl⟩))
  · intro all v hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    exact all x hx

/-- A necessary condition on *arbitrary incoming data*, independent of
the reference producer. A protected acceptance entails an eligible PQ
key for every AS on the path, including every repeated occurrence. -/
theorem admitted_subset {c : Crypto PK S} {p : Phase} {db : Snapshot PK}
    {s : Session} {u : Update S}
    (ha : admit c p db s u = true) (need : p.requires .pq = true)
    (keyset : ∀ b ∈ (db .pq).keys, b.asn ∈ D) :
    signers u.path ⊆ D := by
  have checked := (admit_iff.mp ha).2.2 .pq need
  apply covers_iff.mpr
  intro h hm
  obtain ⟨a, b, he⟩ := List.append_of_mem hm
  obtain ⟨_, _, _, _, hk, _⟩ := checked.at_cut a h b he
  exact keyset _ hk

theorem too_few_rejected {c : Crypto PK S} {p : Phase} {db : Snapshot PK}
    {s : Session} {u : Update S}
    (need : p.requires .pq = true) (keyset : ∀ b ∈ (db .pq).keys, b.asn ∈ D)
    (short : D.card < (signers u.path).card) :
    admit c p db s u = false :=
  Bool.eq_false_iff.mpr fun ha => short.not_ge (Finset.card_le_card (admitted_subset ha need keyset))

def active (D : Finset ASN) (sign : Signer S) : Signer S := fun l h m =>
  if l = .pq ∧ h.asn ∉ D then none else sign l h m

theorem build_eq (cover : signers path ⊆ D) (sign : Signer S) (l : Lane)
    (n : Prefix) (dst : ASN) :
    build (active D sign) l n dst path = build sign l n dst path := by
  rw [covers_iff] at cover
  induction path generalizing dst with
  | nil => rfl
  | cons h hs ih =>
    obtain ⟨here, rest⟩ := List.forall_mem_cons.mp cover
    rw [build, build, ih rest]
    simp [add, active, here]

theorem traverses_eq (cover : signers path ⊆ D) (c : Crypto PK S)
    (links : Links PK) (sign : Signer S) (emit : Phase) (n : Prefix) (dst : ASN) :
    traverses c links (active D sign) emit n dst path =
      traverses c links sign emit n dst path := by
  induction path generalizing dst with
  | nil => rfl
  | cons h hs ih =>
    have rest : signers hs ⊆ D := covers_iff.mpr (List.forall_mem_cons.mp (covers_iff.mp cover)).2
    simp only [traverses, ih rest, generate, build_eq cover]

/-- Only count end-to-end traversals terminating in a PQ-enforcing session.
The empty path is not an advertisement. -/
def protectedPath (c : Crypto PK S) (links : Links PK) (sign : Signer S)
    (emit : Phase) (n : Prefix) (dst : ASN) : Path → Bool
  | [] => false
  | h :: hs => (links h.asn dst).phase.requires .pq &&
      traverses c links sign emit n dst (h :: hs)

theorem protectedPath_iff (D : Finset ASN) (c : Crypto PK S) (links : Links PK)
    (sign : Signer S) (emit : Phase) (n : Prefix) (dst : ASN) (p : Path) :
    protectedPath c links (active D sign) emit n dst p = true ↔
      protectedPath c links sign emit n dst p = true ∧ signers p ⊆ D := by
  cases p with
  | nil => simp [protectedPath]
  | cons h hs =>
    simp only [protectedPath, Bool.and_eq_true]
    by_cases cover : signers (h :: hs) ⊆ D
    · rw [traverses_eq cover]
      simp [cover]
    constructor
    · rintro ⟨need, ok⟩
      rw [covers_iff] at cover
      push Not at cover
      obtain ⟨x, hx, missing⟩ := cover
      have fail := gap_rejected (c := c) (db := (links h.asn dst).db)
        (s := (links h.asn dst).session dst h.asn) (sign := active D sign)
        need emit n (h :: hs) (links h.asn dst).extra hx (by simp [active, missing])
      rw [traverses, Bool.and_eq_true] at ok
      exact False.elim (Bool.false_ne_true (fail.symm.trans ok.2))
    · exact fun h => False.elim (cover h.2)

/-- Removing permanently provisioned identities gives exactly the
remaining choices. Baseline feasibility includes every link's admission
and length checks, even when the final receiver supports large updates. -/
def candidates (c : Crypto PK S) (links : Links PK) (sign : Signer S)
    (emit : Phase) (n : Prefix) (dst : ASN) (fixed : Finset ASN) (paths : List Path) :
    Finset (Finset ASN) :=
  ((paths.filter (protectedPath c links sign emit n dst)).map
    (fun p => signers p \ fixed)).toFinset

def service (c : Crypto PK S) (links : Links PK) (sign : Signer S)
    (emit : Phase) (n : Prefix) (dst : ASN) (fixed : Finset ASN) (paths : List Path)
    (D : Finset ASN) : Bool :=
  paths.any (protectedPath c links (active (fixed ∪ D) sign) emit n dst)

variable {c : Crypto PK S} {links : Links PK} {sign : Signer S}
  {emit : Phase} {n : Prefix} {dst : ASN} {fixed U : Finset ASN} {paths : List Path}

theorem service_iff :
    service c links sign emit n dst fixed paths D = true ↔
      Available (candidates c links sign emit n dst fixed paths) D := by
  rw [service, List.any_eq_true]
  constructor
  · rintro ⟨p, hp, ok⟩
    obtain ⟨feasible, sub⟩ := (protectedPath_iff ..).mp ok
    refine ⟨_, List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨p, List.mem_filter.mpr ⟨hp, feasible⟩, rfl⟩), ?_⟩
    intro v hv
    obtain ⟨hs, hf⟩ := Finset.mem_sdiff.mp hv
    exact (Finset.mem_union.mp (sub hs)).resolve_left hf
  · rintro ⟨s, hs, cover⟩
    obtain ⟨p, mem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
    obtain ⟨hp, feasible⟩ := List.mem_filter.mp mem
    refine ⟨p, hp, (protectedPath_iff ..).mpr ⟨feasible, ?_⟩⟩
    intro v hv
    apply Finset.mem_union.mpr
    exact or_iff_not_imp_left.mpr fun hf => cover (Finset.mem_sdiff.mpr ⟨hv, hf⟩)

/-- A count-only requirement on *any* placement. The path family must
contain only signers in the population, after subtracting fixed signers. -/
theorem arbitrary_placement_iff {m : Nat} (hm : m ≤ U.card)
    (sub : ∀ p ∈ candidates c links sign emit n dst fixed paths, p ⊆ U) :
    (∀ D ⊆ U, m ≤ D.card → service c links sign emit n dst fixed paths D = true) ↔
      U.card - m < cutNumber U (candidates c links sign emit n dst fixed paths) := by
  simp only [service_iff]
  exact placement_iff sub hm

/-- Exact concurrent maintenance limit from the *currently deployed* set.
This result does not require all signers to be deployed initially. -/
theorem simultaneous_iff {t : Nat} (ht : t ≤ D.card) :
    (∀ B ⊆ D, B.card ≤ t → service c links sign emit n dst fixed paths (D \ B) = true) ↔
      t < cutNumber D ((candidates c links sign emit n dst fixed paths).filter (· ⊆ D)) := by
  simp only [service_iff]
  exact Topology.maintenance_iff ht

/-- Witness for end-to-end service: an actual generated route reaches
the final session with PQ evidence and has the independent safety property. -/
def SafeService (w : World PK S) (c : Crypto PK S) (links : Links PK) (sign : Signer S)
    (emit : Phase) (n : Prefix) (dst : ASN) (fixed : Finset ASN) (paths : List Path)
    (D : Finset ASN) : Prop :=
  ∃ h hs, h :: hs ∈ paths ∧
    let l := links h.asn dst
    let capable := active (fixed ∪ D) sign
    protectedPath c links capable emit n dst (h :: hs) = true ∧
    Safe w (l.session dst h.asn) (generate capable emit n dst (h :: hs) l.extra)

/-- A generated PQ signature is attributed to its precise export by
a sender-side obligation, with no unforgeability assumption on other inputs. -/
def Records (w : World PK S) (sign : Signer S) : Prop :=
  ∀ h (m : Message S) seg, w.honest h.asn → sign .pq h m = some seg →
    ∃ pk, w.owns .pq h.asn seg.ski pk ∧ w.queried pk m

theorem active_records {w : World PK S} (record : Records w sign) (D : Finset ASN) :
    Records w (active D sign) := by
  intro h m seg honest hs
  unfold active at hs
  split at hs
  · contradiction
  · exact record h m seg honest hs

theorem build_provenance {w : World PK S} (discipline : Disciplined w .pq)
    (record : Records w sign) {ss : List (Segment S)}
    (hb : build sign .pq n dst path = some ss) : Provenance w dst n path := by
  induction path generalizing dst ss with
  | nil => intro a h b he; simp at he
  | cons h hs ih =>
    rw [build] at hb
    cases ht : build sign .pq n h.asn hs with
    | none => rw [ht, no_restart] at hb; contradiction
    | some tail =>
      let m : Message S := ⟨dst, h :: hs, tail, .pq, n⟩
      cases hsigned : sign .pq h m with
      | none =>
        rw [ht] at hb
        simp [add, show sign .pq h ⟨dst, h :: hs, tail, .pq, n⟩ = none from hsigned] at hb
      | some seg =>
        change EveryHop _ _ (fun d x xs => w.honest x.asn → w.sent x.asn d n (x :: xs))
        rw [every_cons]
        refine ⟨fun honest => ?_, ih ht⟩
        obtain ⟨pk, owns, asked⟩ := record h m seg honest hsigned
        exact discipline h seg.ski pk dst hs tail n honest owns asked

/-- For locally generated candidates, sender records and accurate origin
data suffice. The general incoming-packet theorem 'pq_safe' instead charges
unlogged verification successes. -/
theorem safe_service_iff {w : World PK S} (discipline : Disciplined w .pq)
    (record : Records w sign)
    (origins : ∀ src, Faithful w .pq ((links src dst).db .pq)) :
    SafeService w c links sign emit n dst fixed paths D ↔
      service c links sign emit n dst fixed paths D = true := by
  rw [service, List.any_eq_true]
  constructor
  · rintro ⟨h, hs, mem, ok, -⟩
    exact ⟨_, mem, ok⟩
  · rintro ⟨(_|⟨h, hs⟩), mem, ok⟩
    · contradiction
    refine ⟨h, hs, mem, ok, ?_⟩
    rw [protectedPath, Bool.and_eq_true, traverses, Bool.and_eq_true] at ok
    have wf := (admit_iff.mp ok.2.2).2.1
    have good := (admit_iff.mp ok.2.2).2.2 .pq ok.1
    obtain ⟨v, hv, hm⟩ := good.originValid
    refine ⟨wf.peer, wf.noLoop, (origins h.asn).resources v hv _ _ hm, ?_⟩
    obtain ⟨ss, hb, -⟩ := good.block
    rw [generate_block] at hb
    split at hb
    · exact build_provenance discipline (active_records record _) hb
    · contradiction

theorem safe_simultaneous_iff {w : World PK S} (discipline : Disciplined w .pq)
    (record : Records w sign)
    (origins : ∀ src, Faithful w .pq ((links src dst).db .pq))
    {t : Nat} (ht : t ≤ D.card) :
    Robust D t (SafeService w c links sign emit n dst fixed paths) ↔
      t < cutNumber D ((candidates c links sign emit n dst fixed paths).filter (· ⊆ D)) := by
  unfold Robust
  simp only [safe_service_iff discipline record origins]
  exact simultaneous_iff ht

end NetworkPQC.BGP.Placement
