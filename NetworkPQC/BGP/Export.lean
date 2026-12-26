import NetworkPQC.BGP.Validation

/-!
# Constructive sender and partial deployment

This is a reference producer for an entire path. 'build' folds the path
from origin to receiver. Each AS sees the older segment list of this lane.
It cannot restore a block that an upstream AS did not send. The admission
theorem is independent of the no-fresh-signature safety premise.
-/

namespace NetworkPQC.BGP.Export

variable {PK S : Type}

/-- Partial signer. A missing credential or unsupported lane returns none.
A fixed signing tape can model randomized signers. -/
abbrev Signer (S : Type) := Lane → Hop → Message S → Option (Segment S)

def add (sign : Signer S) (l : Lane) (n : Prefix) (dst : ASN) (h : Hop) (hs : Path)
    (older : Option (List (Segment S))) : Option (List (Segment S)) := do
  let ss ← older
  let x ← sign l h ⟨dst, h :: hs, ss, l, n⟩
  return x :: ss

def build (sign : Signer S) (l : Lane) (n : Prefix) :
    ASN → Path → Option (List (Segment S))
  | _, [] => some []
  | dst, h :: hs => add sign l n dst h hs (build sign l n h.asn hs)

def generate (sign : Signer S) (emit : Phase) (n : Prefix) (dst : ASN)
    (path : Path) (extra : Nat := 0) : Update S where
  nlri := n
  path := path
  classical := if emit.requires .classical then build sign .classical n dst path else none
  pq := if emit.requires .pq then build sign .pq n dst path else none
  extraBytes := extra

theorem generate_block (sign : Signer S) (emit : Phase) (n : Prefix) (dst : ASN)
    (path : Path) (extra : Nat) (l : Lane) :
    (generate sign emit n dst path extra).block l =
      if emit.requires l then build sign l n dst path else none := by cases l <;> rfl

theorem no_restart (sign : Signer S) (l : Lane) (n : Prefix) (dst : ASN)
    (h : Hop) (hs : Path) : add sign l n dst h hs none = none := rfl

/-- Even arbitrarily many capable downstream signers cannot fill a gap. -/
theorem gap {sign : Signer S} {l : Lane} (n : Prefix) (dst : ASN) (path : Path)
    {h : Hop} (hm : h ∈ path) (missing : ∀ m, sign l h m = none) :
    build sign l n dst path = none := by
  induction path generalizing dst with
  | nil => contradiction
  | cons x xs ih =>
    rw [build]
    rcases List.mem_cons.mp hm with he | he
    · subst x
      cases build sign l n h.asn xs <;> simp [add, missing]
    · rw [ih x.asn he, no_restart]

theorem gap_rejected {c : Crypto PK S} {db : Snapshot PK} {s : Session}
    {sign : Signer S} {l : Lane} {p : Phase} (need : p.requires l = true)
    (emit : Phase) (n : Prefix) (path : Path) (extra : Nat)
    {h : Hop} (hm : h ∈ path) (missing : ∀ m, sign l h m = none) :
    admit c p db s (generate sign emit n s.receiver path extra) = false := by
  apply reject_missing need
  rw [generate_block, gap n _ _ hm missing]
  simp

/-- Local sender-side assumptions for a successful round trip. A key can
be selected by the signer and may differ across lanes or between hops. -/
def CanSign (c : Crypto PK S) (db : Snapshot PK) (sign : Signer S) (l : Lane)
    (h : Hop) : Prop :=
  ∀ (dst : ASN) (hs : Path) (ss : List (Segment S)) (n : Prefix),
    let m : Message S := ⟨dst, h :: hs, ss, l, n⟩
    ∃ seg pk, sign l h m = some seg ∧ 0 < c.size l seg.sig ∧
      (⟨h.asn, seg.ski, pk⟩ : Binding PK) ∈ (db l).keys ∧ c.verify pk m seg.sig = true

theorem build_complete {c : Crypto PK S} {db : Snapshot PK} {sign : Signer S}
    {l : Lane} {path : Path} (cover : ∀ h ∈ path, CanSign c db sign l h)
    (n : Prefix) (dst : ASN) :
    ∃ ss, build sign l n dst path = some ss ∧ ss.length = path.length ∧
      (∀ seg ∈ ss, 0 < c.size l seg.sig) ∧
      ∀ j ∈ jobs l n dst path ss, j.check c (db l).keys = true := by
  induction path generalizing dst with
  | nil => exact ⟨[], rfl, rfl, by simp, by simp [jobs]⟩
  | cons h hs ih =>
    obtain ⟨ss, he, hlen, hpos, hcheck⟩ :=
      ih (fun x hx => cover x (List.mem_cons_of_mem _ hx)) h.asn
    obtain ⟨seg, pk, hsigned, hsize, hk, hv⟩ := cover h List.mem_cons_self dst hs ss n
    refine ⟨seg :: ss, ?_, by simp [hlen], List.forall_mem_cons.mpr ⟨hsize, hpos⟩, ?_⟩
    · simp [build, add, he, hsigned]
    · rw [jobs, List.forall_mem_cons]
      exact ⟨Job.check_iff.mpr ⟨pk, hk, hv⟩, hcheck⟩

/-- Preconditions do not contain any predicate on the completed update.
They speak about session, path, issuer availability and origin data only. -/
structure Ready (c : Crypto PK S) (db : Snapshot PK) (s : Session)
    (sign : Signer S) (emit useAt : Phase) (n : Prefix) (path : Path) : Prop where
  secure : s.bgpsec = true
  localAS : validAS s.receiver = true
  prefixOk : n.wellFormed = true
  ingress : path.head?.map Hop.asn = some s.peer
  hops : path.all Hop.ok = true
  noLoop : s.receiver ∉ expand path
  supported : ∀ l, useAt.requires l = true → emit.requires l = true
  signing : ∀ l, emit.requires l = true → ∀ h ∈ path, CanSign c db sign l h
  trust : ∀ l, useAt.requires l = true → (db l).ready = true ∧
    ∃ v ∈ (db l).vrps, v.Matches n (origin path)

theorem generated_valid {c : Crypto PK S} {db : Snapshot PK} {s : Session}
    {sign : Signer S} {emit useAt : Phase} {n : Prefix} {path : Path}
    (ready : Ready c db s sign emit useAt n path) (extra : Nat) :
    let u := generate sign emit n s.receiver path extra
    WellFormed c s u ∧ ∀ l, useAt.requires l = true → Checked c db s u l := by
  intro u
  have full (l : Lane) (hl : emit.requires l = true) :
      ∃ ss, u.block l = some ss ∧ ss.length = path.length ∧
        (∀ seg ∈ ss, 0 < c.size l seg.sig) ∧
        ∀ j ∈ jobs l n s.receiver path ss, j.check c (db l).keys = true := by
    dsimp only [u]
    rw [generate_block, ite_eq_left hl]
    exact build_complete (ready.signing l hl) _ _
  constructor
  · refine ⟨ready.secure, ready.localAS, ready.prefixOk, rfl, ready.ingress,
      ready.hops, ready.noLoop, ?_, ?_⟩
    · by_cases he : emit.requires .classical = true
      · obtain ⟨ss, hb, -⟩ := full .classical he
        exact Or.inl (Option.isSome_iff_exists.mpr ⟨ss, hb⟩)
      · obtain ⟨ss, hb, -⟩ := full .pq (by cases emit <;> simp_all [Phase.requires])
        exact Or.inr (Option.isSome_iff_exists.mpr ⟨ss, hb⟩)
    · intro l
      by_cases he : emit.requires l = true
      · obtain ⟨ss, hb, hlen, hpos, -⟩ := full l he
        rw [hb, aligned, Bool.and_eq_true]
        exact ⟨decide_eq_true hlen, List.all_eq_true.mpr fun seg hs => decide_eq_true (hpos seg hs)⟩
      · dsimp only [u]
        rw [generate_block, ite_eq_right he]
        rfl
  · intro l hl
    obtain ⟨ss, hb, hlen, -, hcheck⟩ := full l (ready.supported l hl)
    obtain ⟨hr, ho⟩ := ready.trust l hl
    refine ⟨hr, ⟨ss, hb, hlen⟩, ?_, ho⟩
    rw [Update.work, hb, Option.getD_some]
    exact hcheck

/-- Conditional availability for every finite path. This is a local
round-trip theorem. It does not assume that an update is delivered. -/
theorem round_trip_iff {c : Crypto PK S} {db : Snapshot PK} {s : Session}
    {sign : Signer S} {emit useAt : Phase} {n : Prefix} {path : Path}
    (ready : Ready c db s sign emit useAt n path) (extra : Nat) :
    let u := generate sign emit n s.receiver path extra
    admit c useAt db s u = true ↔ u.bytes c ≤ limit s.extended := by
  intro u
  exact ⟨fun h => (admit_iff.mp h).1, fun h => admit_iff.mpr ⟨h, generated_valid ready extra⟩⟩

end NetworkPQC.BGP.Export
