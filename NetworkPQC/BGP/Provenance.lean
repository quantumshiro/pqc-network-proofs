import NetworkPQC.BGP.Validation

/-!
# From successful validation to AS-path provenance

The specification 'Safe' contains no cryptography, parser, validation result
or migration phase. It refers to the resource holder's authorization and to
AS-level export intentions. For a dishonest AS we make no claim about intent.
-/

namespace NetworkPQC.BGP

variable {PK S : Type}

/-- At the outermost hop the target is the local AS. Further in, it is the
AS of the immediately newer segment. -/
def target (dst : ASN) (newer : Path) : ASN :=
  (newer.getLast?.map Hop.asn).getD dst

@[simp] theorem target_nil (dst : ASN) : target dst [] = dst := rfl

@[simp] theorem target_cons (dst : ASN) (h : Hop) (hs : Path) :
    target dst (h :: hs) = target h.asn hs := by
  cases hs with
  | nil => rfl
  | cons x xs =>
    simp only [target, List.getLast?_cons_cons,
      List.getLast?_eq_some_getLast (List.cons_ne_nil x xs)]
    rfl

/-- Positional correspondence, including the *whole* older signature list.
A repeated ASN does not merge two positions. -/
theorem job_at_cut (l : Lane) (n : Prefix) (dst : ASN) (newer : Path)
    (h : Hop) (older : Path) (ss : List (Segment S))
    (hlen : ss.length = (newer ++ h :: older).length) :
    ∃ left seg right, ss = left ++ seg :: right ∧ left.length = newer.length ∧
      right.length = older.length ∧
      (⟨h.asn, ⟨target dst newer, h :: older, right, l, n⟩, seg⟩ : Job S) ∈
        jobs l n dst (newer ++ h :: older) ss := by
  induction newer generalizing dst ss with
  | nil =>
    cases ss with
    | nil => simp at hlen
    | cons seg right =>
      exact ⟨[], seg, right, rfl, rfl, by simpa using hlen, by simp [jobs]⟩
  | cons x xs ih =>
    cases ss with
    | nil => simp at hlen
    | cons a as' =>
      obtain ⟨left, seg, right, he, hleft, hr, hj⟩ :=
        ih x.asn as' (by simpa only [List.cons_append, List.length_cons,
          Nat.succ.injEq] using hlen)
      exact ⟨a :: left, seg, right, by simp [he], by simp [hleft], hr,
        by simp only [List.cons_append, jobs, target_cons]; exact List.mem_cons_of_mem _ hj⟩

/-- This world is *not* supplied to the verifier. 'queried' records signing
inputs, not (input, signature) pairs. Ordinary EUF-CMA freshness suffices. -/
structure World (PK S : Type) where
  honest : ASN → Prop
  licensed : Prefix → ASN → Prop
  owns : Lane → ASN → SKI → PK → Prop
  queried : PK → Message S → Prop
  sent : ASN → ASN → Prefix → Path → Prop

/-- Every honest speaker authorized the *exact suffix*, target and prefix.
'earlier' here refers to list order, nearest the verifying router first. -/
def Provenance (w : World PK S) (dst : ASN) (n : Prefix) (path : Path) : Prop :=
  ∀ (earlier : Path) (h : Hop) (older : Path), path = earlier ++ h :: older →
    w.honest h.asn → w.sent h.asn (target dst earlier) n (h :: older)

structure Safe (w : World PK S) (s : Session) (u : Update S) : Prop where
  peer : u.path.head?.map Hop.asn = some s.peer
  loopFreeHere : s.receiver ∉ expand u.path
  licensed : w.licensed u.nlri (origin u.path)
  provenance : Provenance w s.receiver u.nlri u.path

/-- Explicit boundary to externally validated RPKI data. -/
structure Faithful (w : World PK S) (l : Lane) (v : View PK) : Prop where
  resources : ∀ x ∈ v.vrps, ∀ n a, x.Matches n a → w.licensed n a
  bindings : ∀ b ∈ v.keys, w.owns l b.asn b.ski b.key

/-- A signing query on an honest router key records an export intention.
This does not require that the packet was delivered or the route is fresh. -/
def Disciplined (w : World PK S) (l : Lane) : Prop :=
  ∀ (h : Hop) k pk dst older prev n, w.honest h.asn → w.owns l h.asn k pk →
    w.queried pk ⟨dst, h :: older, prev, l, n⟩ → w.sent h.asn dst n (h :: older)

/-- A *presented* verification success under a listed honest-AS key, on
a message never submitted under that key. We never assume that every
mathematically valid signature in existence has been logged. -/
def FreshAt (w : World PK S) (c : Crypto PK S) (db : Snapshot PK)
    (s : Session) (u : Update S) (l : Lane) : Prop :=
  ∃ j ∈ u.work s.receiver l, w.honest j.signer ∧
    ∃ pk, (⟨j.signer, j.segment.ski, pk⟩ : Binding PK) ∈ (db l).keys ∧
      c.verify pk j.msg j.segment.sig = true ∧ ¬w.queried pk j.msg

/-- A cut in an accepted block yields a concrete matching key and a verified
signature, not just a boolean flag for that block. -/
theorem Checked.at_cut {c : Crypto PK S} {db : Snapshot PK} {s : Session}
    {u : Update S} {l : Lane} (hc : Checked c db s u l)
    (newer : Path) (h : Hop) (older : Path) (he : u.path = newer ++ h :: older) :
    ∃ (prev : List (Segment S)) (seg : Segment S) (pk : PK),
      let m : Message S := ⟨target s.receiver newer, h :: older, prev, l, u.nlri⟩
      ⟨h.asn, m, seg⟩ ∈ u.work s.receiver l ∧
      (⟨h.asn, seg.ski, pk⟩ : Binding PK) ∈ (db l).keys ∧
      c.verify pk m seg.sig = true := by
  obtain ⟨ss, hb, hlen⟩ := hc.block
  obtain ⟨_, seg, prev, _, _, _, hj⟩ :=
    job_at_cut l u.nlri s.receiver newer h older ss (he ▸ hlen)
  have hm : (⟨h.asn, ⟨target s.receiver newer, h :: older, prev, l, u.nlri⟩, seg⟩ : Job S)
      ∈ u.work s.receiver l := by
    simp only [Update.work, hb, he, Option.getD_some]
    exact hj
  obtain ⟨pk, hk, hv⟩ := Job.check_iff.mp (hc.jobs _ hm)
  exact ⟨prev, seg, pk, hm, hk, hv⟩

theorem checked_safe {w : World PK S} {c : Crypto PK S} {db : Snapshot PK}
    {s : Session} {u : Update S} {l : Lane} (wf : WellFormed c s u)
    (hc : Checked c db s u l) (trust : Faithful w l (db l))
    (discipline : Disciplined w l) (auth : ¬FreshAt w c db s u l) : Safe w s u := by
  obtain ⟨v, hv, hm⟩ := hc.originValid
  refine ⟨wf.peer, wf.noLoop, trust.resources v hv _ _ hm, ?_⟩
  intro newer h older he honest
  obtain ⟨prev, seg, pk, hj, hk, hv⟩ := hc.at_cut newer h older he
  apply discipline h seg.ski pk _ _ prev _ honest (trust.bindings _ hk)
  exact Classical.byContradiction fun hq => auth ⟨_, hj, honest, pk, hk, hv, hq⟩

/-- Compositional safety. No hypothesis about any other lane is needed. -/
theorem protected_safe {w : World PK S} {c : Crypto PK S} {db : Snapshot PK}
    {s : Session} {u : Update S} {p : Phase} {l : Lane}
    (ha : admit c p db s u = true) (needed : p.requires l = true)
    (trust : Faithful w l (db l)) (discipline : Disciplined w l)
    (auth : ¬FreshAt w c db s u l) : Safe w s u := by
  obtain ⟨-, hw, h⟩ := admit_iff.mp ha
  exact checked_safe hw (h l needed) trust discipline auth

/-- The PQ guarantee is independent of every classical cryptographic
assumption, including the faithfulness of the classical snapshot. -/
theorem pq_safe {w : World PK S} {c : Crypto PK S} {db : Snapshot PK}
    {s : Session} {u : Update S} {p : Phase}
    (ha : admit c p db s u = true) (hp : p ≠ .legacy)
    (trust : Faithful w .pq (db .pq)) (discipline : Disciplined w .pq)
    (auth : ¬FreshAt w c db s u .pq) : Safe w s u :=
  checked_safe (admit_iff.mp ha).2.1 (admit_pq hp ha) trust discipline auth

/-- Without assuming unforgeability, every required lane must exhibit a
failure for an unsafe import. Thus in dual mode it takes failures in both.
A shared trust-root failure can affect both sides at once. -/
theorem unsafe_requires_failures {w : World PK S} {c : Crypto PK S}
    {db : Snapshot PK} {s : Session} {u : Update S} {p : Phase}
    (ha : admit c p db s u = true) (bad : ¬Safe w s u) :
    ∀ l, p.requires l = true →
      ¬Faithful w l (db l) ∨ ¬Disciplined w l ∨ FreshAt w c db s u l := by
  intro l hl
  by_cases ht : Faithful w l (db l)
  · by_cases hd : Disciplined w l
    · exact Or.inr (Or.inr (Classical.byContradiction fun hf =>
        bad (protected_safe ha hl ht hd hf)))
    · exact Or.inr (Or.inl hd)
  · exact Or.inl ht

end NetworkPQC.BGP
