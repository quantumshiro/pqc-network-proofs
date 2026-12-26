import NetworkPQC.BGP.Model

/-!
# Standard block disjunction versus a protected import policy

'baseline' models the block-selection logic of RFC 8205 for this restricted
profile. 'admit' is a stricter local installation policy. It never treats a
missing suite as a request for a less strict phase.
-/

namespace NetworkPQC.BGP

variable {PK S : Type}

/-- Check even an unused block. The two-byte upper bounds will also
follow from the bound on the whole UPDATE. -/
def aligned (hops : Nat) (size : S → Nat) : Option (List (Segment S)) → Bool
  | none => true
  | some ss => decide (ss.length = hops) && ss.all (fun s => decide (0 < size s.sig))

def layout (c : Crypto PK S) (s : Session) (u : Update S) : Bool :=
  s.bgpsec && validAS s.receiver && u.nlri.wellFormed && !u.asPathPresent &&
    decide (u.path.head?.map Hop.asn = some s.peer) &&
    u.path.all Hop.ok && u.path.all (fun h => decide (s.receiver ≠ h.asn)) &&
    (u.classical.isSome || u.pq.isSome) &&
    aligned u.path.length (c.size .classical) u.classical &&
    aligned u.path.length (c.size .pq) u.pq

structure WellFormed (c : Crypto PK S) (s : Session) (u : Update S) : Prop where
  secure : s.bgpsec = true
  receiver : validAS s.receiver = true
  net : u.nlri.wellFormed = true
  exclusive : u.asPathPresent = false
  peer : u.path.head?.map Hop.asn = some s.peer
  hops : u.path.all Hop.ok = true
  noLoop : s.receiver ∉ expand u.path
  present : u.classical.isSome = true ∨ u.pq.isSome = true
  blocks : ∀ l, aligned u.path.length (c.size l) (u.block l) = true

theorem layout_iff {c : Crypto PK S} {s : Session} {u : Update S} :
    layout c s u = true ↔ WellFormed c s u := by
  simp only [layout, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    Bool.or_eq_true, and_assoc]
  constructor
  · rintro ⟨hs, hr, hn, hx, hp, hh, hl, hb, hc, hq⟩
    refine ⟨hs, hr, hn, hx, hp, hh, ?_, hb, ?_⟩
    · intro loop
      obtain ⟨h, hm, he⟩ := (mem_expand_iff hh).mp loop
      exact of_decide_eq_true (List.all_eq_true.mp hl h hm) he
    · rintro (_|_) <;> assumption
  · intro h
    refine ⟨h.secure, h.receiver, h.net, h.exclusive, h.peer, h.hops, ?_, h.present,
      h.blocks .classical, h.blocks .pq⟩
    exact List.all_eq_true.mpr fun x hx => decide_eq_true fun he =>
      h.noLoop ((mem_expand_iff h.hops).mpr ⟨x, hx, he⟩)

theorem WellFormed.nonempty {c : Crypto PK S} {s : Session} {u : Update S}
    (h : WellFormed c s u) : u.path ≠ [] := by
  intro hempty
  have := h.peer
  simp [hempty] at this

def verified (c : Crypto PK S) (db : Snapshot PK) (s : Session)
    (u : Update S) (l : Lane) : Bool :=
  (u.block l).isSome && (u.work s.receiver l).all (·.check c (db l).keys)

def evidence (c : Crypto PK S) (db : Snapshot PK) (s : Session)
    (u : Update S) (l : Lane) : Bool :=
  (db l).ready && verified c db s u l &&
    decide (rov (db l).vrps u.nlri (origin u.path) = .valid)

def admit (c : Crypto PK S) (p : Phase) (db : Snapshot PK) (s : Session)
    (u : Update S) : Bool :=
  decide (u.bytes c ≤ limit s.extended) && layout c s u && p.passes (evidence c db s u)

structure Checked (c : Crypto PK S) (db : Snapshot PK) (s : Session)
    (u : Update S) (l : Lane) : Prop where
  ready : (db l).ready = true
  block : ∃ ss, u.block l = some ss ∧ ss.length = u.path.length
  jobs : ∀ j ∈ u.work s.receiver l, j.check c (db l).keys = true
  originValid : ∃ v ∈ (db l).vrps, v.Matches u.nlri (origin u.path)

/-- Lift a property of individual successful checks to all segments in
the aligned block. In particular, size bounds need only hold on valid
signatures, not on every malformed byte string a receiver could see. -/
theorem Checked.segments {c : Crypto PK S} {db : Snapshot PK} {s : Session}
    {u : Update S} {l : Lane} (hc : Checked c db s u l)
    {ss : List (Segment S)} (hb : u.block l = some ss)
    (P : S → Prop)
    (ok : ∀ pk m σ, m.lane = l → c.verify pk m σ = true → P σ) :
    ∀ z ∈ ss, P z.sig := by
  obtain ⟨ts, ht, hlen⟩ := hc.block
  rw [hb] at ht
  cases ht
  have hj := hc.jobs
  rw [Update.work, hb, Option.getD_some] at hj
  generalize s.receiver = dst at hj
  generalize u.path = path at hj hlen
  clear hc hb
  induction path generalizing ss dst with
  | nil =>
    simp at hlen
    simp [hlen]
  | cons x xs ih =>
    cases ss with
    | nil => simp
    | cons a as' =>
      rw [BGP.jobs, List.forall_mem_cons] at hj
      obtain ⟨pk, -, hv⟩ := Job.check_iff.mp hj.1
      exact List.forall_mem_cons.mpr
        ⟨ok pk _ _ rfl hv, ih x.asn hj.2 (by simpa using hlen)⟩

theorem evidence_iff {c : Crypto PK S} {db : Snapshot PK} {s : Session}
    {u : Update S} {l : Lane} (wf : WellFormed c s u) :
    evidence c db s u l = true ↔ Checked c db s u l := by
  simp only [evidence, verified, Bool.and_eq_true, Option.isSome_iff_exists,
    List.all_eq_true, decide_eq_true_eq, rov_valid_iff]
  constructor
  · rintro ⟨⟨hr, ⟨ss, he⟩, hj⟩, ho⟩
    have ha := wf.blocks l
    rw [he, aligned, Bool.and_eq_true] at ha
    exact ⟨hr, ⟨ss, he, of_decide_eq_true ha.1⟩, hj, ho⟩
  · intro h
    obtain ⟨ss, he, -⟩ := h.block
    exact ⟨⟨h.ready, ⟨ss, he⟩, h.jobs⟩, h.originValid⟩

theorem admit_iff {c : Crypto PK S} {p : Phase} {db : Snapshot PK}
    {s : Session} {u : Update S} :
    admit c p db s u = true ↔
    u.bytes c ≤ limit s.extended ∧ WellFormed c s u ∧
      ∀ l, p.requires l = true → Checked c db s u l := by
  simp only [admit, Bool.and_eq_true, decide_eq_true_eq, layout_iff, Phase.passes_iff]
  exact ⟨fun ⟨⟨hs, hw⟩, h⟩ => ⟨hs, hw, fun l hl => (evidence_iff hw).mp (h l hl)⟩,
    fun ⟨hs, hw, h⟩ => ⟨⟨hs, hw⟩, fun l hl => (evidence_iff hw).mpr (h l hl)⟩⟩

theorem admit_pq {c : Crypto PK S} {p : Phase} {db : Snapshot PK}
    {s : Session} {u : Update S} (hp : p ≠ .legacy) (ha : admit c p db s u = true) :
    Checked c db s u .pq :=
  (admit_iff.mp ha).2.2 .pq (by cases p <;> simp_all [Phase.requires])

theorem reject_missing {c : Crypto PK S} {p : Phase} {db : Snapshot PK}
    {s : Session} {u : Update S} {l : Lane} (need : p.requires l = true)
    (absent : u.block l = none) : admit c p db s u = false := by
  apply Bool.eq_false_iff.mpr
  intro ha
  obtain ⟨_, he, -⟩ := ((admit_iff.mp ha).2.2 l need).block
  simp [absent] at he

/-- Updating the policy after a successful dual import at a fixed session
and snapshot keeps the route, even if the classical verifier is retired. -/
theorem dual_iff_both (c : Crypto PK S) (db : Snapshot PK) (s : Session)
    (u : Update S) :
    admit c .dual db s u = true ↔
      admit c .legacy db s u = true ∧ admit c .pqOnly db s u = true := by
  simp only [admit, Bool.and_eq_true, Phase.dual_refines]
  exact ⟨fun ⟨h, a, b⟩ => ⟨⟨h, a⟩, h, b⟩, fun ⟨⟨h, a⟩, _, b⟩ => ⟨h, a, b⟩⟩

inductive Status where
  | tooLarge | withdraw | unsigned | notValid | valid
  deriving Repr, DecidableEq

/-- Only the validation outcome, not an RFC route-selection mandate. A
BGPsec-capable session is assumed for evaluation of signed candidates.
Non-BGPsec updates that never carry these blocks are outside this classifier. -/
def baseline (c : Crypto PK S) (db : Snapshot PK) (supported : Lane → Bool)
    (s : Session) (u : Update S) : Status :=
  if u.bytes c > limit s.extended then .tooLarge
  else if !layout c s u then .withdraw
  else if (supported .classical && verified c db s u .classical) ||
      (supported .pq && verified c db s u .pq) then .valid
  else if (supported .classical && u.classical.isSome) ||
      (supported .pq && u.pq.isSome) then .notValid
  else .unsigned

theorem baseline_valid_iff {c : Crypto PK S} {db : Snapshot PK} {s : Session}
    {u : Update S} {support : Lane → Bool} :
    baseline c db support s u = .valid ↔
      u.bytes c ≤ limit s.extended ∧ WellFormed c s u ∧
        ∃ l, support l = true ∧ verified c db s u l = true := by
  have lanes (P : Lane → Prop) : (∃ l, P l) ↔ P .classical ∨ P .pq :=
    ⟨by rintro ⟨(_|_), h⟩ <;> simp [h], by rintro (h|h) <;> exact ⟨_, h⟩⟩
  rw [← layout_iff, lanes]
  unfold baseline
  split
  · rename_i h
    simp [Nat.not_le.mpr h]
  · rename_i h
    simp only [Nat.le_of_not_gt h, true_and]
    split
    · rename_i h
      simp at h
      simp [h]
    · rename_i h
      simp at h
      split
      · rename_i hv
        simp only [Bool.or_eq_true, Bool.and_eq_true] at hv
        simp [h, hv]
      · rename_i hv
        simp only [Bool.or_eq_true, Bool.and_eq_true] at hv
        split <;> simp [hv]

theorem protected_refines_baseline {c : Crypto PK S} {db : Snapshot PK} {s : Session}
    {u : Update S} {p : Phase} {support : Lane → Bool}
    (ha : admit c p db s u = true)
    (hs : ∀ l, p.requires l = true → support l = true) :
    baseline c db support s u = .valid := by
  obtain ⟨size, wf, good⟩ := admit_iff.mp ha
  obtain ⟨l, need⟩ : ∃ l, p.requires l = true := by
    cases p
    · exact ⟨.classical, rfl⟩
    · exact ⟨.pq, rfl⟩
    · exact ⟨.pq, rfl⟩
  have h := (evidence_iff wf).mpr (good l need)
  simp only [evidence, Bool.and_eq_true] at h
  exact baseline_valid_iff.mpr ⟨size, wf, l, hs _ need, h.1.2⟩

end NetworkPQC.BGP
