import NetworkPQC.BGP.SLH
import NetworkPQC.BGP.Producer
import NetworkPQC.BGP.Transition

/-!
# A concrete pure SLH-DSA sender for the one-suite BGPsec model

Each AS may hold one credential for the selected suite. The caller supplies
the three key-generation seeds and the randomizer for each signing input.
The sender runs VCVio's key generation, signing and encoding operations.
This is a functional model. It does not implement key storage or entropy.
-/

namespace NetworkPQC.BGP.SLH.Sender

open Octets PQC Export SLHDSA.Concrete SLHDSA.External

variable (h : SLHHash) (p : SLHSet)

abbrev primitives := approvedPrimitives (slhSet h p)

structure Credential where
  ski : SKI
  seed : (primitives h p).SkSeed
  prf : (primitives h p).SkPrf
  pub : (primitives h p).PkSeed

abbrev Store := ASN → Option (Credential h p)
abbrev Coins := Hop → Message Bytes → (primitives h p).Y

def keys (t : Credential h p) :=
  keygenWithSeeds (slhSet h p).validatedParams (primitives h p) t.seed t.prf t.pub

def publicBytes (t : Credential h p) : Bytes :=
  encodeApprovedPublicKey (slhSet h p) (keys h p t).2

def runSign (t : Credential h p) (m : Message Bytes) (rnd : (primitives h p).Y) :=
  signPureWithRandomizer (slhSet h p).validatedParams (primitives h p)
    (Wire.encode m) (domain h p) (keys h p t).1 rnd

def issue (t : Credential h p) (m : Message Bytes) (rnd : (primitives h p).Y) :
    Option (Segment Bytes) :=
  match runSign h p t m rnd with
  | .ok sig => some ⟨t.ski, encodeApprovedSignature (slhSet h p) sig⟩
  | .error _ => none

variable (old : Bytes → Bytes → Bytes → Bool)

/-- VCVio proves successful signing and verification together, for every
input and choice of coins. No successful result is assumed. -/
theorem issue_spec (t : Credential h p) (m : Message Bytes) (lane : m.lane = .pq)
    (rnd : (primitives h p).Y) :
    ∃ out, issue h p t m rnd = some out ∧ out.ski = t.ski ∧
      (publicBytes h p t).length = (Sig.slh h p).pkBytes ∧
      out.sig.length = (Sig.slh h p).bytes ∧
      (crypto h p old).verify (publicBytes h p t) m out.sig = true := by
  have round := PQC.SLH.honest_round_trip h p (Wire.encode m) (domain h p)
    (context_fits h p) t.seed t.prf t.pub rnd
  change (runSign h p t m rnd).map (fun sig =>
    PQC.SLH.verify h p (publicBytes h p t) (Wire.encode m) (domain h p)
      (encodeApprovedSignature (slhSet h p) sig)) = .ok true at round
  unfold issue
  generalize runSign h p t m rnd = result at round ⊢
  cases result with
  | error err => cases round
  | ok sig =>
    let bs := encodeApprovedSignature (slhSet h p) sig
    have ok : PQC.SLH.verify h p (publicBytes h p t) (Wire.encode m) (domain h p) bs = true :=
      Except.ok.inj round
    obtain ⟨pkLen,sigLen,_⟩ := PQC.SLH.accepted_layout ok
    refine ⟨⟨t.ski,bs⟩,rfl,rfl,pkLen,sigLen,?_⟩
    simpa only [crypto,lane] using ok

def signer (store : Store h p) (coins : Coins h p) : Signer Bytes
  | .classical, _, _ => none
  | .pq, x, m =>
    if m.lane = .pq ∧ m.path.head? = some x then
      (store x.asn).bind fun t => issue h p t m (coins x m)
    else none

def Covered (store : Store h p) (path : Path) : Prop :=
  ∀ x ∈ path, (store x.asn).isSome = true

/-- Only provisioned speakers on this particular path need bindings. -/
def Registered (db : Snapshot Bytes) (store : Store h p) (path : Path) : Prop :=
  ∀ x ∈ path, ∀ t, store x.asn = some t →
    (⟨x.asn, t.ski, publicBytes h p t⟩ : Binding Bytes) ∈ (db .pq).keys

variable {store : Store h p} (coins : Coins h p)
  {db : Snapshot Bytes} {s : Session} {n : Prefix} {path : Path}

theorem ready (registered : Registered h p db store path)
    (expected : Reception db s n path) (covered : Covered h p store path) :
    Ready (crypto h p old) db s (signer h p store coins) .pqOnly .pqOnly n path := by
  refine ⟨expected.secure,expected.localAS,expected.prefixOk,expected.ingress,expected.hops,
    expected.noLoop,fun _ need => need,?_,?_⟩
  · rintro (_|_) need
    · contradiction
    intro x hx dst older previous net
    obtain ⟨t,key⟩ := Option.isSome_iff_exists.mp (covered x hx)
    let m : Message Bytes := ⟨dst,x :: older,previous,.pq,net⟩
    obtain ⟨out,made,ski,_,len,ok⟩ := issue_spec h p old t m rfl (coins x m)
    refine ⟨out,publicBytes h p t,?_,?_,?_,ok⟩
    · have matchesInput : m.lane = .pq ∧ m.path.head? = some x := ⟨rfl,rfl⟩
      change signer h p store coins .pq x m = some out
      rw [signer,ite_eq_left matchesInput,key,Option.bind_some,made]
    · change 0 < out.sig.length
      rw [len]
      exact Nat.lt_of_lt_of_le (by decide : 0 < 666) (Sig.byte_bounds _).1
    · rw [ski]
      exact registered x hx t key
  · rintro (_|_) need
    · contradiction
    exact ⟨expected.ready,expected.originValid⟩

/-- Actual encoded segment lengths suffice. Arbitrary input signatures
need not have the expected width. This holds even over the wire limit. -/
theorem size_eq (registered : Registered h p db store path)
    (expected : Reception db s n path) (covered : Covered h p store path) (extra : Nat) :
    (generate (signer h p store coins) .pqOnly n s.receiver path extra).bytes (crypto h p old) =
      forecast (overhead n extra) [(Sig.slh h p).bytes] path.length := by
  let u := generate (signer h p store coins) .pqOnly n s.receiver path extra
  have valid := generated_valid (ready h p old coins registered expected covered) extra
  have checked := valid.2 .pq rfl
  have constant : ∀ l ss, u.block l = some ss → ∀ seg ∈ ss,
      (crypto h p old).size l seg.sig = (Sig.slh h p).bytes := by
    rintro (_|_) ss block
    · cases block
    · exact checked.segments block (fun bs => bs.length = (Sig.slh h p).bytes) (fixed h p old)
  have actual := forecast_exact valid.1 (fun _ => (Sig.slh h p).bytes) constant
  obtain ⟨ss,present,_⟩ := checked.block
  change u.pq = some ss at present
  have empty : u.classical = none := rfl
  change u.bytes _ = forecast (overhead n extra)
    (widthList u.classical (Sig.slh h p).bytes ++ widthList u.pq (Sig.slh h p).bytes)
    path.length at actual
  rw [empty,present] at actual
  exact actual

/-- Exact local availability for an arbitrary path and extra-attribute
budget. Only registration of provisioned keys is assumed. -/
theorem admit_iff (registered : Registered h p db store path)
    (s : Session) (n : Prefix) (extra : Nat) :
    let u := generate (signer h p store coins) .pqOnly n s.receiver path extra
    admit (crypto h p old) .pqOnly db s u = true ↔
      Reception db s n path ∧ Covered h p store path ∧
      path.length ≤ capacity s.extended (overhead n extra) [(Sig.slh h p).bytes] := by
  intro u
  have fits (rx : Reception db s n path) (cover : Covered h p store path) :
      admit (crypto h p old) .pqOnly db s u = true ↔
        path.length ≤ capacity s.extended (overhead n extra) [(Sig.slh h p).bytes] := by
    have r := ready h p old coins registered rx cover
    have pos : 0 < path.length := List.length_pos_iff.mpr (generated_valid r extra).1.nonempty
    apply (round_trip_iff r extra).trans
    rw [size_eq h p old coins registered rx cover extra, fits_iff _ _ _ pos]
  constructor
  · intro ok
    have wf := (BGP.admit_iff.mp ok).2.1
    have checked := admit_pq (by decide) ok
    have rx : Reception db s n path := ⟨wf.secure,wf.receiver,wf.net,wf.peer,wf.hops,
      wf.noLoop,checked.ready,checked.originValid⟩
    have cover : Covered h p store path := by
      intro x hx
      cases key : store x.asn with
      | some => rfl
      | none =>
        have gap : ∀ m, signer h p store coins .pq x m = none := by simp [signer,key]
        have no : admit (crypto h p old) .pqOnly db s u = false :=
          gap_rejected (l := .pq) rfl .pqOnly n path extra hx gap
        exact False.elim (Bool.false_ne_true (no.symm.trans ok))
    exact ⟨rx,cover,(fits rx cover).mp ok⟩
  · rintro ⟨rx,cover,bound⟩
    exact (fits rx cover).mpr bound

/-- The reference byte reader accepts exactly this generated frame on
the zero-extra-attribute profile, including the next-hop length check. -/
theorem transmit_iff (registered : Registered h p db store path)
    (s : Session) (n : Prefix) (nh : Bytes) :
    let u := generate (signer h p store coins) .pqOnly n s.receiver path
    let f : Packet.Frame := ⟨u,nh⟩
    Packet.receive (crypto h p old) .pqOnly db s f.bytes = some f ↔
      nh.length = Packet.nextHopLength n.afi ∧ Reception db s n path ∧
      Covered h p store path ∧
      path.length ≤ capacity s.extended (overhead n 0) [(Sig.slh h p).bytes] := by
  intro u f
  rw [Packet.receive_iff (fun _ => rfl)]
  have link := admit_iff h p old coins registered s n 0
  exact ⟨fun a => ⟨a.2.1,link.mp a.2.2.2⟩, fun a => ⟨rfl,a.1,rfl,link.mpr a.2⟩⟩

open Deployment

/-- Check the suffix actually received at each link. Its policy, trust
snapshot, extra attributes and receive limit can differ from the next. -/
theorem all_links_iff (links : Links Bytes) (n : Prefix) (dst : ASN)
    (registered : EveryHop dst path fun d x xs =>
      Registered h p (links x.asn d).db store (x :: xs)) :
    traverses (crypto h p old) links (signer h p store coins) .pqOnly n dst path = true ↔
      EveryHop dst path fun d x xs =>
        let l := links x.asn d
        l.phase = .pqOnly ∧ Reception l.db (l.session d x.asn) n (x :: xs) ∧
        Covered h p store (x :: xs) ∧
        xs.length + 1 ≤ capacity l.extended (overhead n l.extra) [(Sig.slh h p).bytes] := by
  induction path generalizing dst with
  | nil => simp [traverses,EveryHop]
  | cons x xs ih =>
    obtain ⟨here,rest⟩ := (every_cons _ _ _ _).mp registered
    rw [traverses,Bool.and_eq_true,every_cons,and_comm,ih x.asn rest]
    apply and_congr _ Iff.rfl
    let l := links x.asn dst
    have single := admit_iff h p old coins here (l.session dst x.asn) n l.extra
    constructor
    · intro ok
      have policy : .pqOnly = (links x.asn dst).phase :=
        ((Transition.compatible_iff _ _).mp (Transition.must_offer ok)).resolve_left (by decide)
      rw [← policy] at ok
      exact ⟨policy.symm,single.mp ok⟩
    · rintro ⟨policy,fits⟩
      rw [policy]
      exact single.mpr fits

private theorem four_hop_budget (n : Prefix) (ip : n.afi = .ipv4)
    (bits : n.bits.length = 24) (extended : Bool) (extra : Nat) :
    4 ≤ capacity extended (overhead n extra) [(Sig.slh h .s192).bytes] ↔
      extended = true ∧ extra ≤ 475 := by
  have base : overhead n extra = 47 + extra := by simp [overhead,ip,bits]
  have add (other k : Nat) (widths : List Nat) :
      forecast (other + extra) widths k = forecast other widths k + extra := by
    unfold forecast fixedBytes
    ac_rfl
  have cost : forecast 47 [(Sig.slh h .s192).bytes] 4 = 65060 := by
    cases h <;> decide +kernel
  rw [base, ← fits_iff _ _ _ (by decide : 0 < 4), add, cost]
  cases extended <;> simp [limit] <;> omega

/-- At four segments, either 192s variant leaves exactly 475 bytes
of headroom for an IPv4 /24 on an extended session. -/
theorem four_hop_192s (vault : Store h .s192) (randomizers : Coins h .s192)
    (registered : Registered h .s192 db vault path) (s : Session) (n : Prefix)
    (ip : n.afi = .ipv4) (bits : n.bits.length = 24) (count : path.length = 4)
    (extra : Nat) :
    admit (crypto h .s192 old) .pqOnly db s
      (generate (signer h .s192 vault randomizers) .pqOnly n s.receiver path extra) = true ↔
      Reception db s n path ∧ Covered h .s192 vault path ∧
      s.extended = true ∧ extra ≤ 475 := by
  apply (admit_iff h .s192 old randomizers registered s n extra).trans
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  rw [count]
  exact four_hop_budget h n ip bits s.extended extra

end NetworkPQC.BGP.SLH.Sender
