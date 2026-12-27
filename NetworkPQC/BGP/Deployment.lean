import NetworkPQC.BGP.Export
import NetworkPQC.BGP.Capacity
import NetworkPQC.BGP.Provenance

/-!
# Availability across a path of heterogeneous eBGP sessions

Each suffix is signed for its immediate target and charged to that link.
Configured phases may differ. The sender keeps one emitted suite profile
throughout this path. We do not assume convergence or model packet loss.
-/

namespace NetworkPQC.BGP.Deployment

open Export

variable {PK S : Type}

structure Link (PK : Type) where
  db : Snapshot PK
  phase : Phase
  bgpsec : Bool
  extended : Bool
  extra : Nat

def Link.session (l : Link PK) (dst src : ASN) : Session :=
  ⟨dst, src, l.bgpsec, l.extended⟩

abbrev Links (PK : Type) := ASN → ASN → Link PK

/-- One predicate for each nonempty suffix, with the target reconstructed
from the newer ASes. The empty conjunction is true. -/
def EveryHop (dst : ASN) (path : Path) (P : ASN → Hop → Path → Prop) : Prop :=
  ∀ newer h older, path = newer ++ h :: older → P (target dst newer) h older

theorem every_cons (dst : ASN) (h : Hop) (hs : Path) (P : ASN → Hop → Path → Prop) :
    EveryHop dst (h :: hs) P ↔ P dst h hs ∧ EveryHop h.asn hs P := by
  constructor
  · intro all
    refine ⟨all [] h hs rfl, ?_⟩
    intro a b c he
    simpa using all (h :: a) b c (by simp [he])
  · rintro ⟨here, rest⟩ (_|⟨x, xs⟩) b c he
    · simp only [List.nil_append, List.cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact here
    · simp only [List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl, he⟩ := he
      rw [target_cons]
      exact rest xs b c he

def traverses (c : Crypto PK S) (links : Links PK) (sign : Signer S)
    (emit : Phase) (n : Prefix) : ASN → Path → Bool
  | _, [] => true
  | dst, h :: hs =>
    let l := links h.asn dst
    traverses c links sign emit n h.asn hs &&
      admit c l.phase l.db (l.session dst h.asn) (generate sign emit n dst (h :: hs) l.extra)

def ReadyPath (c : Crypto PK S) (links : Links PK) (sign : Signer S)
    (emit : Phase) (n : Prefix) (dst : ASN) (path : Path) : Prop :=
  EveryHop dst path fun d x xs =>
    let l := links x.asn d
    Ready c l.db (l.session d x.asn) sign emit l.phase n (x :: xs)

/-- This criterion covers variable signature sizes as well. -/
theorem traverses_iff {c : Crypto PK S} {links : Links PK} {sign : Signer S}
    {emit : Phase} {n : Prefix} {dst : ASN} {path : Path}
    (ready : ReadyPath c links sign emit n dst path) :
    traverses c links sign emit n dst path = true ↔
      EveryHop dst path fun d x xs =>
        let l := links x.asn d
        (generate sign emit n d (x :: xs) l.extra).bytes c ≤ limit l.extended := by
  induction path generalizing dst with
  | nil => simp [traverses, EveryHop]
  | cons h hs ih =>
    obtain ⟨here, rest⟩ := (every_cons _ _ _ _).mp ready
    rw [traverses, Bool.and_eq_true, every_cons, and_comm, ih rest]
    exact and_congr (round_trip_iff here _) Iff.rfl

def profile (emit : Phase) (w : Lane → Nat) : List Nat :=
  match emit with
  | .legacy => [w .classical]
  | .dual => [w .classical, w .pq]
  | .pqOnly => [w .pq]

theorem exact_cost_of_segments {c : Crypto PK S} {db : Snapshot PK} {s : Session}
    {sign : Signer S} {emit useAt : Phase} {n : Prefix} {path : Path}
    (ready : Ready c db s sign emit useAt n path) (extra : Nat) (w : Lane → Nat)
    (sizes : ∀ l ss, (generate sign emit n s.receiver path extra).block l = some ss →
      ∀ seg ∈ ss, c.size l seg.sig = w l) :
    (generate sign emit n s.receiver path extra).bytes c =
      forecast (overhead n extra) (profile emit w) path.length := by
  let u := generate sign emit n s.receiver path extra
  have widths (l : Lane) :
      widthList (u.block l) (w l) = if emit.requires l then [w l] else [] := by
    unfold u
    rw [generate_block]
    by_cases hl : emit.requires l = true
    · obtain ⟨ss, hb, _⟩ := build_complete (ready.signing l hl) n s.receiver
      simp [widthList, hl, hb]
    · simp [widthList, hl]
  have hprof : widthList u.classical (w .classical) ++ widthList u.pq (w .pq) =
      profile emit w := by
    change widthList (u.block .classical) _ ++ widthList (u.block .pq) _ = _
    rw [widths, widths]
    cases emit <;> rfl
  exact (forecast_exact (generated_valid ready extra).1 w sizes).trans
    (congrArg (fun widths => forecast (overhead n extra) widths path.length) hprof)

theorem exact_cost {c : Crypto PK S} {db : Snapshot PK} {s : Session}
    {sign : Signer S} {emit useAt : Phase} {n : Prefix} {path : Path}
    (ready : Ready c db s sign emit useAt n path) (extra : Nat) (w : Lane → Nat)
    (uniform : ∀ l σ, c.size l σ = w l) :
    (generate sign emit n s.receiver path extra).bytes c =
      forecast (overhead n extra) (profile emit w) path.length :=
  exact_cost_of_segments ready extra w (fun l _ _ seg _ => uniform l seg.sig)

/-- For byte strings, malformed signatures can have arbitrary lengths.
When all emitted blocks are checked, fixed lengths on successful
verification suffice. -/
theorem exact_cost_of_verified {c : Crypto PK S} {db : Snapshot PK} {s : Session}
    {sign : Signer S} {emit : Phase} {n : Prefix} {path : Path}
    (ready : Ready c db s sign emit emit n path) (extra : Nat) (w : Lane → Nat)
    (fixed : ∀ l pk m σ, m.lane = l → c.verify pk m σ = true → c.size l σ = w l) :
    (generate sign emit n s.receiver path extra).bytes c =
      forecast (overhead n extra) (profile emit w) path.length := by
  apply exact_cost_of_segments ready
  intro l ss present
  have used : emit.requires l = true := by
    rw [generate_block] at present
    split at present
    · assumption
    · contradiction
  exact ((generated_valid ready extra).2 l used).segments present _ (fixed l)

/-- Necessary and sufficient per-session bounds, expressed entirely in
terms of the path, configurations, other attributes and signature widths. -/
theorem all_links_iff {c : Crypto PK S} {links : Links PK} {sign : Signer S}
    {emit : Phase} {n : Prefix} {dst : ASN} {path : Path}
    (ready : ReadyPath c links sign emit n dst path)
    (w : Lane → Nat) (uniform : ∀ l σ, c.size l σ = w l) :
    traverses c links sign emit n dst path = true ↔
      EveryHop dst path fun d x xs =>
        let l := links x.asn d
        xs.length + 1 ≤ capacity l.extended (overhead n l.extra) (profile emit w) := by
  rw [traverses_iff ready]
  have point (newer : Path) (x : Hop) (xs : Path) (he : path = newer ++ x :: xs) :=
    exact_cost (ready newer x xs he) (links x.asn (target dst newer)).extra w uniform
  simp only [Link.session] at point
  constructor
  · intro all a x xs he
    have hc := all a x xs he
    simp only [point a x xs he] at hc
    exact (fits_iff _ _ _ (Nat.succ_pos _)).mp hc
  · intro all a x xs he
    simp only [point a x xs he]
    exact (fits_iff _ _ _ (Nat.succ_pos _)).mpr (all a x xs he)

end NetworkPQC.BGP.Deployment
