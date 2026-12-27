import NetworkPQC.Migration.Transit
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Powerset

/-!
# Site-specific change windows, simultaneous capacity, and delivery delay

A weighted arc points from the earlier site to the later one, the reverse
of a prerequisite. Its weight is a lower bound on the difference between
their switch indices. An optional set of strict comparisons certifies the
capacity constraint. No sampling, upper bound on tick indices, or
assumption of acyclicity is needed for the decision theorem.
-/
namespace Paper.Windows

open Finset NetworkPQC.Migration

set_option autoImplicit false

structure Arc (V : Type) where
  src : V
  dst : V
  lag : ℕ
  deriving DecidableEq, Repr

variable {V : Type} {U : Finset V} {E : Finset (Arc V)}
  {r due t : V → ℕ} {v : V} {n k : ℕ}

def Inside (U : Finset V) (E : Finset (Arc V)) :=
  ∀ e ∈ E, e.src ∈ U ∧ e.dst ∈ U

def Respects (E : Finset (Arc V)) (t : V → ℕ) :=
  ∀ e ∈ E, t e.src + e.lag ≤ t e.dst

def Within (U : Finset V) (r due t : V → ℕ) :=
  ∀ v ∈ U, r v ≤ t v ∧ t v ≤ due v

variable [DecidableEq V]

def step (E : Finset (Arc V)) (u : V → ℕ) (v : V) :=
  max (u v) (E.sup fun e => if e.dst = v then u e.src + e.lag else 0)

/-- Synchronous relaxation from the release indices. -/
def rounds (E : Finset (Arc V)) (r : V → ℕ) : ℕ → V → ℕ
  | 0 => r
  | n+1 => step E (rounds E r n)

theorem mono (n : ℕ) (v : V) : rounds E r n v ≤ rounds E r (n+1) v :=
  le_max_left ..

theorem along {e : Arc V} (he : e ∈ E) (r : V → ℕ) (n : ℕ) :
    rounds E r n e.src + e.lag ≤ rounds E r (n+1) e.dst := by
  simp only [rounds, step]
  apply le_trans _ (le_max_right ..)
  exact le_trans (by simp) (le_sup he)

theorem released (v : V) (n : ℕ) : r v ≤ rounds E r n v := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact ih.trans (mono n v)

theorem dominated (scope : Inside U E) (lower : ∀ x ∈ U, r x ≤ t x)
    (ok : Respects E t) (n : ℕ) : ∀ v ∈ U, rounds E r n v ≤ t v := by
  induction n with
  | zero => exact lower
  | succ n ih =>
    intro v hv
    apply max_le (ih v hv)
    apply Finset.sup_le
    intro e he
    split
    · next h =>
        subst v
        exact (Nat.add_le_add_right (ih e.src (scope e he).1) _).trans (ok e he)
    · exact Nat.zero_le _

/-- A strict increase at round n+1 has an attaining incoming arc. -/
theorem cause (inc : rounds E r n v < rounds E r (n+1) v) :
    ∃ e ∈ E, e.dst = v ∧ rounds E r (n+1) v = rounds E r n e.src + e.lag := by
  have h : rounds E r (n+1) v - 1 <
      E.sup (fun e => if e.dst = v then rounds E r n e.src + e.lag else 0) := by
    simp only [rounds,step] at inc ⊢
    omega
  obtain ⟨e,he,up⟩ := Finset.lt_sup_iff.mp h
  split at up
  · next dst =>
      subst v
      have lo := along he r n
      exact ⟨e,he,rfl,by omega⟩
  · omega

/-- At a round-n update, at least n+1 sites have slack no greater
than the updated site, relative to any schedule respecting the arcs.
Use cross-addition so this argument never truncates a difference. -/
theorem progress (scope : Inside U E) (ok : Respects E t)
    (n : ℕ) (v : V) (hv : v ∈ U)
    (inc : n = 0 ∨ rounds E r (n-1) v < rounds E r n v) :
    n+1 ≤ (U.filter fun x => t x + rounds E r n v ≤ t v + rounds E r n x).card := by
  induction n generalizing v with
  | zero =>
    exact Finset.card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, le_rfl⟩⟩
  | succ n ih =>
    have hvup : rounds E r n v < rounds E r (n+1) v := by simpa using inc
    obtain ⟨e,he,dst,eq⟩ := cause hvup
    subst v
    have prev : n = 0 ∨ rounds E r (n-1) e.src < rounds E r n e.src := by
      by_cases z : n = 0
      · exact .inl z
      have h := along he r (n-1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h
      exact .inr (by omega)
    have count := ih e.src (scope e he).1 prev
    apply Nat.succ_le_of_lt
    refine lt_of_le_of_lt count (card_lt_card ?_)
    have lag := ok e he
    constructor
    · intro x hx
      obtain ⟨mem,le⟩ := mem_filter.mp hx
      have mon := mono (E := E) (r := r) n x
      exact mem_filter.mpr ⟨mem, by omega⟩
    · intro back
      have h := (mem_filter.mp (back (mem_filter.mpr ⟨hv, le_rfl⟩))).2
      omega

/-- With any feasible upper schedule, at most |U| synchronous rounds
suffice, even when mutually dependent sites must change together. -/
theorem stable (scope : Inside U E) (ok : Respects E t) (r : V → ℕ) :
    Respects E (rounds E r U.card) := by
  intro e he
  by_contra! lt
  have inc := lt_of_lt_of_le lt (along he r U.card)
  have count := progress (r := r) scope ok (U.card+1) e.dst (scope e he).2 (.inr inc)
  have tooMany := count.trans (card_le_card (filter_subset ..))
  omega

theorem windows_iff (scope : Inside U E) :
    (∃ t, Within U r due t ∧ Respects E t) ↔
      Within U r due (rounds E r U.card) ∧ Respects E (rounds E r U.card) := by
  constructor
  · rintro ⟨t, bounds, ok⟩
    refine ⟨fun v hv => ⟨released _ _, ?_⟩, stable scope ok r⟩
    exact (dominated scope (fun x hx => (bounds x hx).1) ok U.card v hv).trans (bounds v hv).2
  · exact fun h => ⟨_, h⟩

/-! A strict comparison must separate some pair in every oversized set.
A fixed order of all sites is unnecessary for a certificate. -/

variable {R : Finset (V × V)} {tests : List (Test V)} {D : Test V → ℕ} {expose : Bool}

def Covers (U : Finset V) (k : ℕ) (R : Finset (V × V)) : Prop :=
  R ⊆ U ×ˢ U ∧ ∀ X ⊆ U, k < X.card → ∃ x ∈ X, ∃ y ∈ X, (x,y) ∈ R

def Strict (R : Finset (V × V)) (t : V → ℕ) :=
  ∀ p ∈ R, t p.1 < t p.2

def comparisons (U : Finset V) (t : V → ℕ) :=
  (U ×ˢ U).filter (fun p => t p.1 < t p.2)

omit [DecidableEq V] in
theorem from_times (cap : AtMost U t k) : Covers U k (comparisons U t) := by
  refine ⟨filter_subset .., ?_⟩
  intro X sub over
  have ne := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) over)
  obtain ⟨x,hx⟩ := ne
  have diff : ∃ y ∈ X, t y ≠ t x := by
    by_contra! eq
    have all : X ⊆ batch U t (t x) :=
      fun y hy => mem_filter.mpr ⟨sub hy, eq y hy⟩
    exact over.not_ge ((card_le_card all).trans (cap _))
  obtain ⟨y,hy,neq⟩ := diff
  rcases lt_or_gt_of_ne neq with lt | lt
  · exact ⟨y,hy,x,hx,mem_filter.mpr ⟨mem_product.mpr ⟨sub hy,sub hx⟩,lt⟩⟩
  · exact ⟨x,hx,y,hy,mem_filter.mpr ⟨mem_product.mpr ⟨sub hx,sub hy⟩,lt⟩⟩

omit [DecidableEq V] in
theorem capacity_iff :
    AtMost U t k ↔ ∃ R, Covers U k R ∧ Strict R t := by
  constructor
  · intro cap
    exact ⟨_,from_times cap,fun _ h => (mem_filter.mp h).2⟩
  · rintro ⟨pairs,cover,order⟩ n
    by_contra! large
    obtain ⟨x,hx,y,hy,pair⟩ := cover.2 (batch U t n) (filter_subset ..) large
    have lt : t x < t y := order (x,y) pair
    rw [(mem_filter.mp hx).2, (mem_filter.mp hy).2] at lt
    exact lt_irrefl n lt

/-- The order part charges one tick for partial visibility at distinct sites.
The in-flight part adds the delay even when both endpoints are the same.
Parallel bounds on one ordered pair combine by maximum, never by addition. -/
def compile (tests : List (Test V)) (D : Test V → ℕ) (expose : Bool)
    (R : Finset (V × V)) : Finset (Arc V) :=
  (needs tests).toFinset.image (fun p =>
      ⟨p.2, p.1, if expose = true ∧ p.1 ≠ p.2 then 1 else 0⟩) ∪
  (tests.toFinset.filter (fun e => e.rightOnly = false)).image (fun e =>
      ⟨e.left, e.right, D e⟩) ∪ R.image (fun p => ⟨p.1, p.2, 1⟩)

theorem compiled_inside (scope : Scoped tests U) (cover : Covers U k R) :
    Inside U (compile tests D expose R) := by
  intro a h
  simp only [compile, mem_union, mem_image, List.mem_toFinset, mem_filter] at h
  rcases h with ((⟨p,dep,rfl⟩ | ⟨e,⟨he,_⟩,rfl⟩) | ⟨p,hp,rfl⟩)
  · exact (scope.internal dep).symm
  · exact scope e he
  · exact mem_product.mp (cover.1 hp)

theorem compiled_iff :
    Respects (compile tests D expose R) t ↔
      Ordered (needs tests) t ∧ (expose = true → Separated (needs tests) t) ∧
      (∀ e ∈ tests, e.rightOnly = false → t e.left + D e ≤ t e.right) ∧ Strict R t := by
  have need (x y : V) (dep : Depends (needs tests) x y) :
      (⟨y,x,if expose = true ∧ x ≠ y then 1 else 0⟩ : Arc V) ∈ compile tests D expose R :=
    mem_union.mpr (.inl (mem_union.mpr (.inl
      (mem_image.mpr ⟨(x,y), List.mem_toFinset.mpr dep, rfl⟩))))
  constructor
  · intro ok
    refine ⟨?_,?_,?_,?_⟩
    · intro x y dep
      exact (Nat.le_add_right ..).trans (ok _ (need x y dep))
    · intro visible x y dep neq
      simpa [visible, neq, Nat.succ_le_iff] using ok _ (need x y dep)
    · intro e he reject
      exact ok ⟨e.left,e.right,D e⟩ (mem_union.mpr (.inl (mem_union.mpr (.inr
        (mem_image.mpr ⟨e, mem_filter.mpr ⟨List.mem_toFinset.mpr he,reject⟩, rfl⟩)))))
    · intro p hp
      exact ok ⟨p.1,p.2,1⟩ (mem_union.mpr (.inr (mem_image.mpr ⟨p,hp,rfl⟩)))
  · rintro ⟨ord,strict,drain,extra⟩ a h
    simp only [compile, mem_union, mem_image, List.mem_toFinset, mem_filter] at h
    rcases h with ((⟨p,dep,rfl⟩ | ⟨e,⟨he,bad⟩,rfl⟩) | ⟨p,hp,rfl⟩)
    · by_cases tie : expose = true ∧ p.1 ≠ p.2
      · rw [ite_eq_left tie]
        exact strict tie.1 dep tie.2
      · rw [ite_eq_right tie]
        exact ord dep
    · exact drain e he bad
    · exact extra p hp
/-- Partial visibility is required in addition to respecting the
complete message delay interval. With exposure off, zero delay already
enforces the atomic conditions. -/
def Plan (tests : List (Test V)) (U : Finset V) (D : Test V → ℕ) (expose : Bool)
    (k : ℕ) (r due t : V → ℕ) : Prop :=
  Within U r due t ∧ AtMost U t k ∧ InFlight tests t D ∧
    (expose = true → Interleaved tests U t)

theorem plan_iff (scope : Scoped tests U) :
    Plan tests U D expose k r due t ↔
      endpoints tests = true ∧ ∃ R, Covers U k R ∧ Within U r due t ∧
        Respects (compile tests D expose R) t := by
  constructor
  · rintro ⟨win,cap,flight,part⟩
    obtain ⟨R,cover,strict⟩ := capacity_iff.mp cap
    obtain ⟨ends,ord,drain⟩ := inFlight_iff.mp flight
    exact ⟨ends,R,cover,win,compiled_iff.mpr
      ⟨ord,fun h => ((interleaved_iff scope).mp (part h)).2,drain,strict⟩⟩
  · rintro ⟨ends,R,cover,win,ok⟩
    obtain ⟨ord,part,drain,strict⟩ := compiled_iff.mp ok
    exact ⟨win,capacity_iff.mpr ⟨R,cover,strict⟩,inFlight_iff.mpr ⟨ends,ord,drain⟩,
      fun h => (interleaved_iff scope).mpr ⟨ends,part h⟩⟩

/-- Feasibility has a certificate of strict comparisons, with no time
variables to guess. Each accepted certificate yields a concrete schedule. -/
theorem certificate_iff (scope : Scoped tests U) :
    (∃ t, Plan tests U D expose k r due t) ↔
      endpoints tests = true ∧ ∃ R, Covers U k R ∧
        let E := compile tests D expose R
        let u := rounds E r U.card
        Within U r due u ∧ Respects E u := by
  constructor
  · rintro ⟨t,ok⟩
    obtain ⟨ends,R,cover,win,fit⟩ := (plan_iff scope).mp ok
    exact ⟨ends,R,cover,(windows_iff (compiled_inside scope cover)).mp ⟨t,win,fit⟩⟩
  · rintro ⟨ends,R,cover,fit⟩
    exact ⟨_, (plan_iff scope).mpr ⟨ends,R,cover,fit⟩⟩

def verify (tests : List (Test V)) (U : Finset V) (D : Test V → ℕ) (expose : Bool)
    (k : ℕ) (r due : V → ℕ) (R : Finset (V × V)) : Bool :=
  let E := compile tests D expose R
  let u := rounds E r U.card
  endpoints tests &&
    decide (R ⊆ U ×ˢ U) &&
    decide (∀ X ∈ U.powerset, k < X.card → ∃ x ∈ X, ∃ y ∈ X, (x,y) ∈ R) &&
    decide (∀ x ∈ U, r x ≤ u x ∧ u x ≤ due x) &&
    decide (∀ e ∈ E, u e.src + e.lag ≤ u e.dst)

theorem verified_iff :
    verify tests U D expose k r due R = true ↔
      endpoints tests = true ∧ Covers U k R ∧
        let E := compile tests D expose R
        let u := rounds E r U.card
        Within U r due u ∧ Respects E u := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq, mem_powerset,
    Covers, Within, Respects, and_assoc]

theorem synthesis_iff (scope : Scoped tests U) :
    (∃ t, Plan tests U D expose k r due t) ↔
      ∃ R ∈ (U ×ˢ U).powerset, verify tests U D expose k r due R = true := by
  rw [certificate_iff scope]
  constructor
  · rintro ⟨ends,R,cover,ok⟩
    exact ⟨R,mem_powerset.mpr cover.1,verified_iff.mpr ⟨ends,cover,ok⟩⟩
  · rintro ⟨R,_,valid⟩
    obtain ⟨ends,cover,ok⟩ := verified_iff.mp valid
    exact ⟨ends,R,cover,ok⟩

/-- A rank is the number of sites that changed strictly earlier. The
assignment may skip numbers when simultaneous changes occur. -/
def rank (U : Finset V) (t : V → ℕ) (x : V) :=
  (U.filter fun y => t y < t x).card

omit [DecidableEq V] in
theorem rank_small (h : v ∈ U) : rank U t v < U.card := by
  apply card_lt_card
  refine ⟨filter_subset _ _, ?_⟩
  intro sub
  exact lt_irrefl _ (mem_filter.mp (sub h)).2

omit [DecidableEq V] in
theorem rank_lt {x y : V} (h : x ∈ U) :
    rank U t x < rank U t y ↔ t x < t y := by
  constructor
  · intro lt
    by_contra! ge
    exact lt.not_ge (card_le_card (fun z hz =>
      mem_filter.mpr ⟨(mem_filter.mp hz).1, (mem_filter.mp hz).2.trans_le ge⟩))
  · intro lt
    apply card_lt_card
    refine ⟨fun z hz =>
      mem_filter.mpr ⟨(mem_filter.mp hz).1, (mem_filter.mp hz).2.trans lt⟩,?_⟩
    intro back
    exact lt_irrefl _ (mem_filter.mp (back (mem_filter.mpr ⟨h,lt⟩))).2

omit [DecidableEq V] in
theorem rank_eq : comparisons U (rank U t) = comparisons U t := by
  ext ⟨x,y⟩
  simp only [comparisons, mem_filter, mem_product]
  exact and_congr_right fun h => rank_lt h.1

/-- Only the order and ties have to be enumerated, even for large
deadlines. A finite set of ranks suffices on a nonempty site set. -/
theorem ranked_iff (scope : Scoped tests U) :
    (∃ t, Plan tests U D expose k r due t) ↔
      ∃ p : V → ℕ, (∀ v ∈ U, p v < U.card) ∧
        verify tests U D expose k r due (comparisons U p) = true := by
  constructor
  · rintro ⟨t,win,cap,flight,part⟩
    refine ⟨rank U t, fun _ h => rank_small h, ?_⟩
    rw [rank_eq, verified_iff]
    obtain ⟨ends,ord,drain⟩ := inFlight_iff.mp flight
    have cover := from_times cap
    refine ⟨ends,cover,(windows_iff (compiled_inside scope cover)).mp
      ⟨t,win,compiled_iff.mpr ⟨ord,?_,drain,?_⟩⟩⟩
    · exact fun h => ((interleaved_iff scope).mp (part h)).2
    · exact fun _ h => (mem_filter.mp h).2
  · rintro ⟨p,_,valid⟩
    obtain ⟨ends,cover,ok⟩ := verified_iff.mp valid
    exact (certificate_iff scope).mpr ⟨ends,_,cover,ok⟩

/-- Reference search for small inputs. Production scheduling may use
any search that returns a certificate accepted by verify. -/
def feasible (tests : List (Test V)) (U : Finset V) (D : Test V → ℕ) (expose : Bool)
    (k : ℕ) (r due : V → ℕ) : Bool :=
  decide (∃ R ∈ (U ×ˢ U).powerset, verify tests U D expose k r due R = true)

theorem feasible_iff (scope : Scoped tests U) :
    feasible tests U D expose k r due = true ↔ ∃ t, Plan tests U D expose k r due t := by
  rw [feasible, decide_eq_true_eq, synthesis_iff scope]


/- Comparisons induced by a proposed order can be checked by inspecting
its tied groups. No enumeration of subsets of U is needed here. -/
omit [DecidableEq V] in
theorem covered_iff : Covers U k (comparisons U t) ↔
    ∀ v ∈ U, (batch U t (t v)).card ≤ k := by
  constructor
  · intro cover v _
    have h : AtMost U t k :=
      capacity_iff.mpr ⟨_,cover,fun _ hp => (mem_filter.mp hp).2⟩
    exact h (t v)
  · intro groups
    apply from_times
    intro i
    by_contra! large
    obtain ⟨x,hx⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) large)
    obtain ⟨mem,eq⟩ := mem_filter.mp hx
    exact large.not_ge (eq ▸ groups x mem)

/-- Tabulate incoming bounds once each round. Only the old value at the
queried vertex and the finite table are needed when reading the result. -/
def readRound (u : V → ℕ) (table : Finset (V × ℕ)) (v : V) : ℕ :=
  max (u v) (table.sup fun p => if p.1 = v then p.2 else 0)

def levels (E : Finset (Arc V)) (r : V → ℕ) : ℕ → Finset (V × ℕ)
  | 0 => ∅
  | n+1 =>
    let prev := levels E r n
    prev ∪ E.image (fun e => (e.dst, readRound r prev e.src + e.lag))

def tabulated (E : Finset (Arc V)) (r : V → ℕ) (n : ℕ) :=
  readRound r (levels E r n)

theorem tabulated_eq (n : ℕ) : tabulated E r n = rounds E r n := by
  induction n with
  | zero =>
    funext v
    simp [tabulated, levels, readRound, rounds]
  | succ n ih =>
    funext x
    rw [rounds, ← ih]
    simp only [tabulated, levels, readRound, step, Finset.sup_union, Finset.sup_image,
      max_assoc]
    rfl

def candidate (tests : List (Test V)) (U : Finset V) (D : Test V → ℕ) (expose : Bool)
    (r p : V → ℕ) :=
  tabulated (compile tests D expose (comparisons U p)) r U.card

def checkOrder (tests : List (Test V)) (U : Finset V) (D : Test V → ℕ) (expose : Bool)
    (k : ℕ) (r due p : V → ℕ) : Bool :=
  let E := compile tests D expose (comparisons U p)
  let u := candidate tests U D expose r p
  endpoints tests &&
    decide (∀ v ∈ U, (batch U p (p v)).card ≤ k) &&
    decide (∀ x ∈ U, r x ≤ u x ∧ u x ≤ due x) &&
    decide (∀ e ∈ E, u e.src + e.lag ≤ u e.dst)

variable {p : V → ℕ}

theorem checkOrder_eq :
    checkOrder tests U D expose k r due p = verify tests U D expose k r due (comparisons U p) := by
  apply Bool.eq_iff_iff.mpr
  simp only [checkOrder, candidate, tabulated_eq, Bool.and_eq_true, decide_eq_true_eq,
    verified_iff, covered_iff, and_assoc, Within, Respects]

theorem checked_plan (scope : Scoped tests U)
    (pass : checkOrder tests U D expose k r due p = true) :
    Plan tests U D expose k r due (candidate tests U D expose r p) := by
  rw [checkOrder_eq, verified_iff] at pass
  simp only [candidate, tabulated_eq, plan_iff scope]
  exact ⟨pass.1,_,pass.2⟩

theorem order_iff (scope : Scoped tests U) :
    (∃ t, Plan tests U D expose k r due t) ↔
    ∃ p : V → ℕ, (∀ v ∈ U, p v < U.card) ∧ checkOrder tests U D expose k r due p = true := by
  simp only [checkOrder_eq, ranked_iff scope]

/-- Check the exact submitted switch indices, without moving a site
earlier. This distinguishes validating a schedule from validating an
order that can be retimed. -/
def checkSchedule (tests : List (Test V)) (U : Finset V) (D : Test V → ℕ)
    (expose : Bool) (k : ℕ) (r due t : V → ℕ) : Bool :=
  let E := compile tests D expose (comparisons U t)
  endpoints tests &&
    decide (∀ v ∈ U, (batch U t (t v)).card ≤ k) &&
    decide (∀ x ∈ U, r x ≤ t x ∧ t x ≤ due x) &&
    decide (∀ e ∈ E, t e.src + e.lag ≤ t e.dst)

theorem schedule_iff (scope : Scoped tests U) :
    checkSchedule tests U D expose k r due t = true ↔ Plan tests U D expose k r due t := by
  simp only [checkSchedule, Bool.and_eq_true, decide_eq_true_eq, and_assoc, ← covered_iff]
  constructor
  · rintro ⟨ends,cover,win,arcs⟩
    exact (plan_iff scope).mpr ⟨ends,_,cover,win,arcs⟩
  · rintro ⟨win,cap,flight,part⟩
    obtain ⟨ends,ord,drain⟩ := inFlight_iff.mp flight
    exact ⟨ends,from_times cap,win,compiled_iff.mpr ⟨ord,
      fun h => ((interleaved_iff scope).mp (part h)).2,drain,fun _ h => (mem_filter.mp h).2⟩⟩

/-! A small executable reference checker for claimed optimal completion
times. It enumerates bounded ranks (with repetitions of equivalent
orders), independently of the size of release times and deadlines. -/

def assignments (count : ℕ) : List V → List (V → ℕ)
  | [] => [fun _ => 0]
  | x :: xs => (List.range count).flatMap fun i =>
    (assignments count xs).map fun a y => if y = x then i else a y

theorem extend_assignment {count : ℕ} {ids : List V} (p : V → ℕ)
    (bounded : ∀ v ∈ ids, p v < count) :
    ∃ q ∈ assignments count ids, ∀ v ∈ ids, q v = p v := by
  induction ids with
  | nil => exact ⟨_, List.mem_cons_self, by simp⟩
  | cons x xs ih =>
    obtain ⟨q, mem, eq⟩ := ih (fun v hv => bounded _ (List.mem_cons_of_mem _ hv))
    have bx := bounded x List.mem_cons_self
    refine ⟨_, List.mem_flatMap.mpr ⟨p x, List.mem_range.mpr bx,
      List.mem_map.mpr ⟨q, mem, rfl⟩⟩, ?_⟩
    intro v hv
    by_cases h : v = x
    · simp [h]
    · exact (ite_eq_right h).trans (eq v ((List.mem_cons.mp hv).resolve_left h))

omit [DecidableEq V] in
theorem comparisons_on {q : V → ℕ} (same : ∀ v ∈ U, q v = p v) :
    comparisons U q = comparisons U p := by
  apply filter_congr
  intro e he
  obtain ⟨mx, my⟩ := mem_product.mp he
  rw [same _ mx, same _ my]

def search (tests : List (Test V)) (ids : List V) (D : Test V → ℕ)
    (expose : Bool) (k : ℕ) (r due : V → ℕ) : Bool :=
  let sites := ids.toFinset
  (assignments sites.card ids).any (checkOrder tests sites D expose k r due)

variable {ids : List V} {H : ℕ}

theorem search_iff (scope : Scoped tests ids.toFinset) :
    search tests ids D expose k r due = true ↔
      ∃ s, Plan tests ids.toFinset D expose k r due s := by
  rw [search, List.any_eq_true]
  constructor
  · rintro ⟨p, _, ok⟩
    exact ⟨_, checked_plan scope ok⟩
  · intro feasiblePlan
    obtain ⟨p, small, ok⟩ := (order_iff scope).mp feasiblePlan
    obtain ⟨q, mem, same⟩ :=
      extend_assignment p (fun v h => small _ (List.mem_toFinset.mpr h : v ∈ ids.toFinset))
    have agree := comparisons_on (U := ids.toFinset)
      (fun v h => same v (List.mem_toFinset.mp h))
    refine ⟨q, mem, ?_⟩
    rw [checkOrder_eq, agree, ← checkOrder_eq]
    exact ok

theorem by_index_iff (scope : Scoped tests ids.toFinset) :
    search tests ids D expose k r (fun v => min (due v) H) = true ↔
      ∃ s, Plan tests ids.toFinset D expose k r due s ∧ ids.toFinset.sup s ≤ H := by
  rw [search_iff scope]
  constructor
  · rintro ⟨s, win, rest⟩
    refine ⟨s, ⟨?_, rest⟩, Finset.sup_le_iff.mpr ?_⟩
    · intro v mem
      exact ⟨(win _ mem).1, (le_min_iff.mp (win v mem).2).1⟩
    · intro v mem
      exact (le_min_iff.mp (win v mem).2).2
  · rintro ⟨s, ⟨win,rest⟩, cap⟩
    refine ⟨s, ?_, rest⟩
    intro v mem
    exact ⟨(win v mem).1, le_min (win v mem).2 (Finset.sup_le_iff.mp cap v mem)⟩

/-- A submitted plan finishing at a positive index H is optimal iff no
plan satisfies the same windows capped at H-1. Check H=0 separately. -/
def checkOptimal (tests : List (Test V)) (ids : List V) (D : Test V → ℕ)
    (expose : Bool) (k : ℕ) (r due t : V → ℕ) : Bool :=
  let H := ids.toFinset.sup t
  checkSchedule tests ids.toFinset D expose k r due t &&
    (H == 0 || !search tests ids D expose k r (fun v => min (due v) (H-1)))

theorem optimal_iff (scope : Scoped tests ids.toFinset) :
    checkOptimal tests ids D expose k r due t = true ↔
      Plan tests ids.toFinset D expose k r due t ∧
      ∀ s, Plan tests ids.toFinset D expose k r due s → ids.toFinset.sup t ≤ ids.toFinset.sup s := by
  simp only [checkOptimal, Bool.and_eq_true, schedule_iff scope, Bool.or_eq_true,
    beq_iff_eq, Bool.not_eq_true', ← Bool.not_eq_true, by_index_iff scope]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro (zero | no) s ok
    · rw [zero]
      exact Nat.zero_le _
    · by_contra! shorter
      exact no ⟨s, ok, by omega⟩
  · intro minimal
    by_cases zero : ids.toFinset.sup t = 0
    · exact .inl zero
    · right
      rintro ⟨s, ok, early⟩
      have := minimal s ok
      omega

/-! The order search compares many possible schedules. Checking one supplied
schedule only needs the original feeds, the time windows and the occupancy
of the indices that actually occur. Keep a histogram of those indices. -/

section Counts
variable {A K : Type} [BEq K] [Hashable K]

private def increment (key : A → K) (h : Std.HashMap K ℕ) (v : A) :=
  h.insert (key v) (h.getD (key v) 0 + 1)

def histogram (key : A → K) (vs : List A) : Std.HashMap K ℕ :=
  vs.foldl (increment key) ∅

variable [LawfulBEq K]

private theorem count_ticks (key : A → K) (vs : List A) (h : Std.HashMap K ℕ) (i : K) :
    (vs.foldl (increment key) h).getD i 0 =
      h.getD i 0 + (vs.filter fun v => key v == i).length := by
  induction vs generalizing h with
  | nil => simp
  | cons v vs ih =>
    rw [List.foldl_cons, ih]
    by_cases same : key v = i
    · simp [increment, same, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    · simp [increment, same, Std.HashMap.getD_eq_getD_getElem?, Std.HashMap.getElem?_insert]

theorem histogram_eq (key : A → K) (vs : List A) (i : K) :
    (histogram key vs).getD i 0 = (vs.filter fun v => key v == i).length := by
  simp [histogram, count_ticks]

end Counts

theorem occupancy_eq (nodup : ids.Nodup) (i : ℕ) :
    (histogram t ids).getD i 0 = (batch ids.toFinset t i).card := by
  rw [histogram_eq, ← List.toFinset_card_of_nodup (nodup.filter _)]
  simp [List.toFinset_filter, batch]

/-- A list of local constraints violated by the submitted schedule. A
batch can be identified from any of its sites. -/
inductive Fault (V : Type)
  | endpoint (e : Test V)
  | capacity (index actual : ℕ)
  | window (v : V)
  | precedence (earlier later : V)
  | delay (e : Test V)

def faults (tests : List (Test V)) (ids : List V) (D : Test V → ℕ) (expose : Bool)
    (k : ℕ) (r due t : V → ℕ) : List (Fault V) :=
  let counts := histogram t ids
  let load := fun v => counts.getD (t v) 0
  (tests.filter (fun e => !(e.before && e.after))).map Fault.endpoint ++
  (ids.filter (fun v => !decide (load v ≤ k))).map (fun v => .capacity (t v) (load v)) ++
  (ids.filter (fun v => !decide (r v ≤ t v ∧ t v ≤ due v))).map Fault.window ++
  ((needs tests).filter (fun p => !decide (t p.2 ≤ t p.1 ∧
    (expose = true → p.1 ≠ p.2 → t p.2 < t p.1)))).map (fun p => .precedence p.2 p.1) ++
  (tests.filter (fun e => !decide (e.rightOnly = false → t e.left + D e ≤ t e.right))).map Fault.delay

theorem faults_eq (nodup : ids.Nodup) :
    (faults tests ids D expose k r due t).isEmpty =
      checkSchedule tests ids.toFinset D expose k r due t := by
  apply Bool.eq_iff_iff.mpr
  have ord : (∀ p ∈ needs tests, t p.2 ≤ t p.1 ∧
        (expose = true → p.1 ≠ p.2 → t p.2 < t p.1)) ↔
      Ordered (needs tests) t ∧ (expose = true → Separated (needs tests) t) := by
    constructor
    · exact fun h => ⟨fun _ _ dep => (h _ dep).1,fun ex _ _ dep => (h _ dep).2 ex⟩
    · exact fun ⟨h,s⟩ ⟨x,y⟩ dep => ⟨h dep,fun ex => s ex dep⟩
  have ok : Strict (comparisons ids.toFinset t) t := fun _ h => (mem_filter.mp h).2
  have arc : (∀ e ∈ compile tests D expose (comparisons ids.toFinset t), t e.src + e.lag ≤ t e.dst) ↔
      Ordered (needs tests) t ∧ (expose = true → Separated (needs tests) t) ∧
      (∀ e ∈ tests, e.rightOnly = false → t e.left + D e ≤ t e.right) := by
    change Respects (compile tests D expose (comparisons ids.toFinset t)) t ↔ _
    rw [compiled_iff, and_iff_left ok]
  have neg (b : Bool) : (!b) = false ↔ b = true := by cases b <;> decide
  simp only [faults, List.isEmpty_iff, List.append_eq_nil_iff, List.map_eq_nil_iff,
    List.filter_eq_nil_iff, Bool.not_eq_true, neg,
    decide_eq_true_eq, occupancy_eq nodup, checkSchedule, Bool.and_eq_true,
    endpoints, List.all_eq_true, arc, List.mem_toFinset, ord, and_assoc]

theorem faults_iff (nodup : ids.Nodup) (scope : Scoped tests ids.toFinset) :
    (faults tests ids D expose k r due t).isEmpty = true ↔
      Plan tests ids.toFinset D expose k r due t := by
  rw [faults_eq nodup, schedule_iff scope]

/-- Meaning of each individual diagnostic. Precedence points from the
prerequisite to its dependent site, in the opposite direction to needs. -/
def Fault.applies (tests : List (Test V)) (U : Finset V) (D : Test V → ℕ) (expose : Bool)
    (k : ℕ) (r due t : V → ℕ) : Fault V → Prop
  | .endpoint e => e ∈ tests ∧ (e.before = false ∨ e.after = false)
  | .capacity i n => (batch U t i).card = n ∧ k < n
  | .window v => v ∈ U ∧ (t v < r v ∨ due v < t v)
  | .precedence x y => (y,x) ∈ needs tests ∧
      (t y < t x ∨ expose = true ∧ y ≠ x ∧ t y ≤ t x)
  | .delay e => e ∈ tests ∧ e.rightOnly = false ∧ t e.right < t e.left + D e

theorem mem_faults (nodup : ids.Nodup) (f : Fault V) :
    f ∈ faults tests ids D expose k r due t ↔
      Fault.applies tests ids.toFinset D expose k r due t f := by
  cases f <;> simp [faults, Fault.applies, occupancy_eq nodup]
  case capacity i n =>
    constructor
    · rintro ⟨v,⟨_,over⟩,rfl,rfl⟩
      exact ⟨rfl,over⟩
    · rintro ⟨rfl,over⟩
      obtain ⟨v,hv⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) over)
      obtain ⟨mem,eq⟩ := mem_filter.mp hv
      exact ⟨v,⟨List.mem_toFinset.mp mem, by rwa [eq]⟩,eq,by rw [eq]⟩

#print axioms faults_iff
#print axioms mem_faults
#print axioms optimal_iff
#print axioms search_iff
#print axioms schedule_iff
#print axioms checked_plan
#print axioms order_iff
#print axioms certificate_iff
#print axioms synthesis_iff
#print axioms ranked_iff
#print axioms feasible_iff

end Paper.Windows
