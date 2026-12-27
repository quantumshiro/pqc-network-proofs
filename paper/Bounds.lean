import Bridge

/-!
# A lower bound on completion from groups of senders

A feasible schedule must pack all switches into the available slots.
Reapply this same counting argument to senders with a common lower
bound and a common required gap to their receiver, then to all sites
with the same lower bound. Any order of visits gives a valid bound.
-/
namespace Paper.Bounds

open Finset NetworkPQC.Migration Paper.Windows

set_option autoImplicit false

variable {U : Finset ℕ} {t r due : ℕ → ℕ} {H k : ℕ}
  {tests : List (Test ℕ)} {D : Test ℕ → ℕ} {expose : Bool}
  {ids : List ℕ}

/-- If m distinct sites all switch between a and H-d, at least
floor((m-1)/k) index increments separate the first and last slot. -/
theorem packing {a d : ℕ} (cap : AtMost U t k) (once : ids.Nodup)
    (nonempty : ids ≠ []) (within : ∀ x ∈ ids, x ∈ U ∧ a ≤ t x ∧ t x + d ≤ H) :
    a + (ids.length-1) / k + d ≤ H := by
  let X := ids.toFinset
  let s := fun x => t x - a
  have shifted : AtMost X s k := by
    intro i
    refine (card_le_card ?_).trans (cap (i+a))
    intro x hx
    obtain ⟨mem,eq⟩ := mem_filter.mp hx
    have wx := within x (List.mem_toFinset.mp mem)
    exact mem_filter.mpr ⟨wx.1, by dsimp [s] at eq; omega⟩
  have finish : ∀ x ∈ X, s x ≤ H-d-a := by
    intro x hx
    have wx := within x (List.mem_toFinset.mp hx)
    dsimp [s]
    omega
  have room := Paper.Policy.slots shifted finish
  unfold X at room
  rw [List.toFinset_card_of_nodup once] at room
  obtain ⟨x,mem⟩ := List.exists_mem_of_ne_nil _ nonempty
  have wx := within x mem
  have pos := List.length_pos_of_ne_nil nonempty
  have hk : 0 < k := by
    by_contra! z
    rw [show k = 0 by omega, Nat.mul_zero] at room
    omega
  have : (ids.length-1)/k < H-d-a+1 := (Nat.div_lt_iff_lt_mul hk).mpr (by omega)
  omega

abbrev Inputs := List (ℕ × ℕ)

private def group (lo : ℕ → ℕ) (p : ℕ × ℕ) := (lo p.1,p.2)

/-- Count all sites together from index zero, and count each group with
the same lower bound and lag separately. Empty lists give bound zero. -/
def packed (xs : Inputs) (lo : ℕ → ℕ) (k : ℕ) : ℕ :=
  let counts := histogram (group lo) xs
  xs.foldl (fun a p =>
    max a (lo p.1 + (counts.getD (group lo p) 0 - 1) / k + p.2)) ((xs.length-1)/k)

private theorem fold_max_le {α : Type} {xs : List α} {v : α → ℕ} {a n : ℕ}
    (start : a ≤ n) (step : ∀ x ∈ xs, v x ≤ n) :
    xs.foldl (fun b x => max b (v x)) a ≤ n := by
  induction xs generalizing a with
  | nil => exact start
  | cons x xs ih =>
    apply ih (max_le start (step x (by simp)))
    exact fun y hy => step y (by simp [hy])

/-- Give every member the full group size when bounding this calculation
from above. This auxiliary inequality is used to establish a shortfall. -/
theorem packed_upper {xs : Inputs} {lo : ℕ → ℕ}
    (bounded : ∀ p ∈ xs, lo p.1 + (xs.length-1)/k + p.2 ≤ H) :
    packed xs lo k ≤ H := by
  by_cases empty : xs = []
  · simp [empty,packed]
  unfold packed
  apply fold_max_le
  · obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ empty
    have := bounded p hp
    omega
  · intro p hp
    rw [histogram_eq]
    have shorter := List.length_filter_le (fun q => group lo q == group lo p) xs
    have smaller := Nat.div_le_div_right (Nat.sub_le_sub_right shorter 1) (c := k)
    have := bounded p hp
    omega

theorem packed_le {xs : Inputs} {lo : ℕ → ℕ} (cap : AtMost U t k)
    (once : (xs.map Prod.fst).Nodup)
    (usable : ∀ p ∈ xs, p.1 ∈ U ∧ lo p.1 ≤ t p.1 ∧ t p.1 + p.2 ≤ H) :
    packed xs lo k ≤ H := by
  by_cases empty : xs = []
  · simp [empty, packed]
  unfold packed
  apply fold_max_le
  · have start := packing (a := 0) (d := 0) (H := H) cap once (by simpa) (by
      intro x hx
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
      have ok := usable p hp
      exact ⟨ok.1, Nat.zero_le _, by omega⟩)
    simpa using start
  · intro p hp
    rw [histogram_eq]
    let ys := xs.filter fun q => group lo q == group lo p
    have sub : (ys.map Prod.fst).Sublist (xs.map Prod.fst) := List.filter_sublist.map _
    have mem : p ∈ ys := List.mem_filter.mpr ⟨hp,by simp⟩
    have ne : ys.map Prod.fst ≠ [] := List.ne_nil_of_mem (List.mem_map_of_mem mem)
    have hit := packing (a := lo p.1) (d := p.2) (H := H) cap (once.sublist sub) ne (by
      intro x hx
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
      obtain ⟨inxs,same⟩ := List.mem_filter.mp hq
      have ok := usable q inxs
      simp [group] at same
      exact ⟨ok.1,same.1 ▸ ok.2.1,same.2 ▸ ok.2.2⟩)
    simpa [ys] using hit

/-! Index the feeds whose receiver cannot accept an old sender in its
new state. One necessary condition per ordered pair suffices for a lower
bound. Other constraints, including local upper bounds, still matter for
the independent feasibility test. -/
abbrev IndexMap := Std.HashMap ℕ ℕ
abbrev Incoming := Std.HashMap ℕ IndexMap

def lag (D : Test ℕ → ℕ) (expose : Bool) (e : Test ℕ) :=
  max (D e) (if expose = true ∧ e.left ≠ e.right then 1 else 0)

def addFeed (D : Test ℕ → ℕ) (expose : Bool) (g : Incoming) (e : Test ℕ) : Incoming :=
  if e.rightOnly then g
  else g.insert e.right ((g.getD e.right ∅).insert e.left (lag D expose e))

def Sound (U : Finset ℕ) (t : ℕ → ℕ) (g : Incoming) :=
  ∀ y x d, (g.getD y ∅)[x]? = some d → x ∈ U ∧ t x + d ≤ t y

def Recorded (R : ℕ → ℕ → ℕ → Prop) (g : Incoming) :=
  ∀ y x d, (g.getD y ∅)[x]? = some d → R y x d

theorem recorded_feeds {R : ℕ → ℕ → ℕ → Prop}
    (valid : ∀ e ∈ tests, e.rightOnly = false → R e.right e.left (lag D expose e)) :
    Recorded R (tests.foldl (addFeed D expose) ∅) := by
  suffices ∀ xs : List (Test ℕ), xs ⊆ tests → ∀ g : Incoming, Recorded R g →
      Recorded R (xs.foldl (addFeed D expose) g) by
    exact this tests (by simp) ∅ (by intro y x d; simp)
  intro xs
  induction xs with
  | nil => exact fun _ _ h => h
  | cons e es ih =>
    intro sub g h
    apply ih (fun a ha => sub (List.mem_cons_of_mem _ ha))
    unfold addFeed
    split
    · exact h
    · next blocked =>
      have use := valid e (sub (by simp)) (by simpa using blocked)
      intro y x d hit
      by_cases ry : e.right = y
      · subst y
        rw [Std.HashMap.getD_insert_self, Std.HashMap.getElem?_insert] at hit
        split at hit
        · next same =>
          have eq : e.left = x := by simpa using same
          subst x
          have eq' := Option.some.inj hit
          subst d
          exact use
        · exact h _ _ _ hit
      · rw [Std.HashMap.getD_insert, ite_eq_right (by simpa using ry)] at hit
        exact h _ _ _ hit

theorem sound_feeds (scope : Scoped tests U) (plan : Plan tests U D expose k r due t) :
    Sound U t (tests.foldl (addFeed D expose) ∅) := by
  have valid : ∀ e ∈ tests, e.rightOnly = false →
      e.left ∈ U ∧ t e.left + lag D expose e ≤ t e.right := by
    intro e he must
    have transit := (inFlight_iff.mp plan.2.2.1).2.2 e he must
    refine ⟨(scope _ he).1, ?_⟩
    unfold lag
    split
    · next mixed =>
      have relation : Depends (needs tests) e.right e.left :=
        List.mem_flatMap.mpr ⟨e,he,mem_needs.mpr (.inr ⟨must,rfl,rfl⟩)⟩
      have separated := ((interleaved_iff scope).mp (plan.2.2.2 mixed.1)).2
        relation (Ne.symm mixed.2)
      omega
    · omega
  exact recorded_feeds (R := fun y x d => x ∈ U ∧ t x + d ≤ t y) valid

def read (r : ℕ → ℕ) (b : IndexMap) (x : ℕ) := b.getD x (r x)

def advance (g : Incoming) (r : ℕ → ℕ) (k : ℕ) (b : IndexMap) (y : ℕ) : IndexMap :=
  b.insert y (max (read r b y) (packed (g.getD y ∅).toList (read r b) k))

theorem sweep_le {g : Incoming} (valid : Sound U t g) (cap : AtMost U t k)
    (released : ∀ x ∈ U, r x ≤ t x) (visit : List ℕ) :
    ∀ x ∈ U, read r (visit.foldl (advance g r k) ∅) x ≤ t x := by
  suffices ∀ b : IndexMap, (∀ x ∈ U, read r b x ≤ t x) →
      ∀ x ∈ U, read r (visit.foldl (advance g r k) b) x ≤ t x by
    exact this ∅ (by simpa [read] using released)
  induction visit with
  | nil => exact fun _ h => h
  | cons y ys ih =>
    intro b good
    apply ih
    intro x hx
    simp only [read, advance, Std.HashMap.getD_insert, beq_iff_eq]
    split
    · next same =>
      subst y
      apply max_le (good x hx)
      apply packed_le cap
      · rw [Std.HashMap.map_fst_toList_eq_keys]
        exact Std.HashMap.nodup_keys
      · rintro ⟨a,d⟩ hit
        have ev := valid x a d (Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hit)
        exact ⟨ev.1,good a ev.1,ev.2⟩
    · exact good x hx

/-- The supplied schedule is an ordering hint only. Even a poor or
infeasible hint cannot produce an overestimate. -/
def completionBound (tests : List (Test ℕ)) (ids : List ℕ) (D : Test ℕ → ℕ)
    (expose : Bool) (k : ℕ) (r hint : ℕ → ℕ) : ℕ :=
  let g := tests.foldl (addFeed D expose) ∅
  let visit := ids.mergeSort (fun x y => decide (hint x ≤ hint y))
  let b := visit.foldl (advance g r k) ∅
  packed (ids.map (fun x => (x,0))) (read r b) k

theorem completion_le (once : ids.Nodup) (scope : Scoped tests ids.toFinset)
    (plan : Plan tests ids.toFinset D expose k r due t) (hint : ℕ → ℕ) :
    completionBound tests ids D expose k r hint ≤ ids.toFinset.sup t := by
  apply packed_le plan.2.1
  · simpa [List.map_map, Function.comp_def]
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    have mem := List.mem_toFinset.mpr hx
    exact ⟨mem, sweep_le (sound_feeds scope plan) plan.2.1
      (fun v hv => (plan.1 v hv).1) _ x mem, le_sup (f := t) mem⟩

/-- When a feasible schedule attains the bound it is optimal, with no
restriction on the number of sites and no enumeration of ranks. -/
theorem tight (once : ids.Nodup) (scope : Scoped tests ids.toFinset)
    (ok : (faults tests ids D expose k r due t).isEmpty = true)
    (hit : ids.toFinset.sup t = completionBound tests ids D expose k r t) :
    Plan tests ids.toFinset D expose k r due t ∧
      ∀ s, Plan tests ids.toFinset D expose k r due s → ids.toFinset.sup t ≤ ids.toFinset.sup s :=
  ⟨(faults_iff once scope).mp ok, fun _ plan => hit.le.trans (completion_le once scope plan t)⟩

#print axioms packing
#print axioms completion_le
#print axioms tight


/-! A family exhibiting an unbounded additive gap. For q groups of q
senders, each group advertises to its own receiver with delay q². All
release indices are zero, capacity is one, and visibility may be partial.
Number senders from zero and use the next q IDs for receivers. -/
namespace Forest
variable {q : ℕ}

def feed (q x : ℕ) : Test ℕ := ⟨x, q*q + x/q, true, true, false, true⟩
def links (q : ℕ) := (List.range (q*q)).map (feed q)
def sites (q : ℕ) := Finset.range (q*q+q)

def serial (q x : ℕ) :=
  if x < q*q then x else q*q + ((x - q*q) + 1)*q - 1

abbrev OK (q H : ℕ) (s : ℕ → ℕ) :=
  Plan (links q) (sites q) (fun _ => q*q) true 1 (fun _ => 0) (fun _ => H) s

theorem scope (hq : 2 ≤ q) : Scoped (links q) (sites q) := by
  intro e he
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
  have less := List.mem_range.mp hx
  have d := (Nat.div_lt_iff_lt_mul (by omega : 0 < q)).mpr less
  simp [sites, feed]
  omega

private theorem inGroup {x : ℕ} (hq : 2 ≤ q) :
    x/q*q ≤ x ∧ x < (x/q+1)*q := by
  exact ⟨Nat.div_mul_le_self _ _,(Nat.div_lt_iff_lt_mul (by omega : 0 < q)).mp (Nat.lt_succ_self _)⟩

theorem serial_ok (hq : 2 ≤ q) : OK q (2*(q*q)-1) (serial q) := by
  have pos : 0 < q := by omega
  have square : q ≤ q*q := Nat.le_mul_of_pos_right _ pos
  have ends : endpoints (links q) = true := by
    rw [endpoints, List.all_eq_true]
    intro e he
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp he
    rfl
  have arrival : ∀ e ∈ links q, serial q e.left + q*q ≤ serial q e.right := by
    intro e he
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
    have hx' := List.mem_range.mp hx
    have := (inGroup (x := x) hq).2
    simp only [feed, serial, hx', ite_true, Nat.not_lt.mpr (Nat.le_add_right _ _),
      ite_false, Nat.add_sub_cancel_left]
    omega
  have sep : Separated (needs (links q)) (serial q) := by
    intro y x dep _
    obtain ⟨e,he,pair⟩ := List.mem_flatMap.mp dep
    rcases mem_needs.mp pair with ⟨bad,_,_⟩ | ⟨_,rfl,rfl⟩
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
      contradiction
    · have := arrival e he
      omega
  refine ⟨?_,?_,inFlight_iff.mpr ⟨ends,sep.ordered,fun e he _ => arrival e he⟩,
    fun _ => (interleaved_iff (scope hq)).mpr ⟨ends,sep⟩⟩
  · intro x hx
    have small := mem_range.mp hx
    refine ⟨Nat.zero_le _,?_⟩
    change serial q x ≤ 2*(q*q)-1
    unfold serial
    split
    · omega
    · have := Nat.mul_le_mul_right q (show x-q*q+1 ≤ q by omega)
      omega
  · intro i
    apply card_le_one_iff.mpr
    intro x y hx hy
    have eq := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    have high (z : ℕ) : q ≤ (z-q*q+1)*q := Nat.le_mul_of_pos_left _ (by omega)
    have := high x
    have := high y
    unfold serial at eq
    split at eq <;> split at eq
    · exact eq
    · omega
    · omega
    · have same : (x-q*q+1)*q = (y-q*q+1)*q := by omega
      have := Nat.eq_of_mul_eq_mul_right pos same
      omega

theorem finish_iff (hq : 2 ≤ q) :
    (∃ s, OK q H s) ↔ 2*(q*q)-1 ≤ H := by
  constructor
  · rintro ⟨s,plan⟩
    have sq : q ≤ q*q := Nat.le_mul_of_pos_right _ (by omega)
    have hits : ∀ x ∈ List.range (q*q), x ∈ sites q ∧ 0 ≤ s x ∧ s x + q*q ≤ H := by
      intro x hx
      have mem : feed q x ∈ links q := List.mem_map_of_mem hx
      have inside := scope hq _ mem
      have time := (inFlight_iff.mp plan.2.2.1).2.2 _ mem rfl
      exact ⟨inside.1,Nat.zero_le _,time.trans (plan.1 _ inside.2).2⟩
    have ne : List.range (q*q) ≠ [] := by
      intro e
      have c := congrArg List.length e
      simp only [List.length_range,List.length_nil] at c
      omega
    have pack := packing plan.2.1 List.nodup_range ne hits
    simp at pack
    omega
  · intro enough
    have good := serial_ok hq
    exact ⟨_,fun x hx => ⟨Nat.zero_le _, (good.1 x hx).2.trans enough⟩,good.2⟩

def graph (q : ℕ) := (links q).foldl (addFeed (fun _ => q*q) true) ∅

theorem origin (hq : 2 ≤ q) {x y d : ℕ} (hit : (x,d) ∈ ((graph q).getD y ∅).toList) :
    x < q*q ∧ y = q*q + x/q ∧ d = q*q := by
  have sq : q ≤ q*q := Nat.le_mul_of_pos_right _ (by omega)
  have ok : Recorded (fun y x d => x < q*q ∧ y = q*q + x/q ∧ d = q*q) (graph q) := by
    unfold graph
    apply recorded_feeds
    intro e he _
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    refine ⟨List.mem_range.mp ha, rfl, ?_⟩
    simp only [lag]
    apply max_eq_left
    split <;> omega
  exact ok y x d (Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hit)

/-- Each receiver has at most q distinct senders. -/
theorem fanin (hq : 2 ≤ q) (y : ℕ) :
    ((graph q).getD y ∅).toList.length ≤ q := by
  let xs := ((graph q).getD y ∅).toList.map Prod.fst
  have once : xs.Nodup := by
    unfold xs
    rw [Std.HashMap.map_fst_toList_eq_keys]
    exact Std.HashMap.nodup_keys
  let i := y-q*q
  have sub : xs.toFinset ⊆ Ico (i*q) ((i+1)*q) := by
    intro x hx
    obtain ⟨⟨v,d⟩,mem,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    have row := (origin hq mem).2.1
    have eq : i = v/q := by unfold i; rw [row, Nat.add_sub_cancel_left]
    rw [eq]
    exact mem_Ico.mpr (inGroup hq)
  have c := card_le_card sub
  rw [Nat.card_Ico, List.toFinset_card_of_nodup once, Nat.add_mul, Nat.one_mul] at c
  simpa [xs] using c

def Capped (q : ℕ) (b : IndexMap) :=
  ∀ x, read (fun _ => 0) b x ≤ (if x < q*q then 0 else q*q+q-1)

theorem capped (hq : 2 ≤ q) (visit : List ℕ) :
    Capped q (visit.foldl (advance (graph q) (fun _ => 0) 1) ∅) := by
  suffices ∀ b, Capped q b →
      Capped q (visit.foldl (advance (graph q) (fun _ => 0) 1) b) by
    exact this ∅ (by intro x; simp [read])
  induction visit with
  | nil => exact fun _ h => h
  | cons y ys ih =>
    intro b bound
    apply ih
    intro x
    simp only [read,advance,Std.HashMap.getD_insert,beq_iff_eq]
    split
    · next same =>
      subst x
      apply max_le (bound y)
      let xs := ((graph q).getD y ∅).toList
      by_cases low : y < q*q
      · have empty : xs = [] := by
          by_contra nonempty
          obtain ⟨⟨v,d⟩,mem⟩ := List.exists_mem_of_ne_nil _ nonempty
          exact (Nat.not_le_of_gt low) ((origin hq mem).2.1.symm ▸ Nat.le_add_right (q*q) (v/q))
        change packed xs _ _ ≤ _
        simp [empty, packed]
      · rw [ite_eq_right low]
        unfold packed
        have count : xs.length ≤ q := fanin hq y
        apply fold_max_le
        · change (xs.length-1)/1 ≤ _
          omega
        · rintro ⟨v,d⟩ hit
          obtain ⟨small,_,rfl⟩ := origin hq hit
          have zero := bound v
          rw [ite_eq_left small] at zero
          rw [histogram_eq, Nat.div_one]
          have lim := (List.length_filter_le (fun p => group (read (fun _ => 0) b) p ==
            group (read (fun _ => 0) b) (v,q*q)) xs).trans count
          unfold xs at lim
          dsimp only
          omega
    · exact bound x

theorem capped_all {b : IndexMap} (hq : 2 ≤ q) (bound : Capped q b) :
    packed ((List.range (q*q+q)).map (fun x => (x,0))) (read (fun _ => 0) b) 1 ≤
      q*q+2*q-2 := by
  let xs := (List.range (q*q+q)).map (fun x => (x,0))
  let lo := read (fun _ => 0) b
  have size : xs.length = q*q+q := by simp [xs]
  unfold packed
  apply fold_max_le
  · change (xs.length-1)/1 ≤ _
    omega
  · intro p hp
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hp
    rw [histogram_eq, Nat.div_one]
    let ys := xs.filter fun e => group lo e == group lo (v,0)
    change lo v + (ys.length-1) + 0 ≤ _
    have total : ys.length ≤ xs.length := List.length_filter_le _ _
    by_cases zero : lo v = 0
    · omega
    · have once : (xs.map Prod.fst).Nodup := by
        simp [xs, List.map_map, Function.comp_def, List.nodup_range]
      have sub : (ys.map Prod.fst).Sublist (xs.map Prod.fst) := List.filter_sublist.map _
      have included : (ys.map Prod.fst).toFinset ⊆ Ico (q*q) (q*q+q) := by
        intro x hx
        obtain ⟨p,hy,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
        obtain ⟨mem,calcEq⟩ := List.mem_filter.mp hy
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp mem
        refine mem_Ico.mpr ⟨?_,List.mem_range.mp hu⟩
        by_contra! below
        have cut := bound u
        rw [ite_eq_left below] at cut
        have eq : lo u = lo v := (Prod.mk.inj (eq_of_beq calcEq)).1
        exact zero (eq ▸ Nat.eq_zero_of_le_zero cut)
      have c := card_le_card included
      rw [Nat.card_Ico, List.toFinset_card_of_nodup (once.sublist sub), List.length_map] at c
      have top : lo v ≤ q*q+q-1 := (bound v).trans (by split <;> omega)
      omega

theorem shortfall (hq : 2 ≤ q) (hint : ℕ → ℕ) :
    completionBound (links q) (List.range (q*q+q)) (fun _ => q*q) true
        1 (fun _ => 0) hint + (q-1)*(q-1) ≤ 2*(q*q)-1 := by
  have restricted : completionBound (links q) (List.range (q*q+q))
      (fun _ => q*q) true 1 (fun _ => 0) hint ≤ q*q+2*q-2 :=
    capped_all hq (capped hq _)
  have sq : 2*q ≤ q*q := Nat.mul_le_mul_right _ hq
  rw [Nat.sub_mul, Nat.mul_sub, Nat.mul_one, Nat.one_mul]
  omega

end Forest

#print axioms Forest.finish_iff
#print axioms Forest.shortfall

end Paper.Bounds
