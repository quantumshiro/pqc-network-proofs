import Intervals

/-!
# A family missed by both completion tests with uniform delay two

A layer has four senders and four receivers. Three receivers require
distinct pairs among the first three senders. The fourth receiver needs
the fourth sender. Every receiver feeds all four senders in the next
layer. All feeds require a two-index gap. There are two slots per index.

Indices start at zero. A layer in a feasible plan needs at least four
increments from the earliest sender to the last receiver. The two sweeps
permit a fictitious plan using only three. Repetition increases the
shortfall while keeping the capacity and the delay constant.
-/
namespace Paper.Barriers

open Finset NetworkPQC.Migration Paper.Windows Paper.Bounds Paper.Intervals

set_option autoImplicit false

variable {n H : ℕ} {t : ℕ → ℕ}

def arc (x y : ℕ) : Test ℕ := ⟨x,y,true,true,false,true⟩

def pairs : List (ℕ × ℕ) := [(0,4),(1,4),(0,5),(2,5),(1,6),(2,6),(3,7)]

def localFeeds (i : ℕ) : List (Test ℕ) :=
  pairs.map (fun p => arc (8*i+p.1) (8*i+p.2))

def nextFeeds (i : ℕ) : List (Test ℕ) :=
  (List.range 4).flatMap fun x =>
    (List.range 4).map fun y => arc (8*i+4+x) (8*(i+1)+y)

def links (n : ℕ) : List (Test ℕ) :=
  (List.range n).flatMap localFeeds ++ (List.range (n-1)).flatMap nextFeeds

def sites (n : ℕ) := Finset.range (8*n)

abbrev OK (n H : ℕ) (s : ℕ → ℕ) :=
  Plan (links n) (sites n) (fun _ => 2) true 2 (fun _ => 0) (fun _ => H) s

theorem parts {e : Test ℕ} (he : e ∈ links n) :
    (∃ i < n, ∃ p ∈ pairs, e = arc (8*i+p.1) (8*i+p.2)) ∨
    (∃ i, i+1 < n ∧ ∃ x < 4, ∃ y < 4, e = arc (8*i+4+x) (8*(i+1)+y)) := by
  rcases List.mem_append.mp he with h | h
  · obtain ⟨i,hi,he⟩ := List.mem_flatMap.mp h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    exact .inl ⟨i,List.mem_range.mp hi,p,hp,rfl⟩
  · obtain ⟨i,hi,he⟩ := List.mem_flatMap.mp h
    obtain ⟨x,hx,he⟩ := List.mem_flatMap.mp he
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp he
    have := List.mem_range.mp hi
    exact .inr ⟨i,by omega,x,List.mem_range.mp hx,y,List.mem_range.mp hy,rfl⟩

private theorem pair_limits {p : ℕ × ℕ} (mem : p ∈ pairs) :
    p.1 < 4 ∧ 4 ≤ p.2 ∧ p.2 < 8 := by
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem scope (n : ℕ) : Scoped (links n) (sites n) := by
  intro e he
  rcases parts he with ⟨i,hi,p,hp,rfl⟩ | ⟨i,hi,x,hx,y,hy,rfl⟩
  · have := pair_limits hp
    simp only [sites,mem_range,arc]
    omega
  · simp only [sites,mem_range,arc]
    omega

theorem next_mem {i x y : ℕ} (hi : i+1 < n) (hx : x < 4) (hy : y < 4) :
    arc (8*i+4+x) (8*(i+1)+y) ∈ links n := by
  apply List.mem_append.mpr
  right
  exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega), List.mem_flatMap.mpr
    ⟨x,List.mem_range.mpr hx,List.mem_map.mpr ⟨y,List.mem_range.mpr hy,rfl⟩⟩⟩

private theorem no_three {i j a b c : ℕ} (cap : AtMost (sites n) t 2)
    (hi : i < n) (ab : a < b) (bc : b < c) (hc : c < 8) :
    ¬(t (8*i+a) = j ∧ t (8*i+b) = j ∧ t (8*i+c) = j) := by
  rintro ⟨ta,tb,tc⟩
  have sub : ({8*i+a,8*i+b,8*i+c} : Finset ℕ) ⊆ batch (sites n) t j := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact mem_filter.mpr ⟨mem_range.mpr (by omega),ta⟩
    · exact mem_filter.mpr ⟨mem_range.mpr (by omega),tb⟩
    · exact mem_filter.mpr ⟨mem_range.mpr (by omega),tc⟩
  have count := (card_le_card sub).trans (cap j)
  rw [card_insert_of_notMem (by simp; omega),card_insert_of_notMem (by simp; omega),
      card_singleton] at count
  omega

/-- If all four receivers had finished by a+3, at least two would
have switched by a+2. Any two require at least three distinct senders
by a, contradicting capacity. -/
theorem one_layer {i a : ℕ} (hi : i < n) (plan : OK n H t)
    (base : ∀ x < 4, a ≤ t (8*i+x)) :
    ∃ y < 4, a+4 ≤ t (8*i+4+y) := by
  have edge (x y : ℕ) (h : (x,y) ∈ pairs) : t (8*i+x)+2 ≤ t (8*i+y) := by
    have he : arc (8*i+x) (8*i+y) ∈ links n :=
      List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,
        List.mem_map.mpr ⟨(x,y),h,rfl⟩⟩))
    exact (inFlight_iff.mp plan.2.2.1).2.2 _ he rfl
  by_contra! early
  have h0 := base 0 (by decide)
  have h1 := base 1 (by decide)
  have h2 := base 2 (by decide)
  have h3 := base 3 (by decide)
  have h04 := edge 0 4 (by decide)
  have h14 := edge 1 4 (by decide)
  have h05 := edge 0 5 (by decide)
  have h25 := edge 2 5 (by decide)
  have h16 := edge 1 6 (by decide)
  have h26 := edge 2 6 (by decide)
  have h37 := edge 3 7 (by decide)
  have h4 := early 0 (by decide)
  have h5 := early 1 (by decide)
  have h6 := early 2 (by decide)
  have h7 := early 3 (by decide)
  have l0 := no_three (j := a) (a := 0) (b := 1) (c := 2) plan.2.1 hi
    (by decide) (by decide) (by decide)
  have l1 := no_three (j := a) (a := 0) (b := 1) (c := 3) plan.2.1 hi
    (by decide) (by decide) (by decide)
  have l2 := no_three (j := a) (a := 0) (b := 2) (c := 3) plan.2.1 hi
    (by decide) (by decide) (by decide)
  have l3 := no_three (j := a) (a := 1) (b := 2) (c := 3) plan.2.1 hi
    (by decide) (by decide) (by decide)
  have u0 := no_three (j := a+3) (a := 4) (b := 5) (c := 6) plan.2.1 hi
    (by decide) (by decide) (by decide)
  have u1 := no_three (j := a+3) (a := 4) (b := 5) (c := 7) plan.2.1 hi
    (by decide) (by decide) (by decide)
  have u2 := no_three (j := a+3) (a := 4) (b := 6) (c := 7) plan.2.1 hi
    (by decide) (by decide) (by decide)
  have u3 := no_three (j := a+3) (a := 5) (b := 6) (c := 7) plan.2.1 hi
    (by decide) (by decide) (by decide)
  simp only [Nat.add_assoc, Nat.reduceAdd] at h4 h5 h6 h7
  omega

theorem first_in_layer (plan : OK n H t) {i : ℕ} (hi : i < n) :
    ∀ x < 4, 6*i ≤ t (8*i+x) := by
  induction i with
  | zero => intro x _; exact Nat.zero_le _
  | succ i ih =>
    intro x hx
    have sub : i < n := by omega
    obtain ⟨y,hy,late⟩ := one_layer sub plan (ih sub)
    have next := (inFlight_iff.mp plan.2.2.1).2.2 _ (next_mem hi hy hx) rfl
    change t (8*i+4+y)+2 ≤ t (8*(i+1)+x) at next
    omega

theorem necessary (pos : 0 < n) (plan : OK n H t) : 6*n-2 ≤ H := by
  have hi : n-1 < n := by omega
  obtain ⟨y,hy,late⟩ := one_layer hi plan (first_in_layer plan hi)
  have last := (plan.1 (8*(n-1)+4+y) (mem_range.mpr (by omega))).2
  change t (8*(n-1)+4+y) ≤ H at last
  omega
/-- The eight relative indices are 0,0,1,1,2,3,3,4. -/
def index (x : ℕ) : ℕ := x/2 + if x = 5 ∨ x = 7 then 1 else 0

def actual (x : ℕ) : ℕ := 6*(x/8) + index (x%8)

theorem in_layer (i : ℕ) {x : ℕ} (hx : x < 8) :
    actual (8*i+x) = 6*i + index x := by
  unfold actual
  rw [show (8*i+x)/8 = i by omega,show (8*i+x)%8 = x by omega]

private theorem capacity {s : ℕ → ℕ} (U : Finset ℕ)
    (different : ∀ x y, s x = s y → x%2 = y%2 → x = y) :
    AtMost U s 2 := by
  intro i
  rw [← card_range 2]
  refine card_le_card_of_injOn (fun x => x%2) (fun x _ => mem_range.mpr (Nat.mod_lt x (by decide))) ?_
  intro x hx y hy eq
  exact different x y ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) eq

theorem actual_ok (n : ℕ) : OK n (6*n-2) actual := by
  have ends : endpoints (links n) = true := by
    rw [endpoints, List.all_eq_true]
    intro e he
    rcases parts he with ⟨_,_,_,_,rfl⟩ | ⟨_,_,_,_,_,_,rfl⟩ <;> rfl
  have arrival : ∀ e ∈ links n, actual e.left + 2 ≤ actual e.right := by
    intro e he
    rcases parts he with ⟨i,hi,p,hp,rfl⟩ | ⟨i,hi,x,hx,y,hy,rfl⟩
    · obtain ⟨l,_,r⟩ := pair_limits hp
      simp only [arc,in_layer i (show p.1 < 8 by omega),in_layer i r]
      have gap : index p.1 + 2 ≤ index p.2 := by
        simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      omega
    · change actual (8*i+4+x) + 2 ≤ actual (8*(i+1)+y)
      rw [Nat.add_assoc,in_layer i (show 4+x < 8 by omega),in_layer (i+1) (show y < 8 by omega)]
      unfold index
      split <;> split <;> omega
  have sep : Separated (needs (links n)) actual := by
    intro y x dep _
    obtain ⟨e,he,pair⟩ := List.mem_flatMap.mp dep
    rcases mem_needs.mp pair with ⟨bad,_,_⟩ | ⟨_,rfl,rfl⟩
    · rcases parts he with ⟨_,_,_,_,rfl⟩ | ⟨_,_,_,_,_,_,rfl⟩ <;> contradiction
    · have := arrival e he
      omega
  refine ⟨?_,?_,inFlight_iff.mpr ⟨ends,sep.ordered,fun e he _ => arrival e he⟩,
    fun _ => (interleaved_iff (scope n)).mpr ⟨ends,sep⟩⟩
  · intro x hx
    have := mem_range.mp hx
    refine ⟨Nat.zero_le _,?_⟩
    change actual x ≤ 6*n-2
    unfold actual index
    split <;> omega
  · apply capacity
    intro x y eq parity
    unfold actual index at eq
    split at eq <;> split at eq <;> omega

theorem finish_iff (pos : 0 < n) :
    (∃ s, OK n H s) ↔ 6*n-2 ≤ H := by
  constructor
  · rintro ⟨s,plan⟩
    exact necessary pos plan
  · intro enough
    have good := actual_ok n
    exact ⟨_,fun x hx => ⟨Nat.zero_le _,(good.1 x hx).2.trans enough⟩,good.2⟩

#print axioms finish_iff
/-! Upper bounds on both sweeps, independent of the order. At a receiver
within a layer there are at most two incoming feeds. Across the boundary
between successive layers there are four. Reflection exchanges these roles. -/

private def Covered (upper : ℕ → ℕ) (allowed : ℕ → Finset ℕ) (g : Incoming) : Prop :=
  Recorded (fun y x d => x ∈ allowed y ∧
    upper x + ((allowed y).card-1)/2 + d ≤ upper y) g

private theorem capped {upper : ℕ → ℕ} {allowed : ℕ → Finset ℕ} {g : Incoming}
    (ok : Covered upper allowed g) (visit : List ℕ) (x : ℕ) :
    read (fun _ => 0) (visit.foldl (advance g (fun _ => 0) 2) ∅) x ≤ upper x := by
  suffices ∀ b, (∀ y, read (fun _ => 0) b y ≤ upper y) →
      ∀ y, read (fun _ => 0) (visit.foldl (advance g (fun _ => 0) 2) b) y ≤ upper y by
    exact this ∅ (by intro y; simp [Bounds.read]) x
  induction visit with
  | nil => exact fun _ h => h
  | cons y ys ih =>
    intro b bound
    apply ih
    intro v
    simp only [Bounds.read,advance,Std.HashMap.getD_insert,beq_iff_eq]
    split
    · next same =>
      subst v
      refine max_le (bound y) ?_
      let xs := ((g.getD y ∅).toList.map Prod.fst)
      have once : xs.Nodup := by
        unfold xs
        rw [Std.HashMap.map_fst_toList_eq_keys]
        exact Std.HashMap.nodup_keys
      have sub : xs.toFinset ⊆ allowed y := by
        intro a ha
        obtain ⟨⟨x,d⟩,hit,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
        exact (ok y x d (Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hit)).1
      have count := card_le_card sub
      rw [List.toFinset_card_of_nodup once] at count
      unfold xs at count
      rw [List.length_map] at count
      apply packed_upper
      rintro ⟨a,d⟩ mem
      have edge := (ok y a d (Std.HashMap.mem_toList_iff_getElem?_eq_some.mp mem)).2
      have := bound a
      dsimp only
      omega
    · exact bound v

private def partners (base j : ℕ) : Finset ℕ :=
  if j = 0 then {base,base+1} else if j = 1 then {base,base+2}
  else if j = 2 then {base+1,base+2} else {base+3}

private theorem partner_count (base j : ℕ) : (partners base j).card ≤ 2 := by
  unfold partners
  split_ifs <;> simp

private theorem both {p : ℕ × ℕ} (hp : p ∈ pairs) (base : ℕ) :
    base+p.1 ∈ partners base (p.2%4) ∧ base+p.2 ∈ partners (base+4) p.1 := by
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [partners,Nat.add_assoc]

private def incoming (y : ℕ) : Finset ℕ :=
  if y%8 < 4 then Ico (8*(y/8)-4) (8*(y/8)) else partners (8*(y/8)) (y%4)

private def outgoing (x : ℕ) : Finset ℕ :=
  if x%8 < 4 then partners (8*(x/8)+4) (x%4) else Ico (8*(x/8+1)) (8*(x/8+1)+4)

def headBound (x : ℕ) := 5*(x/8) + 2*(x%8/4)
def tailBound (n x : ℕ) := 5*(n-1-x/8) + 2 - 2*(x%8/4)

private theorem to_right (n : ℕ) :
    Covered headBound incoming ((links n).foldl (addFeed (fun _ => 2) true) ∅) := by
  apply recorded_feeds
  intro e he _
  have delay : lag (fun _ => 2) true e = 2 := by unfold lag; split <;> rfl
  rw [delay]
  rcases parts he with ⟨i,hi,p,hp,rfl⟩ | ⟨i,hi,x,hx,y,hy,rfl⟩
  · have := pair_limits hp
    simp only [arc,incoming,headBound,show (8*i+p.2)/8 = i by omega,
      show (8*i+p.1)/8 = i by omega,show (8*i+p.2)%4 = p.2%4 by omega,
      ite_eq_right (show ¬(8*i+p.2)%8 < 4 by omega)]
    exact ⟨(both hp (8*i)).1, by have := partner_count (8*i) (p.2%4); omega⟩
  · simp only [arc,incoming,headBound,show (8*(i+1)+y)/8 = i+1 by omega,
      show (8*i+4+x)/8 = i by omega,ite_eq_left (show (8*(i+1)+y)%8 < 4 by omega),
      mem_Ico,Nat.card_Ico]
    omega

private theorem to_left (n : ℕ) :
    Covered (tailBound n) outgoing (backward (links n) (fun _ => 2) true) := by
  apply recorded_feeds
  intro z hz _
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hz
  have delay : lag ((fun _ => 2) ∘ flip) true (flip e) = 2 := by unfold lag; split <;> rfl
  rw [delay]
  rcases parts he with ⟨i,hi,p,hp,rfl⟩ | ⟨i,hi,x,hx,y,hy,rfl⟩
  · have := pair_limits hp
    simp only [Intervals.flip,arc,outgoing,tailBound,show (8*i+p.2)/8 = i by omega,
      show (8*i+p.1)/8 = i by omega,show (8*i+p.1)%4 = p.1 by omega,
      ite_eq_left (show (8*i+p.1)%8 < 4 by omega)]
    exact ⟨(both hp (8*i)).2,by have := partner_count (8*i+4) p.1; omega⟩
  · simp only [Intervals.flip,arc,outgoing,tailBound,show (8*(i+1)+y)/8 = i+1 by omega,
      show (8*i+4+x)/8 = i by omega,ite_eq_right (show ¬(8*i+4+x)%8 < 4 by omega),
      mem_Ico,Nat.card_Ico]
    omega

/-- The fictitious indices are 0,0,1,1,2,2,3,3 relative to 5*i.
They violate a real dependency but meet all computed site brackets. -/
def relaxed (x : ℕ) : ℕ := 5*(x/8) + x%8/2

theorem relaxed_capacity (n : ℕ) : AtMost (sites n) relaxed 2 := by
  apply capacity
  intro x y eq parity
  unfold relaxed at eq
  omega

theorem relaxed_bracket (n : ℕ) (order : List ℕ) :
    ∀ x ∈ sites n,
      read (fun _ => 0) (starts (links n) (fun _ => 2) true 2 (fun _ => 0) order) x ≤ relaxed x ∧
      relaxed x + read (fun _ => 0) (tails (links n) (fun _ => 2) true 2 order) x ≤ 5*n-2 := by
  intro x hx
  have := mem_range.mp hx
  refine ⟨(capped (to_right n) order x).trans ?_,?_⟩
  · unfold headBound relaxed
    omega
  · have tail := capped (to_left n) order.reverse x
    unfold tails
    exact (Nat.add_le_add_left tail (relaxed x)).trans (by
      unfold tailBound relaxed
      omega)
/-- Even trying every pair of thresholds would not repair the loss. -/
theorem any_thresholds (n : ℕ) (order : List ℕ) (a d : ℕ) :
    (recount (List.range (8*n))
      (Bounds.read (fun _ => 0) (starts (links n) (fun _ => 2) true 2 (fun _ => 0) order))
      (Bounds.read (fun _ => 0) (tails (links n) (fun _ => 2) true 2 order))
      a d).bound 2 ≤ 5*n-2 := by
  apply recount_le (t := relaxed) List.nodup_range
  · rw [show (List.range (8*n)).toFinset = sites n by ext; simp [sites]]
    exact relaxed_capacity n
  · rw [show (List.range (8*n)).toFinset = sites n by ext; simp [sites]]
    exact relaxed_bracket n order

theorem grouped_cap (n : ℕ) (hint : ℕ → ℕ) :
    completionBound (links n) (List.range (8*n)) (fun _ => 2) true 2 (fun _ => 0) hint
      ≤ 5*n-2 := by
  let order := (List.range (8*n)).mergeSort (fun x y => decide (hint x ≤ hint y))
  apply packed_le (relaxed_capacity n)
  · simp [List.map_map,Function.comp_def,List.nodup_range]
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    have mem : x ∈ sites n := mem_range.mpr (List.mem_range.mp hx)
    have ok := relaxed_bracket n order x mem
    exact ⟨mem,ok.1, (Nat.add_le_add_left (Nat.zero_le _) _).trans ok.2⟩

/-- For any positive number n of layers, the lower bound misses the
optimal finish by at least n, even with the submitted order as a hint. -/
theorem shortfall (pos : 0 < n) (hint : ℕ → ℕ) :
    (inspect (links n) (List.range (8*n)) (fun _ => 2) true 2 (fun _ => 0) hint).lower 2
      + n ≤ 6*n-2 := by
  have upper :
      (inspect (links n) (List.range (8*n)) (fun _ => 2) true 2 (fun _ => 0) hint).lower 2
      ≤ 5*n-2 := max_le (grouped_cap n hint) (any_thresholds n _ _ _)
  omega

#print axioms any_thresholds
#print axioms shortfall
end Paper.Barriers
