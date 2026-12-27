import Bounds

/-!
# Counting sites that must share a time interval

A forward sweep gives lower bounds on site times. Reflecting time about the
last switch gives lower bounds on the distance from each site to completion.
For any pair of thresholds, count the sites that must lie between them.
The search proposes thresholds only. The theorem recounts the sites and
works for arbitrary thresholds, visit orders, windows, gaps and capacities.
-/
namespace Paper.Intervals

open Finset NetworkPQC.Migration Paper.Windows Paper.Bounds

set_option autoImplicit false

variable {U : Finset ℕ} {t r due : ℕ → ℕ} {H k : ℕ}
  {tests : List (Test ℕ)} {D : Test ℕ → ℕ} {expose : Bool} {ids : List ℕ}

/-- A common time reflection preserves simultaneous capacity. -/
theorem reflected_capacity (cap : AtMost U t k) (finish : ∀ x ∈ U, t x ≤ H) :
    AtMost U (fun x => H - t x) k := by
  intro i
  refine (card_le_card ?_).trans (cap (H-i))
  intro x hx
  obtain ⟨mem, eq⟩ := mem_filter.mp hx
  have := finish x mem
  exact mem_filter.mpr ⟨mem,by dsimp at eq; omega⟩

/-- Reverse only the retained timing relation. The four test cells
remain labels used to select that relation. This is not a protocol feed. -/
def flip (e : Test ℕ) : Test ℕ := { e with left := e.right, right := e.left }

def backward (tests : List (Test ℕ)) (D : Test ℕ → ℕ) (expose : Bool) :=
  (tests.map flip).foldl (addFeed (D ∘ flip) expose) ∅

theorem sound_backward (scope : Scoped tests U) (plan : Plan tests U D expose k r due t)
    (finish : ∀ x ∈ U, t x ≤ H) :
    Sound U (fun x => H - t x) (backward tests D expose) := by
  apply recorded_feeds (R := fun y x d => x ∈ U ∧ H - t x + d ≤ H - t y)
  intro item inTests
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp inTests
  intro must
  change e.rightOnly = false at must
  have transit := (inFlight_iff.mp plan.2.2.1).2.2 e he must
  have bound := finish _ (scope _ he).2
  refine ⟨(scope _ he).2, ?_⟩
  change H - t e.right + max (D e) (if expose = true ∧ e.right ≠ e.left then 1 else 0)
    ≤ H - t e.left
  split
  · next mixed =>
    have relation : Depends (needs tests) e.right e.left :=
      List.mem_flatMap.mpr ⟨e,he,mem_needs.mpr (.inr ⟨must,rfl,rfl⟩)⟩
    have gap := ((interleaved_iff scope).mp (plan.2.2.2 mixed.1)).2 relation mixed.2
    omega
  · omega

def starts (tests : List (Test ℕ)) (D : Test ℕ → ℕ) (expose : Bool)
    (k : ℕ) (r : ℕ → ℕ) (order : List ℕ) : IndexMap :=
  let incoming := tests.foldl (addFeed D expose) ∅
  order.foldl (advance incoming r k) ∅

def tails (tests : List (Test ℕ)) (D : Test ℕ → ℕ) (expose : Bool)
    (k : ℕ) (order : List ℕ) : IndexMap :=
  let zero := fun _ : ℕ => 0
  order.reverse.foldl (advance (backward tests D expose) zero k) ∅

/-- The two sweeps are independent of the feasible timetable appearing
in the conclusion. It need not agree with the proposed order. -/
theorem bracket (scope : Scoped tests U) (plan : Plan tests U D expose k r due t)
    (finish : ∀ x ∈ U, t x ≤ H) (order : List ℕ) :
    ∀ x ∈ U, read r (starts tests D expose k r order) x ≤ t x ∧
      t x + read (fun _ => 0) (tails tests D expose k order) x ≤ H := by
  intro x hx
  have lo := sweep_le (r := r) (sound_feeds scope plan) plan.2.1
    (fun v hv => (plan.1 v hv).1) order x hx
  have hi := sweep_le (r := fun _ => 0) (sound_backward scope plan finish)
    (reflected_capacity plan.2.1 finish) (fun _ _ => Nat.zero_le _) order.reverse x hx
  have := finish x hx
  change read (fun _ => 0) (tails tests D expose k order) x ≤ H - t x at hi
  exact ⟨lo, by omega⟩

structure Witness where
  start : ℕ
  tail : ℕ
  count : ℕ
  deriving Repr

def Witness.bound (w : Witness) (k : ℕ) : ℕ :=
  if w.count = 0 then 0 else w.start + (w.count - 1) / k + w.tail

def recount (ids : List ℕ) (b g : ℕ → ℕ) (a d : ℕ) : Witness :=
  ⟨a,d,(ids.filter (fun x => decide (a ≤ b x ∧ d ≤ g x))).length⟩

/-- A group need not have equal start bounds or a common receiver.
The count is computed afresh using distinct, in-scope identifiers. -/
theorem recount_le {b g : ℕ → ℕ} (once : ids.Nodup)
    (cap : AtMost ids.toFinset t k)
    (valid : ∀ x ∈ ids.toFinset, b x ≤ t x ∧ t x + g x ≤ H) (a d : ℕ) :
    (recount ids b g a d).bound k ≤ H := by
  let xs := ids.filter (fun x => decide (a ≤ b x ∧ d ≤ g x))
  change (if xs.length = 0 then 0 else a + (xs.length-1)/k + d) ≤ H
  split
  · exact Nat.zero_le _
  · next pos =>
    apply packing (ids := xs) cap (once.filter _) (by simpa only [List.length_eq_zero_iff] using pos)
    intro x hx
    obtain ⟨mem,sub⟩ := List.mem_filter.mp hx
    have hit := List.mem_toFinset.mpr mem
    have inBand := of_decide_eq_true sub
    have ok := valid x hit
    exact ⟨hit,by omega,by omega⟩

/-- For each of the 32 largest distinct positive tails and zero, consider
head thresholds in descending order. No assertion about the quality of
the search is needed by the certificate theorem. -/
def propose (ids : List ℕ) (b g : ℕ → ℕ) (k : ℕ) : ℕ × ℕ := Id.run do
  let rows := (ids.map (fun x => (b x,g x))).mergeSort (fun x y => decide (y.1 ≤ x.1))
  let ds := ((Std.HashSet.ofList (rows.map Prod.snd)).toList.filter (· != 0)).mergeSort
    (fun a d => decide (d ≤ a))
  let mut best := 0
  let mut result := (0,0)
  for d in ds.take 32 ++ [0] do
    let mut seen := 0
    for (a,tail) in rows do
      if d ≤ tail then
        let score := a + seen / k + d
        if score > best then
          best := score
          result := (a,d)
        seen := seen + 1
  return result

structure Report where
  grouped : ℕ
  witness : Witness
  deriving Repr

def Report.lower (z : Report) (k : ℕ) : ℕ := max z.grouped (z.witness.bound k)

def inspect (tests : List (Test ℕ)) (ids : List ℕ) (D : Test ℕ → ℕ)
    (expose : Bool) (k : ℕ) (r hint : ℕ → ℕ) : Report :=
  let order := ids.mergeSort (fun x y => decide (hint x ≤ hint y))
  let heads := starts tests D expose k r order
  let ends := tails tests D expose k order
  let b := read r heads
  let g := read (fun _ => 0) ends
  let p := propose ids b g k
  ⟨packed (ids.map (fun x => (x,0))) b k, recount ids b g p.1 p.2⟩

theorem dominates (hint : ℕ → ℕ) :
    completionBound tests ids D expose k r hint ≤ (inspect tests ids D expose k r hint).lower k :=
  le_max_left _ _

theorem lower_le (once : ids.Nodup) (scope : Scoped tests ids.toFinset)
    (plan : Plan tests ids.toFinset D expose k r due t) (hint : ℕ → ℕ) :
    (inspect tests ids D expose k r hint).lower k ≤ ids.toFinset.sup t := by
  apply max_le (completion_le once scope plan hint)
  exact recount_le once plan.2.1
    (bracket scope plan (fun _ hx => le_sup (f := t) hx) _) _ _

theorem tight (once : ids.Nodup) (scope : Scoped tests ids.toFinset)
    (ok : (faults tests ids D expose k r due t).isEmpty = true)
    (hit : ids.toFinset.sup t = (inspect tests ids D expose k r t).lower k) :
    Plan tests ids.toFinset D expose k r due t ∧
      ∀ s, Plan tests ids.toFinset D expose k r due s → ids.toFinset.sup t ≤ ids.toFinset.sup s :=
  ⟨(faults_iff once scope).mp ok, fun _ plan => hit.le.trans (lower_le once scope plan t)⟩

#print axioms bracket
#print axioms recount_le
#print axioms dominates
#print axioms lower_le
#print axioms tight

end Paper.Intervals
