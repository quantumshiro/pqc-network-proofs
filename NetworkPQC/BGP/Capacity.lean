import NetworkPQC.BGP.Validation

/-!
# UPDATE size and feasible segment counts

All arithmetic is over ℕ. No subtraction or conversion to a field width is
performed before the complete size has been compared with the session budget.
-/

namespace NetworkPQC.BGP

variable {S PK : Type}

def fixedBytes (other : Nat) (widths : List Nat) : Nat :=
  other + 2 + 3 * widths.length

def perHop (widths : List Nat) : Nat :=
  6 + (widths.map (22 + ·)).sum

/-- For constant-size signatures. The argument 'other' is the overhead
outside the path value, including its attribute header. -/
def forecast (other : Nat) (widths : List Nat) (hops : Nat) : Nat :=
  fixedBytes other widths + hops * perHop widths

def capacity (extended : Bool) (other : Nat) (widths : List Nat) : Nat :=
  (limit extended - fixedBytes other widths) / perHop widths

/-- Necessary and sufficient on nonempty paths, including the case where
the fixed fields alone exceed the budget. -/
theorem fits_iff (extended : Bool) (other : Nat) (widths : List Nat)
    {n : Nat} (positive : 0 < n) :
    forecast other widths n ≤ limit extended ↔ n ≤ capacity extended other widths := by
  have hu : 0 < perHop widths := by unfold perHop; omega
  have hm := Nat.mul_pos positive hu
  unfold forecast capacity
  rw [Nat.le_div_iff_mul_le hu]
  omega

theorem overhead_min (n : Prefix) (extra : Nat) : 44 ≤ overhead n extra := by
  unfold overhead
  cases n.afi <;> simp <;> omega

theorem cost_constant (size : S → Nat) (ss : List (Segment S)) {width : Nat}
    (hc : ∀ s ∈ ss, size s.sig = width) :
    blockBytes size (some ss) = 3 + ss.length * (22 + width) := by
  rw [blockBytes]
  congr 1
  induction ss with
  | nil => simp
  | cons s ss ih =>
    simp only [List.forall_mem_cons] at hc
    simp only [List.map_cons, List.sum_cons, segmentBytes, hc.1, ih hc.2, List.length_cons,
      Nat.succ_mul]
    omega

theorem cost_lower (size : S → Nat) (ss : List (Segment S)) (width : Nat)
    (lo : ∀ seg ∈ ss, width ≤ size seg.sig) :
    3 + ss.length * (22 + width) ≤ blockBytes size (some ss) := by
  rw [blockBytes]
  apply Nat.add_le_add_left
  induction ss with
  | nil => simp
  | cons s ss ih =>
    rw [List.forall_mem_cons] at lo
    have := ih lo.2
    have hx := lo.1
    simp only [List.map_cons, List.sum_cons, segmentBytes, List.length_cons, Nat.succ_mul]
    omega

/-- A present block induces one width in the forecast. -/
def widthList (o : Option (List (Segment S))) (width : Nat) : List Nat :=
  if o.isSome then [width] else []

theorem aligned_cost {o : Option (List (Segment S))} {size : S → Nat}
    {n width : Nat} (ha : aligned n size o = true)
    (hc : ∀ ss, o = some ss → ∀ s ∈ ss, size s.sig = width) :
    blockBytes size o = 3 * (widthList o width).length +
      n * ((widthList o width).map (22 + ·)).sum := by
  cases o with
  | none => simp [widthList, blockBytes]
  | some ss =>
    simp only [aligned, Bool.and_eq_true, decide_eq_true_eq] at ha
    rw [cost_constant size ss (hc ss rfl), ha.1]
    simp [widthList]

/-- Exact correspondence with the concrete size calculation for an update
whose signature lengths agree within each present block. -/
theorem forecast_exact {c : Crypto PK S} {s : Session} {u : Update S}
    (hw : WellFormed c s u) (width : Lane → Nat)
    (hc : ∀ l ss, u.block l = some ss → ∀ seg ∈ ss, c.size l seg.sig = width l) :
    u.bytes c = forecast (overhead u.nlri u.extraBytes)
      (widthList u.classical (width .classical) ++ widthList u.pq (width .pq)) u.path.length := by
  have h₁ := aligned_cost (hw.blocks .classical) (hc .classical)
  have h₂ := aligned_cost (hw.blocks .pq) (hc .pq)
  simp only [Update.block] at h₁ h₂
  unfold Update.bytes pathBytes forecast fixedBytes perHop
  rw [h₁, h₂, List.length_append, List.map_append, List.sum_append]
  simp only [Nat.mul_add, Nat.mul_comm u.path.length 6]
  omega

def WidthFloor (c : Crypto PK S) (l : Lane) (width : Nat) : Prop :=
  ∀ pk m σ, m.lane = l → c.verify pk m σ = true → width ≤ c.size l σ

/-- Necessary even when the other block has variable-size signatures.
This bound ignores every optional additional byte, so applies to all AFIs. -/
theorem pq_size_lower {c : Crypto PK S} {db : Snapshot PK} {s : Session}
    {u : Update S} (hq : Checked c db s u .pq) (width : Nat)
    (lo : WidthFloor c .pq width) :
    forecast 44 [width] u.path.length ≤ u.bytes c := by
  obtain ⟨ss, hb, he⟩ := hq.block
  have hcost := cost_lower (c.size .pq) ss width (hq.segments hb _ lo)
  change u.pq = some ss at hb
  rw [he] at hcost
  have := overhead_min u.nlri u.extraBytes
  simp only [forecast, fixedBytes, List.length_cons, List.length_nil, perHop, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.mul_add, Update.bytes,
    pathBytes, hb, Nat.mul_comm u.path.length 6]
  simp only [Nat.mul_add] at hcost
  omega

theorem pq_length_bound {c : Crypto PK S} {p : Phase} {db : Snapshot PK}
    {s : Session} {u : Update S} (ha : admit c p db s u = true) (hp : p ≠ .legacy)
    (width : Nat) (lo : WidthFloor c .pq width) :
    u.path.length ≤ capacity s.extended 44 [width] := by
  have h := admit_iff.mp ha
  have positive := List.length_pos_iff.mpr h.2.1.nonempty
  exact (fits_iff _ _ _ positive).mp
    (Nat.le_trans (pq_size_lower (admit_pq hp ha) width lo) h.1)

theorem limit_le (extended : Bool) : limit extended ≤ 65535 := by
  cases extended <;> decide

theorem segment_fits {size : S → Nat} {s : Segment S} {ss : List (Segment S)}
    (hm : s ∈ ss) : size s.sig ≤ blockBytes size (some ss) := by
  rw [blockBytes]
  suffices segmentBytes size s ≤ (ss.map (segmentBytes size)).sum by
    change 22 + size s.sig ≤ _ at this
    omega
  induction ss with
  | nil => simp at hm
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hm with he | he
    · subst x
      omega
    · have := ih he
      omega

/-- All internal two-octet lengths in the model fit before narrowing. -/
theorem fields_fit {c : Crypto PK S} {p : Phase} {db : Snapshot PK}
    {s : Session} {u : Update S} (ha : admit c p db s u = true) :
    u.bytes c ≤ 65535 ∧ pathBytes u.path ≤ 65535 ∧
    ∀ l, blockBytes (c.size l) (u.block l) ≤ 65535 ∧
      ∀ ss, u.block l = some ss → ∀ seg ∈ ss, c.size l seg.sig ≤ 65535 := by
  have ht := Nat.le_trans (admit_iff.mp ha).1 (limit_le _)
  refine ⟨ht, ?_, ?_⟩
  · unfold Update.bytes at ht
    omega
  · intro l
    have hb : blockBytes (c.size l) (u.block l) ≤ 65535 := by
      unfold Update.bytes at ht
      cases l <;> simp only [Update.block] <;> omega
    refine ⟨hb, ?_⟩
    intro ss he seg hm
    rw [he] at hb
    exact Nat.le_trans (segment_fits hm) hb

/-- A positive decision is never produced by lowering the required set
when a length check fails. -/
theorem oversize_rejected {c : Crypto PK S} {s : Session} {u : Update S}
    (h : limit s.extended < u.bytes c) (p : Phase) (db : Snapshot PK) :
    admit c p db s u = false := by
  simp [admit, Nat.not_le.mpr h]

end NetworkPQC.BGP
