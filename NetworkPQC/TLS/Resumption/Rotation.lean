module

public import NetworkPQC.TLS.Resumption.Tickets

@[expose] public section

/-!
# The lifetime of a ticket and the age of the underlying authentication

One event can issue a new ticket for a later event. With integer clocks
and a strict upper endpoint, a ticket lasting l seconds can be used at
most l-1 seconds after issuance. A separate bound on issuance delay is
needed to infer a bound from the preceding handshake.
-/

namespace NetworkPQC.TLS.Resumption

theorem within_cap {p : Rules} {s t : State} {xs : List Attempt}
    (used : xs ≠ []) (ok : run p s xs = some t) :
    p.timely s.origin t.previous = true := by
  cases xs using List.reverseRecOn with
  | nil => contradiction
  | append_singleton ys a =>
    obtain ⟨_,⟨_,every⟩,rfl⟩ := (run_iff ..).mp ok
    have allowed := every a (by simp)
    rw [List.foldl_append]
    exact (Bool.and_eq_true_iff.mp allowed).2

private theorem times {s : State} {xs : List Attempt} (ok : ValidFrom s.previous xs) :
    s.previous ≤ (xs.foldl State.advance s).previous ∧
    ∀ a ∈ xs, a.now ≤ (xs.foldl State.advance s).previous := by
  induction xs generalizing s with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨valid,rest⟩ := ok
    obtain ⟨_,_,issue,now,_⟩ := (a.valid_iff _).mp valid
    obtain ⟨after,each⟩ := ih (s := s.advance a) rest
    rw [List.foldl_cons,List.forall_mem_cons]
    exact ⟨Nat.le_trans (Nat.le_trans issue now) after,after,each⟩

/-- For a complete nonempty baseline trace the age check reduces to
one comparison against the original clock, even after many renewals. -/
theorem add_limit_iff {s u : State} {xs : List Attempt} {origin fresh : Bool}
    (used : xs ≠ []) (ok : run ⟨origin,fresh,none⟩ s xs = some u) (cap : Nat) :
    run ⟨origin,fresh,some cap⟩ s xs = some u ↔ u.previous < s.origin + cap := by
  constructor
  · intro admitted
    exact of_decide_eq_true (within_cap used admitted)
  · intro timely
    obtain ⟨valid,⟨backed,every⟩,rfl⟩ := (run_iff ..).mp ok
    refine (run_iff ..).mpr ⟨valid,⟨backed,?_⟩,rfl⟩
    intro a ha
    have h := (Bool.and_eq_true_iff.mp (every a ha)).1
    exact Bool.and_eq_true_iff.mpr ⟨h,decide_eq_true
      (Nat.lt_of_le_of_lt ((times (s := s) valid).2 a ha) timely)⟩

def Bounded (lag life previous : Nat) : List Attempt → Prop
  | [] => True
  | a :: xs => a.issued ≤ previous + lag ∧ a.lifetime ≤ life ∧ Bounded lag life a.now xs

theorem elapsed_le {p : Rules} {s t : State} {xs : List Attempt} {lag life : Nat}
    (bound : Bounded lag life s.previous xs) (ok : run p s xs = some t) :
    t.previous ≤ s.previous + xs.length * (lag + life - 1) := by
  induction xs generalizing s with
  | nil =>
    simp only [run, Option.some.injEq] at ok
    simp [ok]
  | cons a xs ih =>
    rw [run] at ok
    split at ok
    · rename_i checked
      have valid := ((Bool.and_eq_true_iff.mp checked).1 |> Bool.and_eq_true_iff.mp).1
      have expires := ((a.valid_iff _).mp valid).2.2.2.2.2
      obtain ⟨issue,lifetime,rest⟩ := bound
      have tail : t.previous ≤ a.now + xs.length * (lag + life - 1) := ih rest ok
      rw [List.length_cons, Nat.succ_mul]
      omega
    · contradiction

private theorem timely_before {p : Rules} {origin u v : Nat}
    (limit : p.timely origin v = true) (before : u ≤ v) : p.timely origin u = true := by
  cases cap : p.cap <;> simp [Rules.timely,cap] at limit ⊢
  omega

/-- A synthetic compatible, bound resumption. The issuer delays at most
lag seconds, and the remainder of the elapsed time is ticket age. -/
private def witness (previous lag life elapsed : Nat) : Attempt :=
  ⟨previous + min lag elapsed,life,previous + elapsed,⟨false,true,[.hybrid]⟩,
    .share .hybrid,true⟩

private theorem realize {p : Rules} {s : State} {lag life k n : Nat}
    (pos : 0 < life) (legal : life ≤ maxLifetime)
    (elapsed : n ≤ k * (lag + life - 1))
    (enough : k ≠ 0 → (p.requireOrigin = true → s.evidence.backed = true) ∧
      p.timely s.origin (s.previous + n) = true) :
    ∃ (xs : List Attempt) (t : State), xs.length = k ∧ Bounded lag life s.previous xs ∧
      run p s xs = some t ∧ t.previous = s.previous + n := by
  induction k generalizing n s with
  | zero =>
    simp only [Nat.zero_mul] at elapsed
    exact ⟨[],s,rfl,trivial,rfl,by omega⟩
  | succ k ih =>
    let d := min n (lag + life - 1)
    let a := witness s.previous lag life d
    have le : d ≤ n := Nat.min_le_left _ _
    have short : d < lag + life := by unfold d; omega
    have time : a.now = s.previous + d := rfl
    have left : n - d ≤ k * (lag + life - 1) := by
      rw [Nat.succ_mul] at elapsed
      unfold d
      omega
    have eq : (s.advance a).previous + (n-d) = s.previous + n := by
      change a.now + (n-d) = s.previous + n
      omega
    obtain ⟨origin,limit⟩ := enough (Nat.succ_ne_zero _)
    have accepted : approved p s a = true := by
      have valid : a.valid s.previous = true := by
        rw [Attempt.valid_iff]
        exact ⟨rfl,rfl,by simp [a,witness],
          Nat.add_le_add_left (Nat.min_le_right _ _) _,legal,by unfold a witness; simp; omega⟩
      have fresh : a.selected.fresh = true := rfl
      have timely : p.timely s.origin a.now = true := timely_before limit (by omega)
      cases h : p.requireOrigin <;> simp [approved,valid,Rules.allows,timely,fresh,h] at origin ⊢
      exact origin
    obtain ⟨xs,t,len,rest,ok,final⟩ := ih (s := s.advance a) left (fun _ => by
      rw [eq]
      simp only [State.advance,Evidence.next_backed]
      exact ⟨origin,limit⟩)
    refine ⟨a :: xs,t,by simp [len],⟨?_,Nat.le_refl _,rest⟩,?_,final.trans eq⟩
    · exact Nat.add_le_add_left (Nat.min_le_left _ _) _
    · simpa only [run, accepted, ite_true] using ok

/-- Every integer in the allowed time range is realizable in this
abstract model, including when a fresh hybrid share is required. -/
theorem horizon_iff (p : Rules) (s : State) (lag life k n : Nat)
    (pos : 0 < life) (legal : life ≤ maxLifetime) :
    (∃ (xs : List Attempt) (t : State), xs.length = k ∧ Bounded lag life s.previous xs ∧
      run p s xs = some t ∧ t.previous = s.previous + n) ↔
    n ≤ k * (lag + life - 1) ∧
      (k ≠ 0 → (p.requireOrigin = true → s.evidence.backed = true) ∧
        p.timely s.origin (s.previous + n) = true) := by
  constructor
  · rintro ⟨xs,t,rfl,bound,ok,time⟩
    constructor
    · have h := elapsed_le bound ok
      omega
    · intro used
      have nonempty : xs ≠ [] := fun h => used (by rw [h]; rfl)
      rw [← time]
      exact ⟨((run_iff ..).mp ok).2.1.1 nonempty,within_cap nonempty ok⟩
  · exact fun ⟨budget,possible⟩ => realize pos legal budget possible

/-- Exact reachability when the original full handshake lacks a
guarantee. The witnesses renew immediately with two-second lifetimes.
All select a hybrid share. -/
theorem old_root_iff {x : Profile} (old : ¬ x.Protected) (p : Rules) (τ elapsed : Nat) :
    (∃ (xs : List Attempt) (t : State), xs ≠ [] ∧
      run p (start x τ) xs = some t ∧ t.previous = τ + elapsed) ↔
      p.requireOrigin = false ∧ p.timely τ (τ + elapsed) = true := by
  constructor
  · rintro ⟨xs,t,used,ok,time⟩
    have original := ((run_iff ..).mp ok).2.1.1 used
    rw [← time]
    exact ⟨Bool.eq_false_iff.mpr (fun h => old ((backed_iff x []).mp (original h))),
      within_cap used ok⟩
  · rintro ⟨off,within⟩
    have condition : p.requireOrigin = true → (start x τ).evidence.backed = true := by
      simp [off]
    obtain ⟨xs,t,len,_,ok,time⟩ := (horizon_iff p (start x τ) 0 2 (elapsed+1) elapsed
      (by decide) (by decide)).mpr ⟨by simp, fun _ => ⟨condition,within⟩⟩
    exact ⟨xs,t,fun h => by simp [h] at len,ok,time⟩

/-- No accepted resumption from any unprotected root at or before the
last such full handshake may reach the specified cutover time. -/
def Cleared (p : Rules) (last cutover : Nat) : Prop :=
  ∀ x τ xs t, ¬ Profile.Protected x → τ ≤ last → xs ≠ [] →
    run p (start x τ) xs = some t → t.previous < cutover

/-- A per-ticket lifetime alone cannot drain a lineage. Origin
enforcement or an absolute age limit is sufficient and necessary when
the number of renewals is unrestricted. -/
theorem cleared_iff (p : Rules) {last cutover : Nat} (order : last ≤ cutover) :
    Cleared p last cutover ↔ p.requireOrigin = true ∨
      ∃ limit, p.cap = some limit ∧ last + limit ≤ cutover := by
  constructor
  · intro all
    by_cases required : p.requireOrigin = true
    · exact Or.inl required
    right
    have stopped : p.timely last cutover ≠ true := by
      intro live
      let classic : Profile := ⟨.classical,[],.classical⟩
      have old : ¬ classic.Protected := by rw [Profile.protected_iff]; decide
      have eq : last + (cutover - last) = cutover := by omega
      obtain ⟨xs,t,used,ok,time⟩ := (old_root_iff old p last (cutover - last)).mpr
        ⟨Bool.eq_false_iff.mpr required,by rw [eq]; exact live⟩
      exact (Nat.lt_irrefl cutover) ((time.trans eq) ▸ all classic last xs t old
        (Nat.le_refl _) used ok)
    cases cap : p.cap with
    | none => simp [Rules.timely,cap] at stopped
    | some n =>
      simp [Rules.timely,cap] at stopped
      exact ⟨n,rfl,stopped⟩
  · rintro (required | ⟨limit,cap,byTime⟩) x τ xs t old before used ok
    · exact (old ((backed_iff x []).mp (((run_iff ..).mp ok).2.1.1 used required))).elim
    · have latest := within_cap used ok
      simp only [Rules.timely,cap,start] at latest
      have window : t.previous < τ + limit := of_decide_eq_true latest
      omega

end NetworkPQC.TLS.Resumption
