module

public import Mathlib.Data.Finset.Card

@[expose] public section

/-!
# Partial deployment in a system of quorum certificates

Distinct identities, a fixed electorate and a single decision instance.
A counted vote from a member of G needs an authentic endorsement. No
endorsement premise is made for the remaining identities. An honest voter
may withhold a vote, but never endorses two conflicting values.

The equivalences below quantify over *all* vote relations compatible with
these restrictions. They concern certificate safety and sufficient voters
for availability. No consensus protocol or termination assumption is used.
-/

namespace NetworkPQC.Threshold

open Finset

variable {V : Type*} [DecidableEq V] {U D G : Finset V} {q r f : ℕ}

def Meets (U G : Finset V) (q : ℕ) : Prop :=
  ∀ A ⊆ U, q ≤ A.card → ∃ v ∈ A, v ∈ G

def Intersects (U G : Finset V) (q r : ℕ) : Prop :=
  ∀ A ⊆ U, q ≤ A.card → ∀ B ⊆ U, r ≤ B.card → ∃ v ∈ A, v ∈ B ∧ v ∈ G

/-- Both bounds are sharp, including when the number of trusted voters is zero. -/
theorem meets_iff (hg : G ⊆ U) :
    Meets U G q ↔ U.card < q + G.card := by
  have hsize := card_sdiff_of_subset hg
  have hle := card_le_card hg
  constructor
  · intro h
    by_contra! bad
    obtain ⟨v, hv, hv'⟩ := h (U \ G) sdiff_subset (by omega)
    exact (mem_sdiff.mp hv).2 hv'
  · intro h A sub size
    by_contra! bad
    have : A ⊆ U \ G := fun v hv => mem_sdiff.mpr ⟨sub hv, bad v hv⟩
    have := card_le_card this
    omega

/-- The reverse construction uses all untrusted identities and just
enough good voters T in the first certificate. The second can use U ∖ T. -/
theorem intersects_iff (hg : G ⊆ U) (hq : q ≤ U.card) (hr : r ≤ U.card) :
    Intersects U G q r ↔ 2 * U.card < q + r + G.card := by
  have hsize := card_sdiff_of_subset hg
  have hle := card_le_card hg
  constructor
  · intro h
    by_contra! bad
    obtain ⟨T, ht, hcnt⟩ := exists_subset_card_eq
      (show q - (U \ G).card ≤ G.card by omega)
    have hu : T ⊆ U := Subset.trans ht hg
    have disj : Disjoint (U \ G) T :=
      disjoint_left.mpr fun _ hv hv' => (mem_sdiff.mp hv).2 (ht hv')
    have hfirst := card_union_of_disjoint disj
    have hsecond := card_sdiff_of_subset hu
    obtain ⟨v, hv, hv', good⟩ := h ((U \ G) ∪ T) (union_subset sdiff_subset hu)
      (by omega) (U \ T) sdiff_subset (by omega)
    rcases mem_union.mp hv with old | upgraded
    · exact (mem_sdiff.mp old).2 good
    · exact (mem_sdiff.mp hv').2 upgraded
  · intro bound A ha hqa B hb hrb
    by_contra! bad
    have sub : A ∩ B ⊆ U \ G := by
      intro v hv
      obtain ⟨a, b⟩ := mem_inter.mp hv
      exact mem_sdiff.mpr ⟨ha a, bad v a b⟩
    have := card_le_card sub
    have := card_le_card (union_subset ha hb)
    have := card_union_add_card_inter A B
    omega

/-- 'votes' records honest endorsements in the same instance. Signer sets
cannot repeat identities. Two Boolean alternatives suffice for a conflict. -/
def Certificate (U G : Finset V) (q : ℕ) (votes : V → Bool → Prop) (value : Bool) : Prop :=
  ∃ A ⊆ U, q ≤ A.card ∧ ∀ v ∈ A, v ∈ G → votes v value

def Exclusive (U G : Finset V) (q r : ℕ) : Prop :=
  ∀ votes : V → Bool → Prop, (∀ v ∈ G, votes v true → ¬ votes v false) →
    Certificate U G q votes true → ¬ Certificate U G r votes false

theorem exclusive_iff : Exclusive U G q r ↔ Intersects U G q r := by
  constructor
  · intro excl A ha a B hb b
    by_contra! bad
    let votes (v : V) (choice : Bool) : Prop := if choice then v ∈ A else v ∈ B
    exact excl votes (fun v good x y => bad v x y good)
      ⟨A, ha, a, fun _ h _ => h⟩ ⟨B, hb, b, fun _ h _ => h⟩
  · rintro overlap votes honest ⟨A, ha, a, first⟩ ⟨B, hb, b, second⟩
    obtain ⟨v, va, vb, good⟩ := overlap A ha a B hb b
    exact honest v good (first v va good) (second v vb good)

/-- A false statement cannot be certified if no good voter endorses it. -/
theorem validity_iff :
    (∀ votes : V → Bool → Prop, (∀ v ∈ G, ¬ votes v false) →
       ¬ Certificate U G q votes false) ↔ Meets U G q := by
  constructor
  · intro valid A ha size
    by_contra! bad
    exact valid (fun _ _ => False) (fun _ _ h => h)
      ⟨A, ha, size, fun v hv good => bad v hv good⟩
  · rintro meet votes honest ⟨A, ha, size, endorsed⟩
    obtain ⟨v, h, g⟩ := meet A ha size
    exact honest v g (endorsed v h g)

/-- f applies to the PQ-enforcing population D, in addition to the
arbitrary behaviour permitted for all classical-only identities. -/
def Robust (D : Finset V) (f : ℕ) (P : Finset V → Prop) : Prop :=
  ∀ B ⊆ D, B.card ≤ f → P (D \ B)

/-- Sharp reduction for any monotone cardinality predicate. It is possible
to lose min(f, |D|) good voters simultaneously. -/
theorem robust_iff {P : Finset V → Prop} {p : ℕ → Prop}
    (test : ∀ G ⊆ D, P G ↔ p G.card) (mono : ∀ a b, a ≤ b → p a → p b) :
    Robust D f P ↔ p (D.card - f) := by
  constructor
  · intro h
    obtain ⟨B, hb, size⟩ := exists_subset_card_eq (min_le_left D.card f)
    have hp := (test (D \ B) sdiff_subset).mp (h B hb (by omega))
    rwa [card_sdiff_of_subset hb, size, show D.card - min D.card f = D.card - f by omega] at hp
  · intro h B hb size
    apply (test (D \ B) sdiff_subset).mpr
    exact mono _ _ (by rw [card_sdiff_of_subset hb]; omega) h

def Enough (G : Finset V) (q : ℕ) : Prop := ∃ A ⊆ G, q ≤ A.card

omit [DecidableEq V] in
theorem enough_iff : Enough G q ↔ q ≤ G.card :=
  ⟨fun ⟨_, sub, size⟩ => size.trans (card_le_card sub), fun h => ⟨G, Subset.rfl, h⟩⟩

theorem robust_meets_iff (hd : D ⊆ U) (hq : q ≤ U.card) :
    Robust D f (fun G => Meets U G q) ↔ U.card - q + f + 1 ≤ D.card := by
  rw [robust_iff (p := fun m => U.card < q + m)
    (fun _ h => meets_iff (Subset.trans h hd)) (by intros; omega)]
  omega

theorem robust_exclusive_iff (hd : D ⊆ U) (hq : q ≤ U.card) (hr : r ≤ U.card) :
    Robust D f (fun G => Exclusive U G q r) ↔
      2 * U.card - (q + r) + f + 1 ≤ D.card := by
  rw [robust_iff (p := fun m => 2 * U.card < q + r + m)
    (fun _ h => exclusive_iff.trans (intersects_iff (Subset.trans h hd) hq hr))
    (by intros; omega)]
  omega

theorem robust_enough_iff (hq : 0 < q) :
    Robust D f (fun G => Enough G q) ↔ q + f ≤ D.card := by
  rw [robust_iff (p := fun m => q ≤ m) (fun _ _ => enough_iff) (by intros; omega)]
  omega

/-- A fixed q among all n voters, no threshold on the PQ subset itself. -/
def minPQ (n q f : ℕ) : ℕ := f + max (2 * (n - q) + 1) q

def Protected (U D : Finset V) (q f : ℕ) : Prop :=
  Robust D f (fun G => Exclusive U G q q ∧ Enough G q)

theorem protected_iff (hd : D ⊆ U) (pos : 0 < q) (hq : q ≤ U.card) :
    Protected U D q f ↔ minPQ U.card q f ≤ D.card := by
  have both : Protected U D q f ↔ Robust D f (fun G => Exclusive U G q q) ∧
      Robust D f (fun G => Enough G q) :=
    ⟨fun h => ⟨fun b hb le => (h b hb le).1, fun b hb le => (h b hb le).2⟩,
     fun ⟨h, h'⟩ b hb le => ⟨h b hb le, h' b hb le⟩⟩
  rw [both, robust_exclusive_iff hd hq hq, robust_enough_iff pos]
  unfold minPQ
  omega

/-- Optimising q over a fixed electorate. This also detects impossible
rollouts, where the lower bound exceeds even |U|. -/
theorem some_quorum_iff (hd : D ⊆ U) :
    (∃ q, 0 < q ∧ q ≤ U.card ∧ Protected U D q f) ↔
      2 * U.card / 3 + 1 + f ≤ D.card := by
  have := card_le_card hd
  constructor
  · rintro ⟨q, pos, hq, h⟩
    rw [protected_iff hd pos hq] at h
    unfold minPQ at h
    omega
  · intro size
    let q := 2 * U.card / 3 + 1
    have pos : 0 < q := by unfold q; omega
    have hq : q ≤ U.card := by unfold q; omega
    refine ⟨q, pos, hq, (protected_iff hd pos hq).mpr ?_⟩
    unfold minPQ q
    omega

/-- If *only* PQ identities are eligible, both the electorate and the
deployed set are D. This changes the denominator and requires agreement on D. -/
theorem restricted_iff :
    (∃ q, 0 < q ∧ q ≤ D.card ∧ Protected D D q f) ↔ 3 * f + 1 ≤ D.card := by
  rw [some_quorum_iff Subset.rfl]
  omega

/-- Up to t deployed voters may separately lose PQ enforcement, while
the electorate and threshold stay fixed. A failed node still counts in U. -/
theorem maintenance_iff {t : ℕ} (hd : D ⊆ U) (pos : 0 < q) (hq : q ≤ U.card) :
    Robust D t (fun active => Protected U active q f) ↔
      minPQ U.card q f + t ≤ D.card := by
  rw [robust_iff (p := fun m => minPQ U.card q f ≤ m)
    (fun _ h => protected_iff (Subset.trans h hd) pos hq) (by intros; omega)]
  unfold minPQ
  omega

end NetworkPQC.Threshold
