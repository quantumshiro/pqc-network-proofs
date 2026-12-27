module

public import NetworkPQC.TLS.Resumption.Tickets
public import NetworkPQC.TLS.Deployment

@[expose] public section

/-!
# Three adoption measurements for TLS resumption

One certificate handshake attempt and one associated resumption per ID,
including failures. Count the full handshake's hybrid exchange, its full
PQ authentication and the actual fresh hybrid resumption separately.
-/

namespace NetworkPQC.TLS.Resumption.Cohort

open Finset Deployment

structure Followup where
  rootTime : Nat
  attempt : Resumption.Attempt
  deriving DecidableEq, Repr

def accepted (a : TLS.Attempt) (b : Followup) (p : Rules) : Bool :=
  a.result.any fun x => (run p (start x b.rootTime) [b.attempt]).isSome

variable {V : Type} {U C : Finset V} {m n r k : Nat}

def fresh (U : Finset V) (w : V → TLS.Attempt) (f : V → Followup) : Finset V :=
  U.filter fun v => accepted (w v) (f v) ⟨false,true,none⟩ = true

def assured (U : Finset V) (w : V → TLS.Attempt) (f : V → Followup) : Finset V :=
  U.filter fun v => accepted (w v) (f v) ⟨true,true,none⟩ = true

/-- Counting successes of this gate is equivalent to counting actual
hybrid selections among the baseline-valid resumptions. -/
theorem accepted_fresh_iff (a : TLS.Attempt) (b : Followup) :
    accepted a b ⟨false,true,none⟩ = true ↔
      accepted a b ⟨false,false,none⟩ = true ∧ b.attempt.selected.fresh = true := by
  cases res : a.result <;>
    simp [accepted,res,run_some_iff,Matches,Rules.allows,Rules.timely]

theorem accepted_iff (a : TLS.Attempt) (b : Followup) :
    accepted a b ⟨true,true,none⟩ = true ↔
      (∃ x, a.result = some x ∧ x.Protected) ∧ accepted a b ⟨false,true,none⟩ = true := by
  cases res : a.result with
  | none => simp [accepted,res]
  | some x =>
    simp [accepted,res,run_some_iff,Matches,start,initial,Evidence.backed,
      Profile.protected_iff,Rules.allows,Rules.timely,and_assoc,and_left_comm]

theorem assured_eq [DecidableEq V] (U : Finset V) (w : V → TLS.Attempt) (f : V → Followup) :
    assured U w f = covered U w ∩ fresh U w f := by
  ext v
  rw [mem_inter, mem_covered]
  simp only [assured, fresh, mem_filter, accepted_iff]
  exact ⟨fun ⟨hv,base,new⟩ => ⟨⟨hv,base⟩,hv,new⟩,
    fun ⟨⟨hv,base⟩,_,new⟩ => ⟨hv,base,new⟩⟩

/-- With fixed negotiations the stronger policy loses exactly the
fresh resumptions without a protected certificate handshake. -/
theorem lost_eq [DecidableEq V] (U : Finset V) (w : V → TLS.Attempt) (f : V → Followup) :
    fresh U w f \ assured U w f = fresh U w f \ covered U w := by
  rw [assured_eq]
  ext
  simp only [mem_sdiff,mem_inter]
  grind

/-- All clients enable both PSK modes. The server chooses PSK-only
outside C. This witnesses realizability without any failed connection. -/
def followup [DecidableEq V] (C : Finset V) (v : V) : Followup :=
  ⟨0,⟨0,10,1,⟨true,true,[.hybrid]⟩,if v ∈ C then .share .hybrid else .psk,true⟩⟩

theorem fresh_witness [DecidableEq V] (A B : Finset V) (sub : C ⊆ U) :
    fresh U (Deployment.witness A B) (followup C) = C := by
  ext v
  by_cases new : v ∈ C <;>
    simp [fresh,accepted,Deployment.witness,followup,new,TLS.Attempt.result,
      Client.run,Client.compatible,Client.timely,Policy.accepts,optional,run,approved,
      Attempt.valid,Offer.permits,Rules.allows,Rules.timely,Mode.fresh,start,maxLifetime]
  exact sub new

def Measured (U : Finset V) (w : V → TLS.Attempt) (f : V → Followup)
    (m n r : Nat) : Prop :=
  (∀ v ∈ U, (w v).Valid) ∧ (users U w .key).card = m ∧
    (users U w .auth).card = n ∧ (fresh U w f).card = r

theorem bounds [DecidableEq V] {w : V → TLS.Attempt} {f : V → Followup}
    (obs : Measured U w f m n r) :
    m + n + r - 2 * U.card ≤ (assured U w f).card ∧
      (assured U w f).card ≤ min (min m n) r := by
  obtain ⟨_,rfl,rfl,rfl⟩ := obs
  rw [assured_eq, covered]
  let D := users U w .key
  let E := users U w .auth
  let F := fresh U w f
  have du : D ⊆ U := filter_subset _ _
  have eu : E ⊆ U := filter_subset _ _
  have fu : F ⊆ U := filter_subset _ _
  change D.card + E.card + F.card - 2 * U.card ≤ (D ∩ E ∩ F).card ∧
    (D ∩ E ∩ F).card ≤ min (min D.card E.card) F.card
  have h₁ := card_union_add_card_inter D E
  have h₂ := card_union_add_card_inter (D ∩ E) F
  have h₃ := card_le_card (union_subset du eu)
  have de : D ∩ E ⊆ U := Subset.trans inter_subset_left du
  have h₄ := card_le_card (union_subset de fu)
  exact ⟨by omega, le_min ((card_le_card inter_subset_left).trans
    (le_min (card_le_card inter_subset_left) (card_le_card inter_subset_right)))
    (card_le_card inter_subset_right)⟩

/-- Every integer in the interval is achieved by actual runs of the
model with a full-capability client and valid follow-up attempts. -/
theorem attainable_iff [LinearOrder V] (hm : m ≤ U.card) (hn : n ≤ U.card)
    (hr : r ≤ U.card) :
    (∃ w f, Measured U w f m n r ∧ (assured U w f).card = k) ↔
      m + n + r - 2 * U.card ≤ k ∧ k ≤ min (min m n) r := by
  constructor
  · rintro ⟨w,f,h,rfl⟩
    exact bounds h
  · rintro ⟨lower,upper⟩
    let b := max k (m+n-U.card)
    obtain ⟨D,du,size⟩ := exists_subset_card_eq hm
    obtain ⟨E,eu,ce,both⟩ := (Adoption.Coverage.attainable_iff (e := n) (k := b) du).mpr
      (by unfold b; omega)
    have sub : D ∩ E ⊆ U := Subset.trans inter_subset_left du
    obtain ⟨F,fu,cf,triple⟩ := (Adoption.Coverage.attainable_iff (e := r) (k := k) sub).mpr
      (by rw [both]; unfold b; omega)
    obtain ⟨d,e⟩ := witness_users du eu
    have f := fresh_witness D E fu
    refine ⟨Deployment.witness D E,followup F,⟨fun v _ => witness_valid D E v,
      by rw [d,size], by rw [e,ce], by rw [f,cf]⟩,?_⟩
    rwa [assured_eq, covered, d, e, f]

/-- Sharp lower-bound guarantee for positive target k. -/
theorem guaranteed_iff [LinearOrder V] (hm : m ≤ U.card) (hn : n ≤ U.card)
    (hr : r ≤ U.card) (pos : 0 < k) :
    (∀ (w : V → TLS.Attempt) (f : V → Followup), (∀ v ∈ U, (w v).Valid) →
      m ≤ (users U w .key).card → n ≤ (users U w .auth).card →
      r ≤ (fresh U w f).card → k ≤ (assured U w f).card) ↔
      2 * U.card + k ≤ m + n + r := by
  constructor
  · intro all
    obtain ⟨w,f,⟨valid,d,e,t⟩,eq⟩ :=
      (attainable_iff (k := m+n+r-2*U.card) hm hn hr).mpr (by omega)
    have := all w f valid d.ge e.ge t.ge
    omega
  · intro enough w f valid d e t
    have := (bounds (U := U) (w := w) (f := f) ⟨valid,rfl,rfl,rfl⟩).1
    omega

end NetworkPQC.TLS.Resumption.Cohort
