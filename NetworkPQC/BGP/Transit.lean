import NetworkPQC.BGP.Waves
import NetworkPQC.Migration.Transit

/-!
# Continuous advertisements with nonzero transit times

Evaluate the actual generated message under the policy in force when
it arrives. A pre-enabled dual-block bridge is active for the entire
observation window. Identical contracts use a common delay bound.
-/

namespace NetworkPQC.BGP.Waves

open Migration

variable {PK S : Type} {fs : List (Feed PK S)} {time : ASN → ℕ} {U : Finset ASN}
  {D : Test ASN → ℕ} {k : ℕ}

def Continuous (fs : List (Feed PK S)) (time : ASN → ℕ) (D : Test ASN → ℕ) : Prop :=
  (∀ f ∈ fs, f.passes .legacy = true ∧ f.passes .pqOnly = true) ∧
  ∀ f ∈ fs, ∀ n d : ℕ, d ≤ D f.contract →
    f.reaches (decide (time f.session.peer < n))
      (decide (time f.session.receiver < n + d)) = true

theorem continuous_iff : Continuous fs time D ↔ InFlight (fs.map Feed.contract) time D := by
  constructor
  · rintro ⟨ready,ok⟩ e he n d hd
    obtain ⟨f,mem,rfl⟩ := List.mem_map.mp he
    exact (Feed.reaches_iff (ready f mem).1 (ready f mem).2 _ _).mp (ok f mem n d hd)
  · intro all
    have ready := endpoints_feeds.mp (inFlight_iff.mp all).1
    refine ⟨ready,?_⟩
    intro f mem n d hd
    exact (Feed.reaches_iff (ready f mem).1 (ready f mem).2 _ _).mpr
      (all _ (List.mem_map_of_mem mem) n d hd)

theorem noDelayCycle_iff : NoDelayCycle (fs.map Feed.contract) D ↔
    ∀ f ∈ fs, f.bridge = false → D f.contract = 0 := by
  constructor
  · intro allowed f mem off
    have test := List.mem_map_of_mem (f := Feed.contract) mem
    have direct : Depends (needs (fs.map Feed.contract)) f.contract.left f.contract.right :=
      List.mem_flatMap.mpr ⟨f.contract,test,mem_needs.mpr (.inl ⟨off,rfl,rfl⟩)⟩
    exact Nat.eq_zero_of_not_pos fun pos =>
      allowed ⟨f.contract,test,off,pos,Relation.ReflTransGen.single direct⟩
  · rintro ok ⟨e,he,off,pos,_⟩
    obtain ⟨f,mem,rfl⟩ := List.mem_map.mp he
    exact (Nat.ne_of_gt pos) (ok f mem off)

theorem continuous_minimum (scope : Scoped (fs.map Feed.contract) U) :
    (∃ time, Continuous fs time D ∧ AtMost U time k) ↔
      endpoints (fs.map Feed.contract) = true ∧ minimum U (needs (fs.map Feed.contract)) ≤ k ∧
      ∀ f ∈ fs, f.bridge = false → D f.contract = 0 := by
  simp only [continuous_iff,inFlight_minimum scope,noDelayCycle_iff]

end NetworkPQC.BGP.Waves
