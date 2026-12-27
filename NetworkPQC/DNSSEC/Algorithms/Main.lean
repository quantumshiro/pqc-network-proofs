module

public import NetworkPQC.DNSSEC.Algorithms.Scenario

@[expose] public section

/-!
# Exact comparison for the two-delegation example

Keep the validator, eligible sites and signed statements fixed. The
profile changes only the size of the key and signature fields. The
following statements are about modeled transport, not algorithm support
in deployed resolvers or security of any cryptographic implementation.
-/

namespace NetworkPQC.DNSSEC.Algorithms.Scenario

open PQC Deployment Examples

def retry (s : Sig) (t : Nat) :=
  layout.threshold s node (validator 10) .pqOnly (survey 1) [demand] t

def service (s : Sig) (tcp t : Nat) :=
  Service node (validator 10) (survey 1) {3}
    ([demand].map (usable (validator 10) .pqOnly (layout.traffic s tcp))) t

/-- A normal cold lookup is constrained by the DNSKEY response of
example.org., even when the answer and both DS replies fit UDP. -/
theorem bottleneck (s : Sig) :
    layout.requiredTCP s query (answer 42) = leafKeys.total s ∧
    retry s 0 = leafKeys.total s ∧ retry s 1 = impossible := by
  cases s with
  | slh h p => cases h <;> cases p <;> decide +kernel
  | _ => decide +kernel

theorem service_iff (s : Sig) (tcp t : Nat) :
    service s tcp t ↔ t = 0 ∧ leafKeys.total s ≤ tcp := by
  have ifZero : service s tcp 0 ↔ leafKeys.total s ≤ tcp := by
    rw [service,layout.service_iff,and_iff_right zero_loss_service.1]
    change retry s 0 ≤ min ceiling tcp ↔ _
    rw [(bottleneck s).2.1,le_min_iff,and_iff_right (key_needs_retry s).2.1]
  constructor
  · intro h
    obtain rfl | pos := Nat.eq_zero_or_pos t
    · exact ⟨rfl,ifZero.mp h⟩
    · have one : service s tcp 1 :=
        ⟨h.1,fun H sub size => h.2 H sub (size.trans pos)⟩
      rw [service,layout.service_iff] at one
      have bounded : retry s 1 ≤ min ceiling tcp := one.2
      rw [(bottleneck s).2.2,impossible] at bounded
      omega
  · rintro ⟨rfl,enough⟩
    exact ifZero.mpr enough

/-- The synthetic cache contains data 7, which cannot be used under the
PQ policy. A fresh resolution returns 42 exactly at the retry threshold. -/
theorem fresh_iff (s : Sig) (tcp data : Nat) :
    Resolves node (validator 10) .pqOnly (layout.traffic s tcp)
      (survey 1).signers (cached (answer 7)) demand data ↔
    leafKeys.total s ≤ tcp ∧ data = 42 := by
  have miss : (cached (answer 7)).recheck (validator 10) .pqOnly query = false := by decide
  have active : sites node (answer 42) ⊆ (survey 1).signers := by decide
  have ok : (validator 10).accepts .pqOnly query (answer 42) = true := by decide
  simp only [Resolves,demand,miss,Bool.false_eq_true,ite_false,List.mem_singleton,
    exists_eq_left,layout.complete_iff,(bottleneck s).1,le_min_iff,
    (key_needs_retry s).2.1,true_and,active,ok]
  rfl

/-- Exact one-octet cutoffs, including a change of feasible profile at
fixed retry capacity despite the same service and policy inputs. -/
theorem differences :
    service .fn512 4096 0 ∧ ¬service .fn1024 4096 0 ∧
    ¬service .ml44 5425 0 ∧ service .ml44 5426 0 ∧
    service .ml65 8192 0 ∧ ¬service (.slh .sha2 .s128) 8192 0 ∧
    ¬service .ml44 ceiling 1 := by
  simp only [service_iff]
  decide

/-- The model also accepts mixed profiles for an overlap byte budget.
Here both steady states fit 8192 but the overlap does not. -/
theorem mixed_overlap :
    (leafKeys.exchange .ml44 8192).arrives true = true ∧
    (leafKeys.exchange .ml65 8192).arrives true = true ∧
    (leafKeys.overlap .ml44).total .ml65 = 10746 ∧
    ((leafKeys.overlap .ml44).exchange .ml65 8192).arrives true = false := by decide

end NetworkPQC.DNSSEC.Algorithms.Scenario
