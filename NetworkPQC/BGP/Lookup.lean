import NetworkPQC.BGP.RPKI
import NetworkPQC.BGP.Routing

/-!
# Longest-prefix lookup over the protected table

First choose by local preference *within each prefix*. Then choose the
longest matching prefix. This is a model of a local lookup, not a proof
that the forwarding plane follows the control plane.
-/

namespace NetworkPQC.BGP.Lookup

open NetworkPQC.Control Routing RPKI

variable {PK S : Type}

def entries (t : RIB PK S) (address : Prefix) (nets : List Prefix) (peers : List ASN)
    (score : Route S → Nat) : List (Route S) :=
  (nets.filter (encloses · address)).filterMap fun n => select t n peers score

def resolve (t : RIB PK S) (address : Prefix) (nets : List Prefix) (peers : List ASN)
    (score : Route S → Nat) : Option (Route S) :=
  best (fun r => r.update.nlri.bits.length) (entries t address nets peers score)

theorem entries_iff {t : RIB PK S} {address : Prefix} {nets : List Prefix} {peers : List ASN}
    {r : Route S} {score : Route S → Nat} :
    r ∈ entries t address nets peers score ↔
      ∃ n ∈ nets, encloses n address = true ∧ select t n peers score = some r := by
  simp only [entries, List.mem_filterMap, List.mem_filter, and_assoc]

theorem longest_match {t : RIB PK S} {address : Prefix} {nets : List Prefix}
    {peers : List ASN} {r : Route S} {score : Route S → Nat}
    (hr : resolve t address nets peers score = some r) :
    r ∈ entries t address nets peers score ∧
      ∀ n ∈ nets, encloses n address = true → ∀ x, select t n peers score = some x →
        x.update.nlri.bits.length ≤ r.update.nlri.bits.length := by
  obtain ⟨hm, hmax⟩ := best_spec hr
  exact ⟨hm, fun n hn he x hx => hmax x (entries_iff.mpr ⟨n, hn, he, hx⟩)⟩

/-- Even a higher-specificity entry is subject to the local PQ requirement.
No hypothesis is needed on preference values. The input set of prefixes
and peers is arbitrary; adding a second unfiltered table is out of scope. -/
theorem protected_lookup (w : World PK S) (c : Crypto PK S) (phases : ASN → Phase)
    (cfg : ASN → Config PK) (past future : Traffic PK S) (a : ASN) (address : Prefix)
    (nets : List Prefix) (peers : List ASN) (score : Route S → Nat) (r : Route S)
    (cut : (execute (gate c) (boot phases cfg) past a).phase.requires .pq = true) :
    let t := execute (gate c) (boot phases cfg) (past ++ future) a
    let s := session a t.data r
    resolve t address nets peers score = some r →
    Faithful w .pq (t.data.db .pq) → Disciplined w .pq →
    ¬FreshAt w c t.data.db s r.update .pq →
    encloses r.update.nlri address = true ∧
      r.peer ∈ peers ∧ Checked c t.data.db s r.update .pq ∧ Safe w s r.update := by
  intro t s resolved ht hd hf
  obtain ⟨n, _, hen, hsel⟩ := entries_iff.mp (longest_match resolved).1
  obtain ⟨hn, peer, _, checked, safe⟩ :=
    migration_safe w c phases cfg past future a cut hsel ht hd hf
  exact ⟨hn.symm ▸ hen, peer, checked, safe⟩

end NetworkPQC.BGP.Lookup
