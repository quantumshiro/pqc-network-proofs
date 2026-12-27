import NetworkPQC.PQC.SLH
import NetworkPQC.BGP.Binding
import NetworkPQC.BGP.Capacity

/-!
# SLH-DSA at the experimental BGPsec signature boundary

Each run fixes exactly one PQ suite. The local trust snapshot must use
that suite. The documentation code point used in Wire.encode never
negotiates a suite. Pure-mode FIPS 205 framing includes the exact name.
-/

namespace NetworkPQC.BGP.SLH

open Octets PQC

def context (h : SLHHash) (p : SLHSet) :=
  "networkPQC/BGPsec/" ++ (Sig.slh h p).name ++ "/v1"

def domain (h : SLHHash) (p : SLHSet) := (context h p).toUTF8.toList

theorem context_fits (h : SLHHash) (p : SLHSet) : (domain h p).length ≤ 255 := by
  cases h <;> cases p <;> decide +kernel

theorem distinct_domains (p : SLHSet) : domain .sha2 p ≠ domain .shake p := by
  cases p <;> decide +kernel

variable (h : SLHHash) (p : SLHSet)

def crypto (classical : Bytes → Bytes → Bytes → Bool := fun _ _ _ => false) :
    Crypto Bytes Bytes where
  size _ bs := bs.length
  verify pk msg bs :=
    match msg.lane with
    | .classical => classical pk (Wire.encode msg) bs
    | .pq => PQC.SLH.verify h p pk (Wire.encode msg) (domain h p) bs

variable (old : Bytes → Bytes → Bytes → Bool)

theorem layout {pk raw : Bytes} {m : Message Bytes} (lane : m.lane = .pq)
    (ok : (crypto h p old).verify pk m raw = true) :
    pk.length = (Sig.slh h p).pkBytes ∧ raw.length = (Sig.slh h p).bytes := by
  simp only [crypto,lane] at ok
  obtain ⟨key,sig,_⟩ := PQC.SLH.accepted_layout ok
  exact ⟨key,sig⟩

theorem fixed : Wire.Fixed (crypto h p old) .pq (Sig.slh h p).bytes :=
  fun _ _ _ lane ok => (layout h p old lane ok).2

theorem width_floor : WidthFloor (crypto h p old) .pq (Sig.slh h p).bytes :=
  fun _ _ _ lane ok => (fixed h p old _ _ _ lane ok).symm.le

variable {db : Snapshot Bytes} {s : Session} {u : Update Bytes} {phase : Phase}

theorem needs_extended (ok : admit (crypto h p old) phase db s u = true)
    (strict : phase ≠ .legacy) : s.extended = true := by
  have bound := pq_length_bound ok strict _ (width_floor h p old)
  have positive := List.length_pos_iff.mpr (admit_iff.mp ok).2.1.nonempty
  by_contra off
  have none : capacity false 44 [(Sig.slh h p).bytes] = 0 := by
    cases h <;> cases p <;> decide
  rw [Bool.eq_false_iff.mpr off,none] at bound
  omega

/-- Arbitrary UPDATEs, including ones outside the reference workloads.
The signature log is a separate authenticity premise. -/
theorem safe_import {world : World Bytes Bytes}
    (ok : admit (crypto h p old) phase db s u = true) (strict : phase ≠ .legacy)
    (trust : Faithful world .pq (db .pq)) (disc : Disciplined world .pq)
    (log : Wire.LoggedBytes (Sig.slh h p).bytes world (crypto h p old) db s u .pq) :
    Safe world s u ∧ s.extended = true ∧
      u.path.length ≤ capacity true 44 [(Sig.slh h p).bytes] := by
  have ext := needs_extended h p old ok strict
  have bound := pq_length_bound ok strict _ (width_floor h p old)
  rw [ext] at bound
  exact ⟨Wire.safe_from_octets ok strict (fixed h p old) trust disc log,ext,bound⟩

end NetworkPQC.BGP.SLH
