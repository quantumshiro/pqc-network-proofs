import NetworkPQC.BGP.Binding
import NetworkPQC.BGP.Profiles
import NetworkPQC.Core.Queue

/-!
# Logical verification work

Count the lengths of all Fig. 9 signing inputs in one complete pass, once
per segment. This excludes context framing and hash padding. It is neither
CPU time nor packet size. Cached or incremental verification can differ.
-/

namespace NetworkPQC.BGP.Work

open Octets Wire

def total (js : List (Job Bytes)) : Nat :=
  (js.map fun j => (encode j.msg).length).sum

def triangle : Nat → Nat
  | 0 => 0
  | n + 1 => n + triangle n

theorem triangle_twice (n : Nat) : 2 * triangle n = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [triangle, Nat.mul_add, ih]
    cases n with
    | zero => rfl
    | succ k =>
      simp only [Nat.add_sub_cancel, Nat.succ_mul, Nat.mul_succ]
      omega

def volume (n : Prefix) (width hops : Nat) : Nat :=
  hops * (15 + (n.bits.length + 7) / 8) + triangle hops * (28 + width)

theorem quadratic (n : Prefix) (width hops : Nat) :
    2 * volume n width hops =
      2 * hops * (15 + (n.bits.length + 7) / 8) + hops * (hops - 1) * (28 + width) := by
  unfold volume
  rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc, triangle_twice]

theorem volume_jobs {w : Nat} (l : Lane) {n : Prefix} {dst : ASN} {path : Path}
    {ss : List (Segment Bytes)} (hn : n.wellFormed = true) (hd : dst < 2 ^ 32)
    (hp : path.all Hop.ok = true) (hc : ss.length = path.length)
    (hs : ∀ s ∈ ss, s.sig.length = w) :
    total (jobs l n dst path ss) = volume n w path.length := by
  induction path generalizing ss dst with
  | nil => simp [jobs, total, volume, triangle]
  | cons h path ih =>
    cases ss with
    | nil => simp at hc
    | cons s ss =>
      simp only [List.length_cons, Nat.succ.injEq] at hc
      simp only [List.forall_mem_cons] at hs
      have here : Canonical w (⟨dst, h :: path, ss, l, n⟩ : Message Bytes) :=
        ⟨hd, List.all_eq_true.mp hp, by simp [hc], hs.2, hn⟩
      simp only [List.all_cons, Bool.and_eq_true] at hp
      have hh := hp.1
      simp only [Hop.ok, validAS, Bool.and_eq_true, decide_eq_true_eq] at hh
      rw [jobs]
      change (encode ⟨dst, h :: path, ss, l, n⟩).length + total (jobs l n h.asn path ss) = _
      rw [encoded_length here, ih hh.1.1.2 hp.2 hc hs.2]
      simp only [volume, hc, List.length_cons, triangle, Nat.add_mul, Nat.one_mul]
      omega

theorem accepted_work {PK : Type} {c : Crypto PK Bytes} {db : Snapshot PK}
    {s : Session} {u : Update Bytes} {p : Phase} {l : Lane} {w : Nat}
    (ha : admit c p db s u = true) (hl : p.requires l = true) (fixed : Fixed c l w) :
    total (u.work s.receiver l) = volume u.nlri w u.path.length := by
  obtain ⟨-, wf, h⟩ := admit_iff.mp ha
  have ok := h l hl
  obtain ⟨ss, hb, hlen⟩ := ok.block
  rw [Update.work, hb, Option.getD_some]
  exact volume_jobs l wf.net (of_decide_eq_true wf.receiver).2 wf.hops hlen
    (ok.segments hb _ fixed)

/-- A 26-segment ML-DSA-44 case fits the extended message limit yet the
logical signing inputs exceed the sum of twelve such packet lengths. -/
theorem long_path :
    let n : Prefix := ⟨.ipv4, List.replicate 24 false⟩
    let wire := forecast (overhead n 0) [Profiles.ml44] 26
    wire = 63700 ∧ wire ≤ limit true ∧
      volume n Profiles.ml44 26 = 796068 ∧ 12 * wire < volume n Profiles.ml44 26 := by decide

/-- In a byte-metered verification queue, a repeated load above service
grows without bound. There is no numerical claim about router throughput. -/
theorem exceeds_every_cap (n : Prefix) (w hops budget : Nat)
    (over : budget < volume n w hops) (cap : Nat) :
    ∃ k, cap < Queue.debt budget (List.replicate k (volume n w hops)) := by
  refine ⟨cap + 1, ?_⟩
  rw [Queue.constant_overload (Nat.le_of_lt over)]
  have h := Nat.mul_le_mul_left (cap + 1) (show 1 ≤ volume n w hops - budget by omega)
  omega

end NetworkPQC.BGP.Work
