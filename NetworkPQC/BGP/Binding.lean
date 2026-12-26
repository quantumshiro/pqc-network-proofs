import NetworkPQC.BGP.Wire
import NetworkPQC.BGP.Provenance

/-!
# Connecting the byte-level statement to the acceptance theorem
-/

namespace NetworkPQC.BGP.Wire

open Octets

variable {PK : Type}

def Fixed (c : Crypto PK Bytes) (l : Lane) (width : Nat) : Prop :=
  ∀ pk m σ, m.lane = l → c.verify pk m σ = true → σ.length = width

theorem canonical_jobs {width : Nat} {l : Lane} {n : Prefix} {dst : ASN} {path : Path}
    {ss : List (Segment Bytes)} (hn : n.wellFormed = true) (hd : dst < 2 ^ 32)
    (hp : path.all Hop.ok = true) (hc : ss.length = path.length)
    (hs : ∀ s ∈ ss, s.sig.length = width) :
    ∀ j ∈ jobs l n dst path ss, Canonical width j.msg := by
  induction path generalizing ss dst with
  | nil => simp [jobs]
  | cons h path ih =>
    cases ss with
    | nil => simp at hc
    | cons z ss =>
      rw [jobs, List.forall_mem_cons]
      simp only [List.length_cons, Nat.succ.injEq] at hc
      rw [List.forall_mem_cons] at hs
      have hall := List.all_eq_true.mp hp
      have hh := hall h List.mem_cons_self
      simp only [Hop.ok, validAS, Bool.and_eq_true, decide_eq_true_eq] at hh
      exact ⟨⟨hd, hall, by simp [hc], hs.2, hn⟩,
        ih hh.1.1.2 (List.all_eq_true.mpr fun _ hm => hall _ (List.mem_cons_of_mem _ hm)) hc hs.2⟩

theorem accepted_canonical {c : Crypto PK Bytes} {db : Snapshot PK} {s : Session}
    {u : Update Bytes} {l : Lane} {w : Nat} (wf : WellFormed c s u)
    (ok : Checked c db s u l) (fixed : Fixed c l w) :
    ∀ j ∈ u.work s.receiver l, Canonical w j.msg := by
  obtain ⟨ss, hb, hlen⟩ := ok.block
  rw [Update.work, hb, Option.getD_some]
  exact canonical_jobs wf.net (of_decide_eq_true wf.receiver).2 wf.hops hlen
    (ok.segments hb _ fixed)

/-- If a signed byte string can be attributed to a canonical message, that
message was precisely the one reconstructed by the receiver. -/
theorem bound_to_export {c : Crypto PK Bytes} {db : Snapshot PK} {s : Session}
    {u : Update Bytes} {l : Lane} {w : Nat} (wf : WellFormed c s u)
    (ok : Checked c db s u l) (fixed : Fixed c l w) (j : Job Bytes)
    (hj : j ∈ u.work s.receiver l) {m : Message Bytes} (hm : Canonical w m)
    (eq : encode j.msg = encode m) : j.msg = m :=
  encode_inj (accepted_canonical wf ok fixed j hj) hm eq

/-- Signing service premise in octets. Only the queried *octets* must
agree. The semantic equality needed by the provenance theorem is derived. -/
def LoggedBytes (w : Nat) (world : World PK Bytes) (c : Crypto PK Bytes)
    (db : Snapshot PK) (s : Session) (u : Update Bytes) (l : Lane) : Prop :=
  ∀ j ∈ u.work s.receiver l, world.honest j.signer →
    ∀ pk, (⟨j.signer, j.segment.ski, pk⟩ : Binding PK) ∈ (db l).keys →
      c.verify pk j.msg j.segment.sig = true →
      ∃ m, Canonical w m ∧ world.queried pk m ∧ encode j.msg = encode m

theorem safe_from_octets {c : Crypto PK Bytes} {db : Snapshot PK} {s : Session}
    {u : Update Bytes} {world : World PK Bytes} {w : Nat} {p : Phase}
    (ha : admit c p db s u = true) (hp : p ≠ .legacy)
    (fixed : Fixed c .pq w) (trust : Faithful world .pq (db .pq))
    (discipline : Disciplined world .pq) (log : LoggedBytes w world c db s u .pq) :
    Safe world s u := by
  apply pq_safe ha hp trust discipline
  rintro ⟨j, hj, honest, pk, hk, hv, fresh⟩
  obtain ⟨m, hm, signed, eq⟩ := log j hj honest pk hk hv
  have he := bound_to_export (admit_iff.mp ha).2.1 (admit_pq hp ha) fixed j hj hm eq
  exact fresh (he.symm ▸ signed)

end NetworkPQC.BGP.Wire
