import NetworkPQC.BGP.Export
import NetworkPQC.BGP.Reader

/-!
# Successful requests suffice, without an always-available signer

The signer may decline arbitrary requests. A registered key and an
authentic signature are required only for segments it actually returns.
The theorem covers the PQ-only profile and a locally generated packet;
it makes no assertion about delivery by the network.
-/

namespace NetworkPQC.BGP.Export

open Octets Packet

variable {PK : Type} {c : Crypto PK Bytes} {db : Snapshot PK} {s : Session}
  {sign : Signer Bytes} {n : Prefix} {dst : ASN} {path : Path}

/-- A postcondition on a single signing service. -/
def EmitsValid (c : Crypto PK Bytes) (db : Snapshot PK) (sign : Signer Bytes) : Prop :=
  ∀ h m seg, m.lane = .pq → sign .pq h m = some seg →
    0 < c.size .pq seg.sig ∧
    ∃ pk, (⟨h.asn, seg.ski, pk⟩ : Binding PK) ∈ (db .pq).keys ∧ c.verify pk m seg.sig = true

theorem checked_build (correct : EmitsValid c db sign) {ss : List (Segment Bytes)}
    (hb : build sign .pq n dst path = some ss) :
    ss.length = path.length ∧ (∀ seg ∈ ss, 0 < c.size .pq seg.sig) ∧
      ∀ j ∈ jobs .pq n dst path ss, j.check c (db .pq).keys = true := by
  induction path generalizing ss dst with
  | nil =>
    rw [build] at hb
    cases hb
    simp [jobs]
  | cons h hs ih =>
    rw [build] at hb
    cases he : build sign .pq n h.asn hs with
    | none => rw [he, no_restart] at hb; contradiction
    | some tail =>
      let m : Message Bytes := ⟨dst, h :: hs, tail, .pq, n⟩
      cases issue : sign .pq h m with
      | none =>
        rw [he] at hb
        simp [add, show sign .pq h ⟨dst, h :: hs, tail, .pq, n⟩ = none from issue] at hb
      | some seg =>
        obtain ⟨hlen, hpos, ok⟩ := ih he
        obtain ⟨positive, key⟩ := correct _ _ _ rfl issue
        rw [he] at hb
        change (sign .pq h m).bind (fun x => some (x :: tail)) = some ss at hb
        rw [issue, Option.bind_some] at hb
        have eq : seg :: tail = ss := Option.some.inj hb
        subst ss
        refine ⟨by simp [hlen], List.forall_mem_cons.mpr ⟨positive, hpos⟩, ?_⟩
        rw [jobs, List.forall_mem_cons]
        exact ⟨Job.check_iff.mpr key, ok⟩

structure Reception (db : Snapshot PK) (s : Session) (n : Prefix) (path : Path) : Prop where
  secure : s.bgpsec = true
  localAS : validAS s.receiver = true
  prefixOk : n.wellFormed = true
  ingress : path.head?.map Hop.asn = some s.peer
  hops : path.all Hop.ok = true
  noLoop : s.receiver ∉ expand path
  ready : (db .pq).ready = true
  originValid : ∃ v ∈ (db .pq).vrps, v.Matches n (origin path)

theorem produced_iff (expected : Reception db s n path) (correct : EmitsValid c db sign) :
    let u := generate sign .pqOnly n s.receiver path
    admit c .pqOnly db s u = true ↔
      (build sign .pq n s.receiver path).isSome = true ∧ u.bytes c ≤ limit s.extended := by
  intro u
  constructor
  · intro ok
    exact ⟨Option.isSome_iff_exists.mpr (by
      obtain ⟨ss, he, _⟩ := (admit_pq (by decide) ok).block
      exact ⟨ss, he⟩), (admit_iff.mp ok).1⟩
  · rintro ⟨done, size⟩
    obtain ⟨ss, hb⟩ := Option.isSome_iff_exists.mp done
    have block : u.block .pq = some ss := hb
    obtain ⟨hlen, hpos, ok⟩ := checked_build correct hb
    refine admit_iff.mpr ⟨size, ⟨expected.secure, expected.localAS, expected.prefixOk, rfl,
      expected.ingress, expected.hops, expected.noLoop,
      .inr (Option.isSome_iff_exists.mpr ⟨ss, block⟩), ?_⟩, ?_⟩
    · rintro (_|_)
      · rfl
      · rw [block, aligned, Bool.and_eq_true]
        exact ⟨decide_eq_true hlen, List.all_eq_true.mpr fun x hx => decide_eq_true (hpos x hx)⟩
    · rintro (_|_) need
      · contradiction
      · refine ⟨expected.ready, ⟨ss, block, hlen⟩, ?_, expected.originValid⟩
        rw [Update.work, block, Option.getD_some]
        exact ok

theorem packet_round_trip_iff (expected : Reception db s n path)
    (correct : EmitsValid c db sign) (raw : ∀ l, c.size l = List.length)
    {nh : Bytes} (next : nh.length = nextHopLength n.afi) :
    let u := generate sign .pqOnly n s.receiver path
    let f : Frame := ⟨u, nh⟩
    receive c .pqOnly db s f.bytes = some f ↔
      (build sign .pq n s.receiver path).isSome = true ∧ u.bytes c ≤ limit s.extended := by
  intro u f
  rw [receive_iff raw]
  have he := produced_iff expected correct
  exact ⟨fun h => he.mp h.2.2.2, fun h => ⟨rfl, next, rfl, he.mpr h⟩⟩

end NetworkPQC.BGP.Export
