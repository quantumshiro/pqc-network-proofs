import NetworkPQC.BGP.Algorithms.Cost
import NetworkPQC.BGP.SLH
import NetworkPQC.BGP.MLDSA
import NetworkPQC.BGP.Reader

/-!
# A verifier selected by local configuration

The experimental PQ lane denotes one provisioned algorithm for each
run. No fallback on a failed check and no guessing a profile from
lengths. Draft sizes can be planned, but cannot validate an UPDATE.
-/

namespace NetworkPQC.BGP.Algorithms

open Octets PQC Export Waves

abbrev Check := Bytes → Bytes → Bytes → Bool

def verify : Sig → Check
  | .ml44 => ML.check .MLDSA_44
  | .ml65 => ML.check .MLDSA_65
  | .ml87 => ML.check .MLDSA_87
  | .slh h p => fun pk msg raw => PQC.SLH.verify h p pk msg (BGP.SLH.domain h p) raw
  | .fn512 | .fn1024 => fun _ _ _ => false

def crypto (a : Sig) (old : Check := fun _ _ _ => false) : Crypto Bytes Bytes where
  size _ := List.length
  verify pk m raw :=
    match m.lane with
    | .classical => old pk (Wire.encode m) raw
    | .pq => verify a pk (Wire.encode m) raw

variable {a : Sig} {old : Check} {pk msg raw : Bytes} {m : Message Bytes}

theorem ml_agrees (s : MLDSA.ParameterSet) (old : Check) :
    crypto (mlSet s) old = ML.crypto s old := by cases s <;> rfl

theorem slh_agrees (h : SLHHash) (p : SLHSet) (old : Check) :
    crypto (.slh h p) old = BGP.SLH.crypto h p old := rfl

theorem verified_layout (ok : verify a pk msg raw = true) :
    a.draft = false ∧ pk.length = a.pkBytes ∧ raw.length = a.bytes := by
  have ml (s : MLDSA.ParameterSet) (h : ML.check s pk msg raw = true) :
      (mlSet s).draft = false ∧ pk.length = (mlSet s).pkBytes ∧ raw.length = (mlSet s).bytes := by
    simp only [ML.check,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [(ml_reference s).1,(ml_reference s).2]
    exact ⟨by cases s <;> rfl,h.1.2,h.1.1⟩
  cases a with
  | ml44 => exact ml .MLDSA_44 ok
  | ml65 => exact ml .MLDSA_65 ok
  | ml87 => exact ml .MLDSA_87 ok
  | slh h p =>
    simp only [verify] at ok
    obtain ⟨key,sig,_⟩ := PQC.SLH.accepted_layout ok
    exact ⟨rfl,key,sig⟩
  | fn512 | fn1024 => contradiction

theorem layout (lane : m.lane = .pq) (ok : (crypto a old).verify pk m raw = true) :
    a.draft = false ∧ pk.length = a.pkBytes ∧ raw.length = a.bytes := by
  simp only [crypto,lane] at ok
  exact verified_layout ok

theorem fixed (a : Sig) (old : Check) : Wire.Fixed (crypto a old) .pq a.bytes :=
  fun _ _ _ lane ok => (layout lane ok).2.2

variable {s : Session} {db : Snapshot Bytes} {u : Update Bytes} {p : Phase}

theorem supported_profile (ok : admit (crypto a old) p db s u = true)
    (strict : p ≠ .legacy) : a.draft = false := by
  have pq := admit_pq strict ok
  obtain ⟨ss,block,size⟩ := pq.block
  have pos := List.length_pos_iff.mpr (admit_iff.mp ok).2.1.nonempty
  rw [← size] at pos
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil ss (List.length_pos_iff.mp pos)
  exact pq.segments block (fun _ => a.draft = false)
    (fun _ _ _ lane valid => (layout lane valid).1) x hx

/-- Byte-level safety and the profile-specific path ceiling follow
together. Trust and query logging are external premises. -/
theorem receive_safe {frame : Packet.Frame} {world : World Bytes Bytes}
    (ok : Packet.receive (crypto a old) p db s raw = some frame) (strict : p ≠ .legacy)
    (trust : Faithful world .pq (db .pq)) (disc : Disciplined world .pq)
    (record : Wire.LoggedBytes a.bytes world (crypto a old) db s frame.update .pq) :
    a.draft = false ∧ raw = frame.bytes ∧ raw.length ≤ limit s.extended ∧
    frame.update.path.length ≤ capacity s.extended 44 [a.bytes] ∧ Safe world s frame.update := by
  have widths : ∀ l, (crypto a old).size l = List.length := fun _ => rfl
  have ha := ((Packet.receive_iff widths).mp ok).2.2.2
  obtain ⟨eq,fits,safe⟩ :=
    Packet.receive_safe widths ok strict (fixed a old) trust disc record
  have floor : WidthFloor (crypto a old) .pq a.bytes :=
    fun _ _ _ lane pass => (fixed a old _ _ _ lane pass).symm.le
  exact ⟨supported_profile ha strict,eq,fits,pq_length_bound ha strict _ floor,safe⟩

/-- Connect classical-to-PQ budget calculations to generated messages.
The classical 72-byte scenario is an explicit assumption on signatures
passing the previous verifier. No such premise is needed for PQ. -/
theorem classical_entry {f : Feed Bytes Bytes}
    (cfg : f.crypto = crypto a old)
    (ready : Ready f.crypto f.db f.session f.sign .dual .dual f.net f.path)
    (oldSize : ∀ key input sig, old key input sig = true → sig.length = 72)
    (base : overhead f.net 0 = Profiles.v4) :
    f.contract = (Work.mk f.session.peer f.session.receiver f.path.length
      f.extra f.session.extended f.allowDual none).entry a := by
  let width := fun l : Lane => match l with
    | .classical => 72
    | .pq => a.bytes
  have sizes : ∀ l key input sig, input.lane = l →
      f.crypto.verify key input sig = true → f.crypto.size l sig = width l := by
    rw [cfg]
    intro l key input sig lane pass
    cases l with
    | classical =>
      simp only [crypto,lane] at pass
      exact oldSize _ _ _ pass
    | pq => exact fixed a old _ _ _ lane pass
  rw [contract_sized_verified ready width sizes]
  have overheadEq : overhead f.net f.extra = Profiles.v4 + f.extra := by
    rw [← base]
    simp only [overhead,Nat.add_zero]
  rw [overheadEq]
  rfl

end NetworkPQC.BGP.Algorithms
