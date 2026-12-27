module

public import NetworkPQC.QUIC.Algorithms.Flight
public import NetworkPQC.PQC.Signature

@[expose] public section

/-!
# TLS key shares and variable certificate bytes

Only Hybrid values can enter the exact group check. HQC supplies a
separate size experiment, with no TLS identifier or security claim.
-/

namespace NetworkPQC.QUIC.Algorithms

open PQC

/-- The two key_exchange field lengths, before TLS vector framing. -/
structure Shares where
  client : ℕ
  server : ℕ
  deriving DecidableEq, Repr

/-- RFC 10024 sections 4.1 and 4.2. -/
inductive Hybrid where
  | x25519MLKEM768
  | secP256r1MLKEM768
  | secP384r1MLKEM1024
  deriving DecidableEq, Repr

namespace Hybrid

def all : List Hybrid := [.x25519MLKEM768,.secP256r1MLKEM768,.secP384r1MLKEM1024]

def shares : Hybrid → Shares
  | .x25519MLKEM768 => ⟨1184+32,1088+32⟩
  | .secP256r1MLKEM768 => ⟨65+1184,65+1088⟩
  | .secP384r1MLKEM1024 => ⟨97+1568,97+1568⟩

theorem sizes : all.map shares = [⟨1216,1120⟩,⟨1249,1153⟩,⟨1665,1665⟩] := by decide

/-- Without even counting the other fields, a 1200-byte datagram
cannot hold any of these complete ClientHello messages. -/
theorem larger_than_minimum (g : Hybrid) : 1200 < g.shares.client := by cases g <;> decide

end Hybrid

/-- Published HQC v5.1, 2026-11-09, section 4.2, Table 9. -/
inductive HQC where
  | hqc1 | hqc3 | hqc5
  deriving DecidableEq, Repr

namespace HQC

def all : List HQC := [.hqc1,.hqc3,.hqc5]

def keyBytes : HQC → ℕ
  | .hqc1 => 2241 | .hqc3 => 4514 | .hqc5 => 7237

def ciphertextBytes : HQC → ℕ
  | .hqc1 => 4433 | .hqc3 => 8978 | .hqc5 => 14421

/-- Hypothetical byte counts with a fixed additional amount per direction.
This records no TLS NamedGroup, encoding or KEM composition. -/
def hypothetical (h : HQC) (other : ℕ) : Shares :=
  ⟨h.keyBytes + other,h.ciphertextBytes + other⟩

theorem sizes : (all.map fun h => h.hypothetical 32) =
    [⟨2273,4465⟩,⟨4546,9010⟩,⟨7269,14453⟩] := by decide

end HQC

/-- A certificate path in validation order, ending with the leaf that
signs CertificateVerify. Omit the local trust anchor from the wire. -/
structure Auth where
  anchor : Sig
  intermediates : List Sig
  leaf : Sig
  deriving DecidableEq, Repr

namespace Auth

/-- Raw sizes only. Each issuer signs the next certificate. Each transmitted
certificate contains its subject's key. Add the leaf signature once. -/
def bytes (a : Auth) : ℕ :=
  a.anchor.bytes + (a.intermediates.map fun k => k.pkBytes + k.bytes).sum +
    a.leaf.pkBytes + a.leaf.bytes

def direct (s : Sig) : Auth := ⟨s,[],s⟩

theorem direct_bytes (s : Sig) : (direct s).bytes = s.pkBytes + 2 * s.bytes := by
  simp [bytes,direct]; omega

theorem intermediate_cost (a : Auth) (s : Sig) :
    ({a with intermediates := s :: a.intermediates} : Auth).bytes =
      a.bytes + s.pkBytes + s.bytes := by
  simp [bytes]; omega

/-- Conditional projection only for profiles already deemed supported,
valid and trustworthy by the surrounding TLS implementation. -/
def profile (a : Auth) : TLS.Profile :=
  ⟨.hybrid,List.replicate (a.intermediates.length + 1) .pq,.pq⟩

theorem profile_protected (a : Auth) : a.profile.Protected := by
  refine ⟨(a.profile.confidential_iff).mpr rfl,(a.profile.authenticated_path_iff).mpr ⟨?_,rfl⟩⟩
  exact fun _ h => (List.mem_replicate.mp h).2

end Auth

/-- TLS bytes excluding the entire key_share extensions in both Hellos
and excluding the raw keys and signatures in the Handshake stream. -/
structure Framing where
  clientOther : ℕ
  serverOther : ℕ
  handshakeOther : ℕ
  deriving DecidableEq, Repr

namespace Framing

variable (f : Framing)

/-- One share, counting the extension header (4), client list length
(2) and KeyShareEntry fields before the key_exchange value (4). -/
def single (g : Shares) : Exchange :=
  ⟨f.clientOther + 10 + g.client,f.serverOther + 8 + g.server,f.handshakeOther⟩

def offered (gs : List Hybrid) (g : Hybrid) : Exchange :=
  ⟨f.clientOther + 6 + (gs.map fun k => 4 + k.shares.client).sum,
    f.serverOther + 8 + g.shares.server,f.handshakeOther⟩

theorem singleton (g : Hybrid) : f.offered [g] g = f.single g.shares := by
  simp [offered,single]; omega

/-- A single candidate, with the real group match checked before
projecting to the repository's two-lane TLS model. Exclude HRR and
unoffered or repeated group names. Other ClientHello validity and
support for the exact signature algorithms are external assumptions. -/
def attempt (d : Layout) (c : TLS.Client) (gs : List Hybrid) (g : Hybrid)
    (a : Auth) : Option TLS.Profile :=
  let x := (f.offered gs g).addAuth a.bytes
  if gs.Nodup ∧ g ∈ gs ∧ TLS.Group.hybrid ∈ c.shares then
    offer c [a.profile] (x.received d) (fun _ => x.response d)
  else none

theorem attempt_iff (d : Layout) (c : TLS.Client) (gs : List Hybrid) (g : Hybrid) (a : Auth) :
    f.attempt d c gs g a = some a.profile ↔
      gs.Nodup ∧ g ∈ gs ∧ TLS.Group.hybrid ∈ c.shares ∧
      c.run TLS.optional [a.profile] = some a.profile ∧
      ∃ b, (f.offered gs g).authBudget d = some b ∧ a.bytes ≤ b := by
  rw [← Exchange.auth_iff,Exchange.fits,flight_iff]
  dsimp only [attempt]
  split
  · rename_i valid
    rw [offer_iff]
    simp [valid.1,valid.2.1,valid.2.2,a.profile_protected]
  · rename_i invalid
    exact ⟨fun h => by contradiction,fun h => False.elim (invalid ⟨h.1,h.2.1,h.2.2.1⟩)⟩

/-- Hold all surrounding bytes and the selected profile fixed.
Any number of extra distinct shares can be inserted at any position. -/
theorem extend_shares {d : Layout} {c : TLS.Client} {gs ts : List Hybrid} {g : Hybrid}
    {a : Auth} (prior : f.attempt d c gs g a = some a.profile)
    (added : gs.Sublist ts) (unique : ts.Nodup) :
    f.attempt d c ts g a = some a.profile := by
  rw [attempt_iff,← Exchange.auth_iff,Exchange.fits_iff] at prior ⊢
  obtain ⟨_,mem,present,chosen,ok⟩ := prior
  refine ⟨unique,added.subset mem,present,chosen,?_⟩
  have aux {as bs : List ℕ} (incr : as.Sublist bs) : as.sum ≤ bs.sum := by
    induction incr with
    | slnil => exact Nat.le_refl _
    | cons _ _ ih | cons_cons _ _ ih => simp only [List.sum_cons]; omega
  have le : (f.offered gs g).client ≤ (f.offered ts g).client :=
    Nat.add_le_add_left (aux (added.map (fun k => 4 + k.shares.client))) _
  exact Nat.le_trans ok (Nat.mul_le_mul_left 3 (d.wire_mono d.minimum le))

theorem add_share {d : Layout} {c : TLS.Client} {gs : List Hybrid} {g k : Hybrid} {a : Auth}
    (prior : f.attempt d c gs g a = some a.profile) (fresh : k ∉ gs) :
    f.attempt d c (k :: gs) g a = some a.profile :=
  f.extend_shares prior (List.sublist_cons_self k gs)
    (List.nodup_cons.mpr ⟨fresh,((f.attempt_iff ..).mp prior).1⟩)

/-- Fix the entire ClientHello and the authentication material. The
largest server share suffices to check all offered choices. -/
theorem all_choices_iff {gs : List Hybrid} {g : Hybrid} (d : Layout) (c : TLS.Client)
    (a : Auth) (mem : g ∈ gs) (largest : ∀ k ∈ gs, k.shares.server ≤ g.shares.server) :
    (∀ k ∈ gs, f.attempt d c gs k a = some a.profile) ↔
      f.attempt d c gs g a = some a.profile := by
  refine ⟨fun h => h _ mem,?_⟩
  intro ok k hk
  rw [attempt_iff,← Exchange.auth_iff,Exchange.fits_iff] at ok ⊢
  obtain ⟨unique,_,present,chosen,fits⟩ := ok
  refine ⟨unique,hk,present,chosen,?_⟩
  have le : (f.offered gs k).server ≤ (f.offered gs g).server :=
    Nat.add_le_add_left (largest k hk) _
  exact Nat.le_trans (Nat.add_le_add_right (d.wire_mono d.minimum le) _) fits

end Framing

/-- Size filter only. Model a single transmitted certificate and the
same signature profile for both the issuing authority and the leaf. -/
def fitting (x : Exchange) (d : Layout) : List Sig :=
  match x.authBudget d with
  | none => []
  | some b => Sig.all.filter fun s => decide (s.pkBytes + 2 * s.bytes ≤ b)

theorem mem_fitting_iff (x : Exchange) (d : Layout) (s : Sig) :
    s ∈ fitting x d ↔ (x.addAuth (Auth.direct s).bytes).fits d = true := by
  rw [Exchange.auth_iff,Auth.direct_bytes]
  cases h : x.authBudget d <;> simp [fitting,h,Sig.mem_all]

end NetworkPQC.QUIC.Algorithms
