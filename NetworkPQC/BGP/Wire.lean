import NetworkPQC.BGP.Model
import NetworkPQC.Core.Octets

/-!
# BGPsec signing input, RFC 8205 Fig. 9

The byte 0xFB is from the IANA documentation range. It denotes exactly
one hypothetical PQ parameter set per instantiation of the model. It is
not a negotiated identifier or an assignment for live deployment.
-/

namespace NetworkPQC.BGP.Wire

open Octets

def suite : Lane → UInt8
  | .classical => 0x01
  | .pq => 0xFB

def afiBytes : AFI → Bytes
  | .ipv4 => [0, 1]
  | .ipv6 => [0, 2]

def netBytes (n : Prefix) : Bytes :=
  afiBytes n.afi ++ (1 :: UInt8.ofNat n.bits.length :: pack n.bits)

def hopBytes (h : Hop) : Bytes :=
  UInt8.ofNat h.count :: UInt8.ofNat h.flags :: be 4 h.asn

def sigBytes (s : Segment Bytes) : Bytes :=
  be 20 s.ski.toNat ++ (be 2 s.sig.length ++ s.sig)

/-- Each older signature precedes the *newer* path segment in Fig. 9.
The innermost path segment stands alone. The ill-shaped cases are never
used for a canonical message. -/
def body : Path → List (Segment Bytes) → Bytes
  | [], _ => []
  | h :: _, [] => hopBytes h
  | h :: hs, s :: ss => sigBytes s ++ (hopBytes h ++ body hs ss)

def encode (m : Message Bytes) : Bytes :=
  be 4 m.target ++ (body m.path m.previous ++ (suite m.lane :: netBytes m.nlri))

structure Canonical (width : Nat) (m : Message Bytes) : Prop where
  dst : m.target < 2 ^ 32
  hops : ∀ h ∈ m.path, h.ok = true
  count : m.path.length = m.previous.length + 1
  signatures : ∀ s ∈ m.previous, s.sig.length = width
  network : m.nlri.wellFormed = true

theorem net_short {n : Prefix} (hn : n.wellFormed = true) : n.bits.length ≤ 128 := by
  have h := of_decide_eq_true hn
  have ha : n.afi.width ≤ 128 := by cases n.afi <;> decide
  exact Nat.le_trans h ha

@[simp] theorem length_net (n : Prefix) :
    (netBytes n).length = 4 + (n.bits.length + 7) / 8 := by
  unfold netBytes
  cases n.afi <;> simp [afiBytes] <;> omega

theorem net_inj {x y : Prefix} (hx : x.wellFormed = true) (hy : y.wellFormed = true)
    (he : netBytes x = netBytes y) : x = y := by
  have h₁ := net_short hx
  have h₂ := net_short hy
  have fixed (a : AFI) : (afiBytes a).length = 2 := by cases a <;> rfl
  obtain ⟨hf, hb⟩ := List.append_inj he (by simp [fixed])
  have haf : x.afi = y.afi := by
    exact (show ∀ a b, afiBytes a = afiBytes b → a = b by
      intro a b; cases a <;> cases b <;> decide) _ _ hf
  simp only [List.cons.injEq, true_and] at hb
  have hlen := byte_inj (by omega) (by omega) hb.1
  have hbits := pack_inj hlen hb.2
  cases x
  cases y
  simp_all

@[simp] theorem length_hop (h : Hop) : (hopBytes h).length = 6 := by simp [hopBytes]

theorem hop_inj {x y : Hop} (hx : x.ok = true) (hy : y.ok = true)
    (he : hopBytes x = hopBytes y) : x = y := by
  simp only [Hop.ok, validAS, Bool.and_eq_true, decide_eq_true_eq] at hx hy
  simp only [hopBytes, List.cons.injEq] at he
  have he₁ := byte_inj (by omega) (by omega) he.1
  have he₂ := byte_inj (by omega) (by omega) he.2.1
  have he₃ := be_inj (k := 4) hx.1.1.2 hy.1.1.2 he.2.2
  cases x
  cases y
  simp_all

@[simp] theorem length_sig (s : Segment Bytes) :
    (sigBytes s).length = 22 + s.sig.length := by
  simp only [sigBytes, List.length_append, length_be]
  omega

theorem sig_inj {x y : Segment Bytes} (he : sigBytes x = sigBytes y) : x = y := by
  unfold sigBytes at he
  have h := List.append_inj he (by simp)
  have hk := BitVec.toNat_inj.mp (be_inj (k := 20) x.ski.isLt y.ski.isLt h.1)
  have hb := List.append_inj_right h.2 (by simp)
  cases x
  cases y
  simp_all

theorem length_body {width : Nat} {path : Path} {ss : List (Segment Bytes)}
    (hlen : path.length = ss.length + 1)
    (hs : ∀ s ∈ ss, s.sig.length = width) :
    (body path ss).length = 6 + ss.length * (28 + width) := by
  induction ss generalizing path with
  | nil =>
    cases path with
    | nil => simp at hlen
    | cons => simp [body]
  | cons s ss ih =>
    cases path with
    | nil => simp at hlen
    | cons h path =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.forall_mem_cons] at hs
      simp only [body, List.length_append, length_sig, length_hop, hs.1, ih hlen hs.2,
        List.length_cons, Nat.succ_mul]
      omega

/-- Given equal counts, split each layer at its known field boundaries. -/
theorem body_inj {width : Nat} {p q : Path} {ss ts : List (Segment Bytes)}
    (hp : ∀ h ∈ p, h.ok = true) (hq : ∀ h ∈ q, h.ok = true)
    (hc : p.length = ss.length + 1) (hd : q.length = ts.length + 1)
    (hs : ∀ s ∈ ss, s.sig.length = width) (ht : ∀ s ∈ ts, s.sig.length = width)
    (hlen : ss.length = ts.length) (he : body p ss = body q ts) :
    p = q ∧ ss = ts := by
  induction ss generalizing ts p q with
  | nil =>
    have hts : ts = [] := List.eq_nil_of_length_eq_zero hlen.symm
    subst ts
    cases p with
    | nil => simp at hc
    | cons x xs =>
      cases q with
      | nil => simp at hd
      | cons y ys =>
        simp only [List.length_nil, List.length_cons, Nat.succ.injEq, List.length_eq_zero_iff] at hc hd
        subst xs ys
        rw [hop_inj (hp x List.mem_cons_self) (hq y List.mem_cons_self) he]
        exact ⟨rfl, rfl⟩
  | cons a ss ih =>
    cases ts with
    | nil => simp at hlen
    | cons b ts =>
      cases p with
      | nil => simp at hc
      | cons x xs =>
        cases q with
        | nil => simp at hd
        | cons y ys =>
          simp only [List.forall_mem_cons] at hp hq hs ht
          simp only [List.length_cons, Nat.succ.injEq] at hc hd hlen
          rw [body, body] at he
          obtain ⟨hab, htail⟩ := List.append_inj he (by simp [hs.1, ht.1])
          obtain ⟨hxy, hrest⟩ := List.append_inj htail (by simp)
          have := ih hp.2 hq.2 hc hd hs.2 ht.2 hlen hrest
          rw [sig_inj hab, hop_inj hp.1 hq.1 hxy, this.1, this.2]
          exact ⟨rfl, rfl⟩

theorem encoded_length {w : Nat} {m : Message Bytes} (h : Canonical w m) :
    (encode m).length = 15 + m.previous.length * (28 + w) + (m.nlri.bits.length + 7) / 8 := by
  simp only [encode, List.length_append, List.length_cons, length_be, length_net,
    length_body h.count h.signatures]
  omega

/-- No out-of-band count is needed. IPv6 contributes at most sixteen
prefix octets. One extra layer contributes at least twenty-eight octets. -/
theorem count_eq {w : Nat} {x y : Message Bytes} (hx : Canonical w x) (hy : Canonical w y)
    (he : encode x = encode y) : x.previous.length = y.previous.length := by
  have e := congrArg List.length he
  rw [encoded_length hx, encoded_length hy] at e
  have ha := net_short hx.network
  have hb := net_short hy.network
  have lower (a b : Nat) (h : a < b) : a * (28 + w) + (28 + w) ≤ b * (28 + w) := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ h
  by_cases h₁ : x.previous.length < y.previous.length
  · have := lower _ _ h₁
    omega
  by_cases h₂ : y.previous.length < x.previous.length
  · have := lower _ _ h₂
    omega
  omega

/-- Equality of signing octets implies equality of every semantic field,
including the target and all older SKIs and signature bytes. This lemma
uses one fixed width across both inputs. -/
theorem encode_inj {w : Nat} {x y : Message Bytes} (hx : Canonical w x) (hy : Canonical w y)
    (he : encode x = encode y) : x = y := by
  have hcount := count_eq hx hy he
  rw [encode, encode] at he
  obtain ⟨hdst, hrest⟩ := List.append_inj he (by simp)
  obtain ⟨hbody, hnet⟩ := List.append_inj hrest (by
    rw [length_body hx.count hx.signatures, length_body hy.count hy.signatures, hcount])
  have htarget := be_inj (k := 4) hx.dst hy.dst hdst
  obtain ⟨hpath, hsigs⟩ := body_inj hx.hops hy.hops hx.count hy.count hx.signatures
    hy.signatures hcount hbody
  obtain ⟨hcode, hn⟩ := List.cons.inj hnet
  have lane : x.lane = y.lane := by
    exact (show ∀ a b, suite a = suite b → a = b by
      intro a b; cases a <;> cases b <;> decide) _ _ hcode
  have nlri := net_inj hx.network hy.network hn
  cases x
  cases y
  simp_all

end NetworkPQC.BGP.Wire
