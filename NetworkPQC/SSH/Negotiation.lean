module

public import Std

@[expose] public section

/-!
# SSH transport negotiation for signature-based key exchanges

The lists contain effective algorithm names. All listed key exchanges
require a signing host key and every listed host algorithm can sign.
Other transport algorithms are assumed compatible. Client order is
decisive. The match is on a name, not on a security-class bit.
-/

namespace NetworkPQC.SSH

inductive Kex where
  | curve25519
  | mlkem768x25519
  | sntrup761x25519
  deriving DecidableEq, Repr

def Kex.hybrid : Kex → Bool
  | .curve25519 => false
  | .mlkem768x25519 | .sntrup761x25519 => true

inductive Host where
  | ed25519
  | mldsa44Ed25519
  deriving DecidableEq, Repr

def Host.composite (h : Host) := decide (h = .mldsa44Ed25519)

structure Suite where
  kex : Kex
  host : Host
  deriving DecidableEq, Repr

structure Offer where
  exchanges : List Kex
  hosts : List Host
  deriving DecidableEq, Repr

structure Policy where
  requireHybrid : Bool
  requireComposite : Bool
  deriving DecidableEq, Repr

def permissive : Policy := ⟨false,false⟩
def hardened : Policy := ⟨true,true⟩

def Policy.keyOK (p : Policy) (k : Kex) := !p.requireHybrid || k.hybrid
def Policy.hostOK (p : Policy) (h : Host) := !p.requireComposite || h.composite
def Policy.allows (p : Policy) (x : Suite) := p.keyOK x.kex && p.hostOK x.host

theorem hardened_iff (x : Suite) :
    hardened.allows x = true ↔ x.kex.hybrid = true ∧ x.host.composite = true := by
  simp [Policy.allows, Policy.keyOK, Policy.hostOK, hardened]

def first {α : Type} [DecidableEq α] (c s : List α) :=
  c.find? fun x => decide (x ∈ s)

variable {α : Type} [DecidableEq α] {a : α} {c s t : List α}

theorem first_iff :
    first c s = some a ↔
      a ∈ s ∧ ∃ before after, c = before ++ a :: after ∧ ∀ b ∈ before, b ∉ s := by
  simp [first,List.find?_eq_some_iff_append]

theorem first_available :
    (first c s).isSome = true ↔ ∃ b ∈ c, b ∈ s := by
  simp [first,List.find?_isSome]

theorem first_mem (ok : first c s = some a) : a ∈ c ∧ a ∈ s :=
  ⟨List.mem_of_find?_eq_some ok,(first_iff.mp ok).1⟩

theorem server_perm (h : s.Perm t) : first c s = first c t := by
  have f : (fun x => decide (x ∈ s)) = (fun x => decide (x ∈ t)) := by
    funext x
    simp [h.mem_iff]
  rw [first,first,f]

/-- Removing nonpreferred names does not disturb a chosen name that survives. -/
theorem first_filter {f : α → Bool} (ok : first c s = some a) (keep : f a = true) :
    first (c.filter f) s = some a := by
  obtain ⟨mem,u,v,rfl,earlier⟩ := first_iff.mp ok
  apply first_iff.mpr
  refine ⟨mem,u.filter f,v.filter f,by simp [keep],?_⟩
  exact fun b hb => earlier b (List.mem_filter.mp hb).1

namespace Offer

def advertises (c : Offer) (x : Suite) : Prop :=
  x.kex ∈ c.exchanges ∧ x.host ∈ c.hosts

def restricted (c : Offer) (p : Policy) : Offer :=
  ⟨c.exchanges.filter p.keyOK,c.hosts.filter p.hostOK⟩

def choose (c s : Offer) : Option Suite := do
  let k ← first c.exchanges s.exchanges
  let h ← first c.hosts s.hosts
  return ⟨k,h⟩

variable {c s t : Offer} {x : Suite} {p : Policy}

theorem choose_iff :
    c.choose s = some x ↔ first c.exchanges s.exchanges = some x.kex ∧
      first c.hosts s.hosts = some x.host := by
  cases x
  simp [choose,Option.bind_eq_some_iff]

theorem available_iff :
    (c.choose s).isSome = true ↔ ∃ x, c.advertises x ∧ s.advertises x := by
  have parts : (c.choose s).isSome = true ↔
      (first c.exchanges s.exchanges).isSome = true ∧
      (first c.hosts s.hosts).isSome = true := by
    simp only [Option.isSome_iff_exists, choose_iff]
    exact ⟨fun ⟨x,k,h⟩ => ⟨⟨_,k⟩,⟨_,h⟩⟩,fun ⟨⟨k,hk⟩,⟨h,hh⟩⟩ => ⟨⟨k,h⟩,hk,hh⟩⟩
  rw [parts,first_available,first_available]
  constructor
  · rintro ⟨⟨k,a,b⟩,⟨h,d,e⟩⟩
    exact ⟨⟨k,h⟩,⟨a,d⟩,b,e⟩
  · rintro ⟨x,⟨a,b⟩,d,e⟩
    exact ⟨⟨_,a,d⟩,⟨_,b,e⟩⟩

theorem selected (ok : c.choose s = some x) : c.advertises x ∧ s.advertises x := by
  obtain ⟨k,h⟩ := choose_iff.mp ok
  exact ⟨⟨(first_mem k).1,(first_mem h).1⟩,(first_mem k).2,(first_mem h).2⟩

theorem server_order (c : Offer) (k : s.exchanges.Perm t.exchanges)
    (h : s.hosts.Perm t.hosts) : c.choose s = c.choose t := by
  unfold choose
  rw [server_perm k,server_perm h]

theorem restricted_iff : (c.restricted p).advertises x ↔
    c.advertises x ∧ p.allows x = true := by
  simp only [advertises,restricted,List.mem_filter,Policy.allows,Bool.and_eq_true]
  exact ⟨fun ⟨⟨a,b⟩,d,e⟩ => ⟨⟨a,d⟩,b,e⟩,fun ⟨⟨a,d⟩,b,e⟩ => ⟨⟨a,b⟩,d,e⟩⟩

theorem trimmed_iff : ((c.restricted p).choose s).isSome = true ↔
    ∃ x, c.advertises x ∧ s.advertises x ∧ p.allows x = true := by
  rw [available_iff]
  simp only [restricted_iff]
  exact ⟨fun ⟨x,⟨a,b⟩,d⟩ => ⟨x,a,d,b⟩,fun ⟨x,a,d,b⟩ => ⟨x,⟨a,b⟩,d⟩⟩

theorem trim_preserves (ok : c.choose s = some x) (safe : p.allows x = true) :
    (c.restricted p).choose s = some x := by
  obtain ⟨k,h⟩ := choose_iff.mp ok
  obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp safe
  exact choose_iff.mpr ⟨first_filter k a,first_filter h b⟩

/-- A policy applied after SSH chooses one pair does not retry a later
pair. Quantifying over client permutations permits any offered common
pair to be first. Host verification is checked separately. -/
theorem all_client_orders_iff :
    (∀ order : Offer, c.exchanges.Perm order.exchanges → c.hosts.Perm order.hosts →
      ∃ x, order.choose s = some x ∧ p.allows x = true) ↔
    (c.choose s).isSome = true ∧
      ∀ x, c.advertises x → s.advertises x → p.allows x = true := by
  constructor
  · intro all
    obtain ⟨x,hx,_⟩ := all c (.refl _) (.refl _)
    refine ⟨Option.isSome_iff_exists.mpr ⟨x,hx⟩,?_⟩
    rintro ⟨k,h⟩ ⟨kc,hc⟩ ⟨ks,hs⟩
    obtain ⟨y,ok,safe⟩ := all ⟨k :: c.exchanges.erase k,h :: c.hosts.erase h⟩
      (List.perm_cons_erase kc) (List.perm_cons_erase hc)
    obtain ⟨ky,hy⟩ := choose_iff.mp ok
    simp [first,ks] at ky
    simp [first,hs] at hy
    cases y
    simp_all
  · rintro ⟨avail,all⟩ order ks hs
    obtain ⟨x,⟨k,h⟩,both⟩ := available_iff.mp avail
    obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp ((available_iff (c := order) (s := s)).mpr
      ⟨x,⟨ks.mem_iff.mp k,hs.mem_iff.mp h⟩,both⟩)
    obtain ⟨⟨yk,yh⟩,ys⟩ := selected hy
    exact ⟨y,hy,all _ ⟨ks.mem_iff.mpr yk,hs.mem_iff.mpr yh⟩ ys⟩

end Offer

end NetworkPQC.SSH
