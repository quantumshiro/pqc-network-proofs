module

public import NetworkPQC.IKEv2.Handshake

@[expose] public section

/-!
# Conditional composition of exchange and authentication assurance

The cryptographic obligations are inputs. In particular the update
rule must preserve a protected key state on a later successful exchange
and it must establish that state after a successful PQ exchange. These
are assumptions about a concrete implementation, not results about a
specific KEM, PRF, authentication method or computational adversary.
-/

namespace NetworkPQC.IKEv2

structure KeyModel (K : Type) where
  initial : Init → K
  update : K → Round → K
  protectedKey : K → Prop

variable {K : Type}

/-- The postconditions of the key implementation are only required
for accepted INITs and locally successful rounds. -/
structure KeyModel.Sound (keys : KeyModel K) (pq : Method → Bool) : Prop where
  first : ∀ x : Init, x.Agreed → pq x.choice.first = true → keys.protectedKey (keys.initial x)
  next : ∀ k r, r.event.completed = true →
    (keys.protectedKey k ∨ pq r.event.request = true) → keys.protectedKey (keys.update k r)

def KeyModel.final (keys : KeyModel K) (x : Init) (rs : List Round) :=
  rs.foldl keys.update (keys.initial x)

variable {keys : KeyModel K} {pq : Method → Bool} {rs : List Round} {x : Init}
  {p : Policy} {a : Auth}

theorem successful (ok : authorize p pq x rs a = true) :
    ∀ r ∈ rs, r.event.completed = true := by
  have schedule_ok (g : Nat) (ms : List Method) : ∀ e ∈ schedule g ms, e.completed = true := by
    induction ms generalizing g with
    | nil => simp [schedule]
    | cons m rest ih =>
      intro e h
      rcases List.mem_cons.mp h with rfl | tail
      · rfl
      exact ih (g+1) e tail
  intro r h
  have mem : r.event ∈ headers rs := List.mem_map_of_mem h
  rw [(authorize_iff.mp ok).2.1] at mem
  exact schedule_ok _ _ r.event mem

theorem KeyModel.Sound.fold (sound : keys.Sound pq) (k : K)
    (done : ∀ r ∈ rs, r.event.completed = true)
    (good : keys.protectedKey k ∨ ∃ m ∈ (headers rs).map Event.request, pq m = true) :
    keys.protectedKey (rs.foldl keys.update k) := by
  induction rs generalizing k with
  | nil => simpa [headers] using good
  | cons r rs ih =>
    apply ih (keys.update k r) (fun s h => done s (List.mem_cons_of_mem _ h))
    rcases good with safe | ⟨m,hm,post⟩
    · exact Or.inl (sound.next k r (done r List.mem_cons_self) (.inl safe))
    rcases List.mem_cons.mp hm with rfl | later
    · exact Or.inl (sound.next k r (done r List.mem_cons_self) (.inr post))
    · exact Or.inr ⟨m,later,post⟩

/-- Requiring a PQ contribution gives the key postcondition for the
actual execution, including subsequent classical rounds. -/
theorem key_assurance (sound : keys.Sound pq) (need : p.exchange = true)
    (ok : authorize p pq x rs a = true) : keys.protectedKey (keys.final x rs) := by
  obtain ⟨agree,_,_,_,perm⟩ := authorize_iff.mp ok
  obtain ⟨m,mem,post⟩ := perm.1 need
  apply sound.fold _ (successful ok)
  rcases List.mem_cons.mp mem with rfl | extra
  · exact Or.inl (sound.first x agree post)
  · right
    rw [(completed_methods ok).1]
    exact ⟨m,extra,post⟩

/-- The caller must justify authentication independently. A PQ key
contribution alone supplies no assumption about the peer's identity. -/
theorem strict_safe {authenticated : Binding → Prop} (sound : keys.Sound pq)
    (trust : a.verified = true → a.pq = true → authenticated a.bound)
    (ok : authorize strict pq x rs a = true) :
    keys.protectedKey (keys.final x rs) ∧ authenticated (bindTo x rs rs.length) := by
  obtain ⟨_,_,auth,bound,perm⟩ := authorize_iff.mp ok
  refine ⟨key_assurance sound rfl ok,?_⟩
  rw [← bound]
  exact trust auth (perm.2 rfl)

/-- Hold the negotiated methods, observed rounds and authentication
fixed. This separates loss of service on tightening from a new choice
or new exchange failures. -/
theorem tightening_iff (base : authorize ⟨false,false⟩ pq x rs a = true) :
    authorize strict pq x rs a = false ↔
      (∀ m ∈ x.choice.methods, pq m = false) ∨ a.pq = false := by
  obtain ⟨agreed,trace,auth,bound,_⟩ := authorize_iff.mp base
  rw [← Bool.not_eq_true,authorize_iff]
  cases a.pq <;> simp [agreed,trace,auth,bound,strict,Policy.permits]

end NetworkPQC.IKEv2
