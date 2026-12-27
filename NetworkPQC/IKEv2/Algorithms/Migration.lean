module

public import NetworkPQC.IKEv2.Algorithms.Datagrams

@[expose] public section

/-!
# Enabling IKE fragmentation with fixed sizes

Enabling fragmentation preserves successful plans when the two directional
size contexts stay fixed. This hypothesis matters: advertising support
can itself make the unfragmentable INIT exceed the path budget.
-/

namespace NetworkPQC.IKEv2.Algorithms

theorem Path.Layout.enable {p : Path} {before after : Bool} {n : Nat} {xs : List Nat}
    (ok : p.Layout before n xs) (enabled : before = true → after = true) :
    p.Layout after n xs := by
  obtain ⟨pos,bound,plain | ⟨support,frags⟩⟩ := ok
  · exact ⟨pos,bound,.inl plain⟩
  · exact ⟨pos,bound,.inr ⟨enabled support,frags⟩⟩

theorem Path.Fits.enable {p : Path} {before after : Bool} {n : Nat}
    (ok : p.Fits before n) (enabled : before = true → after = true) :
    p.Fits after n :=
  (ok.partition.enable enabled).fits

def Transport.withFrag (t : Transport) (i r : Bool) : Transport :=
  { t with initiatorFrag := i, responderFrag := r }

variable {t : Transport} {c : Choice} {initFrag respFrag : Bool}

theorem Transport.admits_enable (ok : t.admits c = true)
    (enabled : t.both = true → (t.withFrag initFrag respFrag).both = true) :
    (t.withFrag initFrag respFrag).admits c = true := by
  obtain ⟨⟨⟨req,⟨xs,out⟩⟩,⟨res,⟨ys,back⟩⟩⟩,all⟩ := admits_iff.mp ok
  refine admits_iff.mpr ⟨⟨⟨req,xs,out.enable enabled⟩,⟨res,ys,back.enable enabled⟩⟩,?_⟩
  intro m mem
  obtain ⟨k,known,a,b⟩ := all m mem
  exact ⟨k,known,a.enable enabled,b.enable enabled⟩

/-- With fixed INIT sizes, post-INIT sizes and budgets, enabling fragmentation
does not lose any feasible choice, even under a total datagram cap. -/
theorem plansWithin_enable {i r : Peer} {o : Proposal} {p : Policy}
    {trusted : KEM → Bool} {authPQ : Bool} {rounds limit : Nat}
    (ok : c ∈ plansWithin t i r o p trusted authPQ rounds limit)
    (enabled : t.both = true → (t.withFrag initFrag respFrag).both = true) :
    c ∈ plansWithin (t.withFrag initFrag respFrag) i r o p trusted authPQ rounds limit := by
  rw [plansWithin,List.mem_filter,plansUDP,List.mem_filter] at ok ⊢
  obtain ⟨⟨planned,ready⟩,budget⟩ := ok
  have ready' := Transport.admits_enable ready enabled
  refine ⟨⟨planned,ready'⟩,?_⟩
  rw [Transport.datagrams, ite_eq_left ready] at budget
  rw [Transport.datagrams, ite_eq_left ready']
  exact budget

end NetworkPQC.IKEv2.Algorithms
