module

public import NetworkPQC.IKEv2.Algorithms.Planning

@[expose] public section

/-!
# Two independent resource limits

Given one ordered sequence of completed exchanges, count the UDP datagrams
in both directions on an ideal loss-free execution. No coalescing or
retransmission. The number of round trips remains unchanged by fragmentation.
-/

namespace NetworkPQC.IKEv2.Algorithms

namespace Leg

/-- All protected messages in one direction, ending with IKE_AUTH. -/
def Series (l : Leg) (d : Direction) (both : Bool) : List Method → Nat → Prop
  | [], n => ∃ xs, l.path.Layout both l.authBody xs ∧ n = xs.length
  | m :: ms, n => ∃ k xs rest, KEM.lookup m = some k ∧
      l.path.Layout both (k.ke d) xs ∧ l.Series d both ms rest ∧ n = xs.length + rest

/-- Arithmetic after `Transport.admits` has checked the methods and budgets.
The default branch for unknown methods is unreachable on admitted inputs. -/
def count (l : Leg) (d : Direction) : List Method → Nat
  | [] => l.path.count l.authBody
  | m :: ms => ((KEM.lookup m).map (fun k => l.path.count (k.ke d))).getD 0 + l.count d ms

variable {l : Leg} {d : Direction} {both : Bool} {ms : List Method} {first : Method} {n : Nat}

theorem series_count (ends : l.Endpoints d both first) (mid : l.Intermediate d both ms) :
    l.Series d both ms (l.count d ms) := by
  induction ms with
  | nil =>
    have ok := Path.fits_iff.mpr ends.2
    exact ⟨_, ok.partition, Path.count_eq⟩
  | cons m ms ih =>
    obtain ⟨k, known, layouts⟩ := mid m List.mem_cons_self
    have fit := Path.fits_iff.mpr layouts
    refine ⟨k, _, _, known, fit.partition,
      ih (fun m' h => mid m' (List.mem_cons_of_mem _ h)), ?_⟩
    simp [count, known, Path.count_eq]

theorem Series.lower (h : l.Series d both ms n) : l.count d ms ≤ n := by
  induction ms generalizing n with
  | nil =>
    obtain ⟨xs, ok, rfl⟩ := h
    rw [count,Path.count_eq]
    exact ok.minimal
  | cons m ms ih =>
    obtain ⟨k,xs,rest,known,ok,tail,rfl⟩ := h
    rw [count, known]
    simp only [Option.map_some, Option.getD_some, Path.count_eq]
    exact Nat.add_le_add ok.minimal (ih tail)

end Leg

namespace Transport

/-- Minimum total number of datagrams, including both INIT messages. -/
def datagrams (t : Transport) (c : Choice) : Option Nat :=
  if t.admits c then
    some (2 + t.request.count .request c.extra + t.response.count .response c.extra)
  else none

def Within (t : Transport) (x : Init) (rs : List Round) (limit : Nat) : Prop :=
  t.Trace x rs ∧ ∃ out back,
    t.request.Series .request t.both ((headers rs).map Event.request) out ∧
    t.response.Series .response t.both ((headers rs).map Event.response) back ∧
    2 + out + back ≤ limit

variable {t : Transport} {x : Init} {rs : List Round} {a : Auth} {p : Policy}
  {pq : Method → Bool} {limit : Nat}

/-- For an authorized trace, the total fits exactly when layouts for
the actual messages exist with that aggregate budget. -/
theorem datagrams_iff (ok : authorize p pq x rs a = true) :
    (t.datagrams x.choice).any (fun n => decide (n ≤ limit)) = true ↔
      t.Within x rs limit := by
  obtain ⟨req,res,_⟩ := completed_methods ok
  constructor
  · intro enough
    unfold datagrams at enough
    split at enough
    · rename_i fits
      have trace := (trace_iff ok).mp fits
      have out := Leg.series_count trace.1.1 trace.2.1
      have back := Leg.series_count trace.1.2 trace.2.2
      refine ⟨trace, _, _, out, back, ?_⟩
      rw [req,res]
      simpa using enough
    · contradiction
  · rintro ⟨trace,out,back,reqLayout,resLayout,total⟩
    have q := reqLayout.lower
    have r := resLayout.lower
    rw [req] at q
    rw [res] at r
    rw [datagrams, ite_eq_left ((trace_iff ok).mpr trace)]
    simp
    omega

end Transport

/-- Bound both successful round trips and the total number of datagrams. -/
def plansWithin (t : Transport) (i r : Peer) (o : Proposal) (p : Policy)
    (trusted : KEM → Bool) (authPQ : Bool) (rounds limit : Nat) : List Choice :=
  (plansUDP t i r o p trusted authPQ rounds).filter fun c =>
    (t.datagrams c).any (fun n => decide (n ≤ limit))

theorem mem_plansWithin_iff {t : Transport} {i r : Peer} {o : Proposal} {p : Policy}
    {trusted : KEM → Bool} {authPQ : Bool} {rounds limit : Nat} {c : Choice} (tag : Nat) :
    c ∈ plansWithin t i r o p trusted authPQ rounds limit ↔
      ∃ (rs : List Round) (a : Auth), a.pq = authPQ ∧ rs.length + 2 ≤ rounds ∧
        authorize p (classify trusted) ⟨tag,i,r,o,c⟩ rs a = true ∧
        t.Within ⟨tag,i,r,o,c⟩ rs limit := by
  rw [plansWithin, List.mem_filter, mem_plansUDP_iff tag]
  constructor
  · rintro ⟨⟨rs,a,label,bound,ok,_⟩, fits⟩
    exact ⟨rs,a,label,bound,ok,(Transport.datagrams_iff ok).mp fits⟩
  · rintro ⟨rs,a,label,bound,ok,within⟩
    exact ⟨⟨rs,a,label,bound,ok,within.1⟩,(Transport.datagrams_iff ok).mpr within⟩

end NetworkPQC.IKEv2.Algorithms
