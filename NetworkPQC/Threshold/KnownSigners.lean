module

public import NetworkPQC.Threshold.Assessment

@[expose] public section

/-!
# Counting more signers when some identities are known

I is a fixed upper bound on the signer pool. S is a subset already
known to sign. Additional observations count distinct IDs in I \ S.
A signer in S may fail just like a newly counted one. Only signing
service is tested here. The receiver policy is a separate obligation.

The dual test has two budgets. A failure can hit at most t of the known
IDs, while a signer omitted from the final pool costs no failure budget.
-/

namespace NetworkPQC.Adoption.KnownSigners

open Finset Threshold Threshold.Topology

variable {V : Type} [LinearOrder V] {I S D H : Finset V} {F : Family V}
  {m t k : ℕ} {ps : List (List V)} {ds : List (List (List V))}

/-- At least m additional, distinct signers are counted, without knowing
which ones. All completions must preserve a candidate after every loss. -/
def Guaranteed (I S : Finset V) (m t : ℕ) (F : Family V) : Prop :=
  ∀ D, S ⊆ D → D ⊆ I → S.card + m ≤ D.card → Robust D t (Available F)

/-- For a fixed placement, a loss of size at most t can remove every
candidate exactly when a hitting set contains at most t live signers. -/
theorem outage_iff (sub : ∀ p ∈ F, p ⊆ I) (di : D ⊆ I) :
    ¬Robust D t (Available F) ↔
      ∃ H ⊆ I, Cuts F H ∧ (H ∩ D).card ≤ t := by
  constructor
  · intro fail
    unfold Robust at fail
    push Not at fail
    obtain ⟨B, _, size, absent⟩ := fail
    let H := I \ (D \ B)
    have restore : I \ H = D \ B :=
      Finset.sdiff_sdiff_eq_self (Subset.trans sdiff_subset di)
    refine ⟨H, sdiff_subset, (missing_iff sub).mp (by rw [restore]; exact fun ⟨p,h,c⟩ => absent p h c), ?_⟩
    refine (card_le_card ?_).trans size
    intro v hv
    obtain ⟨h,d⟩ := mem_inter.mp hv
    by_contra out
    exact (mem_sdiff.mp h).2 (mem_sdiff.mpr ⟨d,out⟩)
  · rintro ⟨H, _, hit, cost⟩ good
    obtain ⟨p, member, live⟩ := good (H ∩ D) inter_subset_right cost
    obtain ⟨v, used, lost⟩ := hit p member
    obtain ⟨d, survives⟩ := mem_sdiff.mp (live used)
    exact survives (mem_inter.mpr ⟨lost, d⟩)

/-- Fill outside H first. If that is insufficient, extend the placement
to exactly the requested size. The two inequalities are jointly exact. -/
theorem fill_iff (si : S ⊆ I) (hi : H ⊆ I) (hm : S.card + m ≤ I.card) :
    (∃ D, S ⊆ D ∧ D ⊆ I ∧ S.card + m ≤ D.card ∧ (H ∩ D).card ≤ t) ↔
      (H ∩ S).card ≤ t ∧ S.card + m + H.card ≤ I.card + t := by
  constructor
  · rintro ⟨D, sd, di, hd, budget⟩
    have count := card_union_add_card_inter H D
    have room := card_le_card (union_subset hi di)
    exact ⟨(card_le_card (inter_subset_inter_left sd)).trans budget, by omega⟩
  · rintro ⟨budget, room⟩
    let A := S ∪ (I \ H)
    have sa : S ⊆ A := subset_union_left
    have ai : A ⊆ I := union_subset si sdiff_subset
    by_cases big : S.card + m ≤ A.card
    · refine ⟨A,sa,ai,big,(card_le_card ?_).trans budget⟩
      intro x hx
      obtain ⟨h, a⟩ := mem_inter.mp hx
      exact mem_inter.mpr ⟨h,(mem_union.mp a).resolve_right
        (fun out => (mem_sdiff.mp out).2 h)⟩
    · obtain ⟨D, ad, di, size⟩ :=
        exists_subsuperset_card_eq ai (Nat.le_of_not_ge big) hm
      refine ⟨D,Subset.trans sa ad,di,size.ge,?_⟩
      have cover : H ∪ D = I := by
        refine Subset.antisymm (union_subset hi di) (fun x hx => ?_)
        by_cases h : x ∈ H
        · exact mem_union_left D h
        exact mem_union_right H (ad (mem_union_right S (mem_sdiff.mpr ⟨hx,h⟩)))
      have count := card_union_add_card_inter H D
      rw [cover] at count
      omega

/-- Sharp placement criterion for a partially observed signer set.
The premise rules out a vacuous guarantee from an impossible count. -/
theorem guaranteed_iff (si : S ⊆ I) (sub : ∀ p ∈ F, p ⊆ I) (hm : S.card + m ≤ I.card) :
    Guaranteed I S m t F ↔
      ∀ H ⊆ I, Cuts F H → (H ∩ S).card ≤ t → I.card + t < S.card + m + H.card := by
  constructor
  · intro all H hi hit known
    by_contra! room
    obtain ⟨D,sd,di,size,budget⟩ := (fill_iff si hi hm).mpr ⟨known,room⟩
    exact (outage_iff sub di).mpr ⟨H,hi,hit,budget⟩ (all D sd di size)
  · intro test D sd di size
    by_contra fail
    obtain ⟨H,hi,hit,budget⟩ := (outage_iff sub di).mp fail
    obtain ⟨known,room⟩ := (fill_iff si hi hm).mp ⟨D,sd,di,size,budget⟩
    exact (test H hi hit known).not_ge room

/-- Branch on a signer from an uncovered candidate, consuming one unit of
the total budget and possibly one unit of the known-signer budget. -/
def branches (S : Finset V) (p : List V) (rest : List (List V)) :=
  (p.map fun v => (if v ∈ S then 1 else 0, rest.filter fun q => decide (v ∉ q))).eraseDups

/-- Signers consuming the same budget and removing exactly the same
paths induce just one recursive call, even on long disjoint paths. -/
def hit (S : Finset V) : ℕ → ℕ → List (List V) → Bool
  | _, _, [] => true
  | 0, _, _ :: _ => false
  | k + 1, t, p :: rest => (branches S p rest).any fun b =>
    decide (b.1 ≤ t) && hit S k (t - b.1) b.2

theorem hit_iff :
    hit S k t ps = true ↔
      ∃ H : Finset V, H.card ≤ k ∧ (H ∩ S).card ≤ t ∧ Cuts (family ps) H := by
  simp only [cuts_family_iff]
  induction k generalizing ps t with
  | zero => cases ps <;> simp [hit]
  | succ k ih =>
    cases ps with
    | nil => exact ⟨fun _ => ⟨∅, by simp⟩,fun _ => rfl⟩
    | cons p rest =>
      rw [hit,List.any_eq_true]
      simp only [branches,List.mem_eraseDups,List.mem_map,Bool.and_eq_true,decide_eq_true_eq]
      constructor
      · rintro ⟨_,⟨v,hv,rfl⟩,cost,ok⟩
        obtain ⟨H,small,budget,hits⟩ := ih.mp ok
        refine ⟨insert v H,(card_insert_le ..).trans (Nat.succ_le_succ small),?_,?_⟩
        · by_cases h : v ∈ S
          · have sub : insert v H ∩ S ⊆ insert v (H ∩ S) := by
              intro x hx
              simp only [mem_inter,mem_insert] at *
              tauto
            have := (card_le_card sub).trans (card_insert_le ..)
            simp only [ite_eq_left h] at cost budget
            omega
          · have sub : insert v H ∩ S ⊆ H ∩ S := by
              intro x hx
              obtain ⟨a,b⟩ := mem_inter.mp hx
              exact mem_inter.mpr ⟨(mem_insert.mp a).resolve_left (fun eq => h (eq ▸ b)),b⟩
            exact (card_le_card sub).trans (budget.trans (Nat.sub_le ..))
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | inRest
          · exact ⟨v,hv,mem_insert_self ..⟩
          by_cases used : v ∈ q
          · exact ⟨v,used,mem_insert_self ..⟩
          obtain ⟨x,hx,mem⟩ := hits q (List.mem_filter.mpr ⟨inRest,decide_eq_true used⟩)
          exact ⟨x,hx,mem_insert_of_mem mem⟩
      · rintro ⟨H,small,budget,hits⟩
        obtain ⟨v,hv,mem⟩ := hits p List.mem_cons_self
        have spare : (if v ∈ S then 1 else 0) ≤ t ∧
            (H.erase v ∩ S).card ≤ t - (if v ∈ S then 1 else 0) := by
          by_cases h : v ∈ S
          · have live := mem_inter.mpr (show v ∈ H ∧ v ∈ S from ⟨mem,h⟩)
            have eq : H.erase v ∩ S = (H ∩ S).erase v := by
              ext x
              simp only [mem_inter,mem_erase,and_assoc]
            rw [eq,card_erase_of_mem live,ite_eq_left h]
            have := card_pos.mpr (show (H ∩ S).Nonempty from ⟨v,live⟩)
            omega
          · rw [ite_eq_right h,Nat.sub_zero]
            exact ⟨Nat.zero_le _,(card_le_card (inter_subset_inter_right (erase_subset ..))).trans budget⟩
        refine ⟨_,⟨v,hv,rfl⟩,spare.1,ih.mpr ⟨H.erase v,?_,spare.2,?_⟩⟩
        · rw [card_erase_of_mem mem]; omega
        · intro q hq
          obtain ⟨inRest,unused⟩ := List.mem_filter.mp hq
          obtain ⟨x,hx,xh⟩ := hits q (List.mem_cons_of_mem _ inRest)
          exact ⟨x,hx,mem_erase.mpr ⟨fun eq => of_decide_eq_true unused (eq ▸ hx),xh⟩⟩

/-- The executable test uses only eligible paths. A hit outside the
eligible set can always be dropped. -/
theorem safe_iff (si : S ⊆ I) (hm : S.card + m ≤ I.card)
    (sub : ∀ p ∈ family ps, p ⊆ I) :
    hit S (I.card + t - (S.card + m)) t ps = false ↔ Guaranteed I S m t (family ps) := by
  rw [Bool.eq_false_iff,Ne,hit_iff,guaranteed_iff si sub hm]
  constructor
  · intro safe H _ hit known
    by_contra! small
    exact safe ⟨H,by omega,known,hit⟩
  · rintro all ⟨H,small,budget,cuts⟩
    have cut : Cuts (family ps) (H ∩ I) := by
      intro p hp
      obtain ⟨v,hv,mem⟩ := cuts p hp
      exact ⟨v,hv,mem_inter.mpr ⟨mem,sub p hp hv⟩⟩
    have limited : ((H ∩ I) ∩ S).card ≤ t :=
      (card_le_card (inter_subset_inter_right inter_subset_left)).trans budget
    have bound := all _ inter_subset_right cut limited
    have : (H ∩ I).card ≤ H.card := card_le_card inter_subset_left
    omega

/-- For any eligible deployment, removing paths that ask for an
ineligible signer preserves the outage obligation. -/
theorem eligible_iff (di : D ⊆ I) :
    Robust D t (Available (family (coveredPaths I ps))) ↔
      Robust D t (Available (family ps)) := by
  constructor
  · intro ok B hb size
    obtain ⟨p,hp,live⟩ := ok B hb size
    exact ⟨p,(covered_iff.mp hp).1,live⟩
  · intro ok B hb size
    obtain ⟨p,hp,live⟩ := ok B hb size
    exact ⟨p,covered_iff.mpr ⟨hp,Subset.trans live (Subset.trans sdiff_subset di)⟩,live⟩

/-- A single completion and a single failure affect all demands. -/
def All (I S : Finset V) (m t : ℕ) (ds : List (List (List V))) : Prop :=
  ∀ D, S ⊆ D → D ⊆ I → S.card + m ≤ D.card →
    Robust D t (fun live => ∀ G ∈ ds.map family, Available G live)

theorem families_iff :
    All I S m t ds ↔ ∀ ps ∈ ds, Guaranteed I S m t (family (coveredPaths I ps)) := by
  constructor
  · intro all ps mem D sd di size
    apply (eligible_iff di).mpr
    exact fun B hb small => all D sd di size B hb small _ (List.mem_map.mpr ⟨ps,mem,rfl⟩)
  · intro each D sd di size B hb small F hF
    obtain ⟨ps,mem,rfl⟩ := List.mem_map.mp hF
    exact (eligible_iff di).mp (each ps mem D sd di size) B hb small

def enough (I S : Finset V) (t : ℕ) (ds : List (List (List V))) (m : ℕ) : Bool :=
  (ds.map (coveredPaths I)).all fun ps =>
    !hit S (I.card + t - (S.card + m)) t ps

theorem enough_iff (si : S ⊆ I) (hm : S.card + m ≤ I.card) :
    enough I S t ds m = true ↔ All I S m t ds := by
  rw [enough,List.all_eq_true,List.forall_mem_map,families_iff]
  apply forall_congr'
  intro ps
  apply forall_congr'
  intro _
  simp only [Bool.not_eq_true']
  exact safe_iff si hm (fun _ p => (covered_iff.mp p).2)

theorem mono {n : ℕ} (le : m ≤ n) (ok : All I S m t ds) : All I S n t ds :=
  fun D sd di size => ok D sd di ((Nat.add_le_add_left le _).trans size)


/-- Binary search over the count, never over subsets of the whole
population. The upper endpoint is checked before the first call. -/
def first (f : ℕ → Bool) (lo hi : ℕ) : ℕ :=
  if lo < hi then
    let mid := (lo + hi) / 2
    if f mid then first f lo mid else first f (mid + 1) hi
  else lo
termination_by hi - lo
decreasing_by all_goals omega

theorem first_spec {f : ℕ → Bool} {lo hi : ℕ}
    (ord : lo ≤ hi) (top : f hi = true)
    (inc : ∀ a b, a ≤ b → b ≤ hi → f a = true → f b = true) :
    lo ≤ first f lo hi ∧ first f lo hi ≤ hi ∧ f (first f lo hi) = true ∧
      ∀ n, lo ≤ n → f n = true → first f lo hi ≤ n := by
  rw [first]
  split
  · next h =>
      let mid := (lo + hi) / 2
      have l : lo ≤ mid := by unfold mid; omega
      have r : mid < hi := by unfold mid; omega
      dsimp only
      split
      · next ok =>
          obtain ⟨a,b,c,d⟩ := first_spec l ok
            (fun i j ij jmid => inc i j ij (jmid.trans r.le))
          exact ⟨a,b.trans r.le,c,d⟩
      · next no =>
          obtain ⟨a,b,c,d⟩ := first_spec (show mid+1 ≤ hi from r) top inc
          refine ⟨l.trans ((Nat.le_succ _).trans a),b,c,fun n _ hn => d n ?_ hn⟩
          exact Nat.succ_le_of_lt (lt_of_not_ge (fun le => no (inc n mid le r.le hn)))
  · next h =>
      obtain rfl := Nat.le_antisymm ord (Nat.le_of_not_gt h)
      exact ⟨le_rfl,le_rfl,top,fun _ le _ => le⟩
termination_by hi - lo
decreasing_by all_goals omega

/-- The minimum number of additional signers that suffices whatever
their identities. None means that even all eligible signers fail. -/
def minimumExtra (I S : Finset V) (t : ℕ) (ds : List (List (List V))) : Option ℕ :=
  let cap := I.card - S.card
  let test := enough I S t ds
  if test cap then some (first test 0 cap) else none

theorem minimumExtra_iff (si : S ⊆ I) (hm : S.card + m ≤ I.card) :
    (∃ q, minimumExtra I S t ds = some q ∧ q ≤ m) ↔ All I S m t ds := by
  have valid := card_le_card si
  let cap := I.card - S.card
  have hc : S.card + cap ≤ I.card := by unfold cap; omega
  have inc : ∀ a b, a ≤ b → b ≤ cap →
      enough I S t ds a = true → enough I S t ds b = true := by
    intro a b ab bc ea
    exact (enough_iff si (by omega)).mpr (mono ab ((enough_iff si (by omega)).mp ea))
  unfold minimumExtra
  dsimp only
  split
  · next top =>
      obtain ⟨_,bound,ok,minimal⟩ := first_spec (Nat.zero_le cap) top inc
      constructor
      · rintro ⟨q,eq,small⟩
        cases eq
        exact mono small ((enough_iff si (by omega)).mp ok)
      · exact fun goal => ⟨_,rfl,minimal m (Nat.zero_le _) ((enough_iff si hm).mpr goal)⟩
  · next fail =>
      constructor
      · rintro ⟨q,eq,_⟩
        cases eq
      · intro goal
        exact (fail ((enough_iff si hc).mpr
          (mono (show m ≤ cap by unfold cap; omega) goal))).elim

theorem none_iff (si : S ⊆ I) :
    minimumExtra I S t ds = none ↔ meetsAll I t ds = false := by
  have valid := card_le_card si
  let cap := I.card - S.card
  have hc : S.card + cap = I.card := by unfold cap; omega
  have all : All I S cap t ds ↔ meetsAll I t ds = true := by
    rw [meetsAll_iff]
    constructor
    · exact fun h => h I si Subset.rfl hc.le
    · intro good D _ di size
      obtain rfl := eq_of_subset_of_card_le di (hc.ge.trans size)
      exact good
  have check : enough I S t ds cap = meetsAll I t ds :=
    Bool.eq_iff_iff.mpr ((enough_iff si hc.le).trans all)
  change (if enough I S t ds cap then some _ else none) = none ↔ _
  rw [check]
  cases meetsAll I t ds <;> simp

/-- The returned threshold itself is feasible and works. Thus the
comparison in minimumExtra_iff cannot be vacuous for an out-of-range q. -/
theorem minimumExtra_spec {q : ℕ} (si : S ⊆ I)
    (found : minimumExtra I S t ds = some q) :
    S.card + q ≤ I.card ∧ All I S q t ds ∧
      ∀ m, m < q → ¬All I S m t ds := by
  have valid := card_le_card si
  have feasible : S.card + q ≤ I.card := by
    unfold minimumExtra at found
    dsimp only at found
    split at found
    · next top =>
        cases found
        have inc : ∀ a b, a ≤ b → b ≤ I.card - S.card →
            enough I S t ds a = true → enough I S t ds b = true := by
          intro a b ab bc ea
          exact (enough_iff si (by omega)).mpr (mono ab ((enough_iff si (by omega)).mp ea))
        have bound := (first_spec (Nat.zero_le _) top inc).2.1
        omega
    · cases found
  refine ⟨feasible,(minimumExtra_iff si feasible).mp ⟨q,found,le_rfl⟩,?_⟩
  intro n lt smaller
  obtain ⟨r,eq,le⟩ := (minimumExtra_iff si (show S.card + n ≤ I.card by omega)).mpr smaller
  rw [found,Option.some.injEq] at eq
  omega

/-- Only additional IDs that occur in some path can help a coordinator.
The pool need not include the rest of a large population. -/
def relevant (I S : Finset V) (ds : List (List (List V))) : Finset V :=
  (ds.flatten.flatten.toFinset ∩ I) \ S

def choices (I S : Finset V) (t : ℕ) (ds : List (List (List V))) : Finset (Finset V) :=
  (relevant I S ds).powerset.filter fun X => meetsAll (S ∪ X) t ds

/-- Existing signers cannot be moved. A coordinator may choose additional
signers once, before any failures. No assumption of disjoint paths. -/
def Chosen (I S : Finset V) (m t : ℕ) (ds : List (List (List V))) : Prop :=
  ∃ D, S ⊆ D ∧ D ⊆ I ∧ D.card ≤ S.card + m ∧
    Robust D t (fun live => ∀ G ∈ ds.map family, Available G live)

theorem choices_iff (si : S ⊆ I) :
    (∃ X ∈ choices I S t ds, X.card ≤ m) ↔ Chosen I S m t ds := by
  constructor
  · rintro ⟨X,hX,cost⟩
    obtain ⟨sub,works⟩ := mem_filter.mp hX
    have xi : X ⊆ I := fun _ h => (mem_inter.mp
      (mem_sdiff.mp (mem_powerset.mp sub h)).1).2
    exact ⟨S ∪ X,subset_union_left,union_subset si xi,
      (card_union_le ..).trans (Nat.add_le_add_left cost _),meetsAll_iff.mp works⟩
  · rintro ⟨D,sd,di,cost,works⟩
    let X := (D \ S) ∩ relevant I S ds
    have dx : S ∪ X ⊆ D := union_subset sd
      (Subset.trans inter_subset_left sdiff_subset)
    have small : X.card ≤ m := by
      have le : X.card ≤ (D \ S).card := card_le_card inter_subset_left
      rw [card_sdiff_of_subset sd] at le
      omega
    refine ⟨X,mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,meetsAll_iff.mpr ?_⟩,small⟩
    intro B hb size G hg
    obtain ⟨p,hp,live⟩ := works B (Subset.trans hb dx) size G hg
    refine ⟨p,hp,fun v hv => ?_⟩
    obtain ⟨d,ok⟩ := mem_sdiff.mp (live hv)
    refine mem_sdiff.mpr ⟨?_,ok⟩
    by_cases prior : v ∈ S
    · exact mem_union_left X prior
    obtain ⟨ps,hps,rfl⟩ := List.mem_map.mp hg
    obtain ⟨path,member,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    have occurs : v ∈ ds.flatten.flatten.toFinset :=
      List.mem_toFinset.mpr (List.mem_flatten.mpr
        ⟨path,List.mem_flatten.mpr ⟨ps,hps,member⟩,List.mem_toFinset.mp hv⟩)
    exact mem_union_right S (mem_inter.mpr ⟨mem_sdiff.mpr ⟨d,prior⟩,
      mem_sdiff.mpr ⟨mem_inter.mpr ⟨occurs,di d⟩,prior⟩⟩)

/-- Exact targeted count. Its cost can be exponential in the number of
relevant unknown IDs. The caller can limit the size of this search. -/
def minimumChosen (I S : Finset V) (t : ℕ) (ds : List (List (List V))) : Option ℕ :=
  let C := choices I S t ds
  if h : C.Nonempty then some ((C.image Finset.card).min' (h.image _)) else none

theorem minimumChosen_iff (si : S ⊆ I) :
    (∃ q, minimumChosen I S t ds = some q ∧ q ≤ m) ↔ Chosen I S m t ds := by
  rw [← choices_iff si]
  unfold minimumChosen
  dsimp only
  split
  · next h =>
      constructor
      · rintro ⟨q,eq,le⟩
        cases eq
        obtain ⟨X,member,cost⟩ := mem_image.mp (min'_mem _ (h.image Finset.card))
        exact ⟨X,member,cost.trans_le le⟩
      · rintro ⟨X,member,le⟩
        exact ⟨_,rfl,(min'_le _ _ (mem_image.mpr ⟨X,member,rfl⟩)).trans le⟩
  · next empty =>
      constructor
      · rintro ⟨q,eq,_⟩
        cases eq
      · rintro ⟨X,member,_⟩
        exact (empty ⟨X,member⟩).elim

theorem chosen_of_all (si : S ⊆ I) (hm : S.card + m ≤ I.card)
    (ok : All I S m t ds) : Chosen I S m t ds := by
  obtain ⟨D,sd,di,size⟩ := exists_subsuperset_card_eq si (Nat.le_add_right ..) hm
  exact ⟨D,sd,di,size.le,ok D sd di size.ge⟩

/-- Counting exactly m or at least m gives the same universal test.
The known identities are retained when thinning a larger placement. -/
theorem exact_iff :
    All I S m t ds ↔
      ∀ D, S ⊆ D → D ⊆ I → S.card + m = D.card →
        Robust D t (fun live => ∀ G ∈ ds.map family, Available G live) := by
  constructor
  · exact fun all D sd di eq => all D sd di eq.le
  · intro exactSize D sd di size
    obtain ⟨A,sa,ad,e⟩ := exists_subsuperset_card_eq sd (Nat.le_add_right ..) size
    exact meetsAll_iff.mp (meetsAll_mono ad
      (meetsAll_iff.mpr (exactSize A sa (Subset.trans ad di) e.symm)))

theorem zero_iff (si : S ⊆ I) :
    minimumExtra I S t ds = some 0 ↔ meetsAll S t ds = true := by
  have feasible : S.card + 0 ≤ I.card := by simpa using card_le_card si
  rw [← show (∃ q, minimumExtra I S t ds = some q ∧ q ≤ 0) ↔
      minimumExtra I S t ds = some 0 by simp,minimumExtra_iff si feasible]
  constructor
  · exact fun ok => meetsAll_iff.mpr (ok S Subset.rfl si (by simp))
  · exact fun ok D sd _ _ => meetsAll_iff.mp (meetsAll_mono sd ok)

theorem chosen_zero_iff (si : S ⊆ I) :
    minimumChosen I S t ds = some 0 ↔ meetsAll S t ds = true := by
  rw [← show (∃ q, minimumChosen I S t ds = some q ∧ q ≤ 0) ↔
      minimumChosen I S t ds = some 0 by simp,minimumChosen_iff si,meetsAll_iff]
  constructor
  · rintro ⟨D,sd,_,size,ok⟩
    obtain rfl := eq_of_subset_of_card_le sd (by simpa using size)
    exact ok
  · exact fun ok => ⟨S,Subset.rfl,si,by simp,ok⟩

theorem chosen_none_iff (si : S ⊆ I) :
    minimumChosen I S t ds = none ↔ meetsAll I t ds = false := by
  constructor
  · intro none
    by_contra! ok
    have chosen : Chosen I S I.card t ds :=
      ⟨I,si,Subset.rfl,Nat.le_add_left ..,meetsAll_iff.mp (by simpa using ok)⟩
    obtain ⟨_,someQ,_⟩ := (minimumChosen_iff si).mpr chosen
    rw [none] at someQ
    cases someQ
  · intro bad
    cases h : minimumChosen I S t ds with
    | none => rfl
    | some q =>
      obtain ⟨D,_,di,_,ok⟩ := (minimumChosen_iff si).mp ⟨q,h,le_rfl⟩
      have := meetsAll_mono di (meetsAll_iff.mpr ok)
      simp [bad] at this

/-- A six-ID example. Both initial observations cover only the singleton
candidate. An operator choosing one new signer succeeds in either case.
With unknown IDs, however, the sharp additional counts are three and four. -/
theorem six :
    let pool : Finset ℕ := {1,2,3,4,5,6}
    let requests := [[[1,2],[1,3],[4]]]
    minimumChosen pool {1,4} 1 requests = some 1 ∧
    minimumChosen pool {2,4} 1 requests = some 1 ∧
    minimumExtra pool {1,4} 1 requests = some 3 ∧
    minimumExtra pool {2,4} 1 requests = some 4 := by
  decide +kernel

end NetworkPQC.Adoption.KnownSigners
