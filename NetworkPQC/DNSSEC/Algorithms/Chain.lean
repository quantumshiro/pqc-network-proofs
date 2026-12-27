module

public import NetworkPQC.DNSSEC.Algorithms.Wire
public import NetworkPQC.DNSSEC.Main

@[expose] public section

/-!
# Minimum retry capacity across all demands and signer outages

For each delegated label, request the parent's signed DS and the child's
signed DNSKEY set. A fresh resolution ends with a positive answer. UDP
budgets may vary per reply. TCP capacity is the same bound on each retry.
Existing validators determine which candidates are authentic and the
existing site map supplies the signer dependencies.
-/

namespace NetworkPQC.DNSSEC.Algorithms

open PQC Transport Deployment Adoption Finset

/-- Actual lengths of names and unchanged records must come from the
trace. The root key is already authenticated in the delegation model. -/
structure Layout where
  ds : Zone → Delegation → Reply
  keys : Zone → Delegation → Reply
  answer : Query → Response → Reply

def largest {α : Type} (xs : List α) (f : α → Nat) :=
  (xs.map f).toFinset.sup id

theorem largest_le {α : Type} {xs : List α} {f : α → Nat} {m : Nat} :
    largest xs f ≤ m ↔ ∀ x ∈ xs, f x ≤ m := by
  simp [largest, Finset.sup_le_iff]

def leastCost {α : Type} (xs : List α) (f : α → Nat) :=
  xs.foldr (fun x prev => min (f x) prev) impossible

theorem leastCost_le {α : Type} {xs : List α} {f : α → Nat} {m : Nat}
    (valid : m ≤ ceiling) :
    leastCost xs f ≤ m ↔ ∃ x ∈ xs, f x ≤ m := by
  induction xs with
  | nil =>
    change impossible ≤ m ↔ _
    simpa [impossible] using Nat.lt_succ_of_le valid
  | cons x xs ih =>
    change min (f x) (leastCost xs f) ≤ m ↔ _
    simp [min_le_iff,ih]

/-- Only enumerate failure sets up to the requested cardinality. -/
def outages (signers : Finset Nat) (t : Nat) :=
  (range (min t signers.card + 1)).biUnion fun n => powersetCard n signers

theorem mem_outages {signers lost : Finset Nat} {t : Nat} :
    lost ∈ outages signers t ↔ lost ⊆ signers ∧ lost.card ≤ t := by
  simp only [outages,mem_biUnion,mem_range,mem_powersetCard]
  constructor
  · rintro ⟨k,h,sub,eq⟩
    exact ⟨sub,by omega⟩
  · rintro ⟨sub,size⟩
    exact ⟨_,Nat.lt_succ_of_le (le_min size (card_le_card sub)),sub,rfl⟩

namespace Layout

variable (l : Layout) (s : Sig) (tcp : Nat) (site : Site) (v : Validator)
  (p : Phase) (live : Finset Nat)

def steps : Zone → List Delegation → List Reply
  | _, [] => []
  | parent, d :: ds =>
    let child := d.label :: parent
    l.ds parent d :: l.keys child d :: steps child ds

def replies (q : Query) (r : Response) := l.steps [] r.steps ++ [l.answer q r]

theorem steps_length (z : Zone) (ds : List Delegation) :
    (l.steps z ds).length = 2 * ds.length := by
  induction ds generalizing z with
  | nil => rfl
  | cons _ _ ih =>
    simp only [steps,List.length_cons,ih]
    omega

theorem replies_length (q : Query) (r : Response) :
    (l.replies q r).length = 2 * r.steps.length + 1 := by
  simp [replies,steps_length]

def traffic (q : Query) (r : Response) : List Exchange :=
  (l.replies q r).map fun e => e.exchange s tcp

def requiredTCP (q : Query) (r : Response) :=
  largest (l.replies q r) fun e => e.requiredTCP s

/-- The trace reports at least the PQ keys in each signed key set and
at least one covering PQ signature. Restrict this result to paths with
an effective UDP budget of at most 1232 octets at the child apex. -/
structure CountsDNSKEY : Prop where
  published : ∀ z d, (d.keys.filter fun k => decide (k.lane = .pq)).length ≤
    (l.keys z d).keys
  signed : ∀ z d, 0 < (l.keys z d).signatures
  udp : ∀ z d, (l.keys z d).udp ≤ 1232

theorem delegation_needs_tcp {q : Query} {r : Response}
    (account : l.CountsDNSKEY) (delegated : q.apex ≠ [])
    (valid : v.evidence q r .pq = true) (got : complete (l.traffic s tcp q r) true = true) :
    1605 ≤ tcp := by
  obtain ⟨_,walk⟩ := Bool.and_eq_true _ _ |>.mp valid
  cases ds : r.steps with
  | nil =>
    rw [ds,Validator.walk,Bool.and_eq_true] at walk
    exact False.elim (delegated (of_decide_eq_true walk.1))
  | cons d tail =>
    rw [ds,Validator.walk,Bool.and_eq_true] at walk
    obtain ⟨_,_,_,has,checked,_⟩ := v.step_iff.mp walk.1
    have pk := (v.check_iff.mp checked).1
    have mem : (d.select .pq).ksk ∈ d.keys.filter (fun k => decide (k.lane = .pq)) :=
      List.mem_filter.mpr ⟨has,decide_eq_true pk⟩
    let x := l.keys [d.label] d
    have keys : 0 < x.keys :=
      lt_of_lt_of_le (List.length_pos_of_mem mem) (account.published _ _)
    have large := x.dnskey_lower s keys (account.signed _ _)
    have udp : x.udp ≤ 1232 := account.udp _ _
    have occurs : x ∈ l.replies q r := by simp [x,replies,ds,steps]
    have delivered := List.all_eq_true.mp got _ (List.mem_map.mpr ⟨x,occurs,rfl⟩)
    have fits := (x.exchange_fits s tcp).mp delivered
    unfold Reply.limit at fits
    omega

theorem complete_iff (q : Query) (r : Response) :
    complete (l.traffic s tcp q r) true = true ↔ l.requiredTCP s q r ≤ min ceiling tcp := by
  simp only [complete,traffic,List.all_eq_true,List.forall_mem_map,Reply.requiredTCP_iff,
    requiredTCP,largest_le]

theorem protocol_iff (q : Query) (r : Response) :
    (∃ t, complete (l.traffic s t q r) true = true) ↔
      ∀ e ∈ l.replies q r, e.total s ≤ ceiling := by
  constructor
  · rintro ⟨t,ok⟩ e mem
    have pass := List.all_eq_true.mp ok _ (List.mem_map.mpr ⟨e,mem,rfl⟩)
    exact ((e.exchange_fits s t).mp pass).trans (min_le_left ..)
  · intro fit
    refine ⟨ceiling,List.all_eq_true.mpr ?_⟩
    intro e he
    obtain ⟨x,mem,rfl⟩ := List.mem_map.mp he
    apply (x.exchange_fits ..).mpr
    exact le_min (fit x mem) ((fit x mem).trans (le_max_right ..))

/-- Charge the cheapest candidate meeting the current import policy
and replaying the PQ chain with the live signing sites. No candidate
means no finite protocol-conforming retry suffices. -/
def demandCost (d : Demand) :=
  leastCost d.candidates fun r =>
    if v.accepts p d.query r = true ∧ v.evidence d.query r .pq = true ∧
        sites site r ⊆ live then l.requiredTCP s d.query r else impossible

theorem demandCost_iff (d : Demand) :
    l.demandCost s site v p live d ≤ min ceiling tcp ↔
      CanServe site v live (usable v p (l.traffic s tcp) d) := by
  rw [demandCost,leastCost_le (min_le_left ..)]
  simp only [CanServe,usable,deliverable,List.mem_filter,replay_iff,complete_iff]
  apply exists_congr
  intro r
  have high : ¬impossible ≤ min ceiling tcp := by unfold impossible; omega
  split <;> simp_all only <;> tauto

theorem blocked_iff (d : Demand) :
    min ceiling tcp < l.demandCost s site v p live d ↔
      ∀ r ∈ d.candidates, v.accepts p d.query r = true → v.evidence d.query r .pq = true →
        sites site r ⊆ live → ∃ e ∈ l.replies d.query r, e.limit tcp < e.total s := by
  rw [← not_le,demandCost_iff]
  simp only [CanServe,usable,deliverable,List.mem_filter,replay_iff,complete,
    traffic,List.all_eq_true,List.forall_mem_map,Reply.exchange_fits]
  constructor
  · intro absent r mem accepted proof allowed
    by_contra! fits
    exact absent ⟨r,⟨⟨mem,fits⟩,accepted⟩,proof,allowed⟩
  · rintro blocked ⟨r,⟨⟨mem,fits⟩,accepted⟩,proof,allowed⟩
    obtain ⟨e,here,tooLarge⟩ := blocked r mem accepted proof allowed
    exact tooLarge.not_ge (fits e here)

/-- Choose the TCP capacity once. A different admissible response may
be used for each demand and each set of simultaneous signing failures. -/
def threshold (w : Survey Nat) (ds : List Demand) (t : Nat) :=
  (outages w.signers t).sup fun H =>
    largest ds (l.demandCost s site v p (w.signers \ H))

theorem service_iff (w : Survey Nat) (targets : Finset Nat) (ds : List Demand) (t : Nat) :
    Service site v w targets (ds.map (usable v p (l.traffic s tcp))) t ↔
      Secured w targets ∧ l.threshold s site v p w ds t ≤ min ceiling tcp := by
  simp only [Service,Threshold.Robust,List.forall_mem_map,threshold,Finset.sup_le_iff,
    mem_outages,largest_le,demandCost_iff,and_imp]

/-- With a working baseline and fixed eligibility, a size change breaks
service exactly when one allowed outage leaves a demand whose every
eligible response has at least one over-budget exchange. -/
theorem service_loss_iff (new : Sig) {w : Survey Nat} {targets : Finset Nat}
    {ds : List Demand} {t : Nat}
    (before : Service site v w targets (ds.map (usable v p (l.traffic s tcp))) t) :
    (¬Service site v w targets (ds.map (usable v p (l.traffic new tcp))) t) ↔
      ∃ H ⊆ w.signers, H.card ≤ t ∧ ∃ d ∈ ds, ∀ r ∈ d.candidates,
        v.accepts p d.query r = true → v.evidence d.query r .pq = true →
        sites site r ⊆ w.signers \ H →
        ∃ e ∈ l.replies d.query r, e.limit tcp < e.total new := by
  rw [service_iff,and_iff_right before.1]
  simp only [threshold,Finset.sup_le_iff,mem_outages,largest_le,and_imp]
  push Not
  simp only [blocked_iff]

/-- No placement of signers can compensate for a missing TCP retry
under these limits when the service includes a delegated lookup. -/
theorem service_needs_tcp {w : Survey Nat} {targets : Finset Nat}
    {ds : List Demand} {d : Demand} {t : Nat}
    (account : l.CountsDNSKEY) (member : d ∈ ds) (delegated : d.query.apex ≠ [])
    (ok : Service site v w targets (ds.map (usable v p (l.traffic s tcp))) t) :
    1605 ≤ tcp := by
  obtain ⟨r,selected,pass⟩ := ok.2 ∅ (empty_subset _) (by simp) _
    (List.mem_map.mpr ⟨d,member,rfl⟩)
  simp only [usable,deliverable,List.mem_filter] at selected
  exact l.delegation_needs_tcp s tcp v account delegated
    ((replay_iff ..).mp pass).1 selected.1.2

/-- A size-only counterfactual. Hold policy acceptance, signing sites,
candidate sets, transport limits and record counts fixed. -/
theorem smaller_preserves {u : Sig} {w : Survey Nat} {targets : Finset Nat}
    {ds : List Demand} {t : Nat}
    (small : s.pkBytes ≤ u.pkBytes ∧ s.bytes ≤ u.bytes)
    (ok : Service site v w targets (ds.map (usable v p (l.traffic u tcp))) t) :
    Service site v w targets (ds.map (usable v p (l.traffic s tcp))) t := by
  refine ⟨ok.1,?_⟩
  intro lost sub size candidate member
  obtain ⟨d,mem,rfl⟩ := List.mem_map.mp member
  obtain ⟨r,selected,pass⟩ := ok.2 lost sub size _ (List.mem_map.mpr ⟨d,mem,rfl⟩)
  simp only [CanServe,usable,deliverable,List.mem_filter] at selected ⊢
  refine ⟨r,⟨⟨selected.1.1,?_⟩,selected.2⟩,pass⟩
  apply List.all_eq_true.mpr
  intro e he
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
  have before := List.all_eq_true.mp selected.1.2 _ (List.mem_map.mpr ⟨x,hx,rfl⟩)
  exact (x.exchange_fits ..).mpr
    (le_trans ((Reply.all_le_iff s u).mpr small x) ((x.exchange_fits ..).mp before))

theorem minimum_iff (w : Survey Nat) (targets : Finset Nat) (ds : List Demand) (t : Nat)
    (guarded : Secured w targets) :
    (∃ tcp, Service site v w targets (ds.map (usable v p (l.traffic s tcp))) t) ↔
      l.threshold s site v p w ds t ≤ ceiling := by
  simp only [service_iff,guarded,true_and]
  exact ⟨fun ⟨_,h⟩ => h.trans (min_le_left ..),fun h => ⟨ceiling,by simpa using h⟩⟩

/-- At or above the threshold, the cache-first resolver has a result and
all possible results are authorized, under the original PQ assumptions. -/
theorem resolve {world : World} {w : Survey Nat} {targets failures : Finset Nat}
    {i t : Nat} {ds : List Demand} {d : Demand} (c : Cache.Snapshot)
    (sound : Sound v world .pq) (guarded : Secured w targets)
    (enough : l.threshold s site v p w ds t ≤ min ceiling tcp)
    (target : i ∈ targets) (policy : (i,p) ∈ w.policies)
    (loss : failures ⊆ w.signers) (size : failures.card ≤ t) (member : d ∈ ds) :
    let possible := Resolves site v p (l.traffic s tcp) (w.signers \ failures) c d
    (∃ data, possible data) ∧ ∀ data, possible data → world.authorized d.query data :=
  migration c sound ((l.service_iff s tcp site v p w targets ds t).mpr ⟨guarded,enough⟩)
    target policy loss size member

end Layout

end NetworkPQC.DNSSEC.Algorithms
