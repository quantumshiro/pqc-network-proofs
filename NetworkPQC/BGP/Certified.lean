import NetworkPQC.BGP.Waves
import NetworkPQC.Migration.Budget

/-!
# What a checked deployment guarantees at and after its checkpoint

The input is one collection of feeds, each with a fixed local trust
snapshot and recorded signing source. The adversary can present other
updates at any step. Unsafe acceptance after a receiver switches would
require fresh PQ verification evidence on an honest key. Availability is
asserted for the designated advertisements, never for arbitrary traffic.
-/

namespace NetworkPQC.BGP.Waves

open Migration Migration.Certificate Placement Finset

variable {PK S : Type} {fs : List (Feed PK S)} {world : World PK S}
  {U R F D : Finset ASN} {time : ASN → ℕ} {n m k : ℕ} {expose : Bool}

def Trusted (fs : List (Feed PK S)) (world : World PK S) : Prop :=
  Disciplined world .pq ∧
    ∀ f ∈ fs, Faithful world .pq (f.db .pq) ∧ Records world f.sign

def Preserved (fs : List (Feed PK S)) (world : World PK S) (D : Finset ASN) : Prop :=
  ∀ f ∈ fs, f.delivered D = true ∧ (f.session.receiver ∈ D →
    Safe world f.session (f.packet (f.send D)) ∧
    ∀ u, admit f.crypto (f.receive D) f.db f.session u = true →
      ¬Safe world f.session u → FreshAt world f.crypto f.db f.session u .pq)

theorem preserve (trust : Trusted fs world) (ends : endpoints (fs.map Feed.contract) = true)
    (accept : accepts (fs.map Feed.contract) D = true) : Preserved fs world D := by
  intro f mem
  have delivered := (delivered_feeds ends).mp accept f mem
  obtain ⟨faith,record⟩ := trust.2 f mem
  refine ⟨delivered, fun moved => ⟨Feed.after_safe moved faith trust.1 record delivered,?_⟩⟩
  intro u ok unsafeInput
  by_contra auth
  exact unsafeInput (Feed.moved_import moved faith trust.1 auth ok)

/-- The boundary is a completed prefix. 'expose' additionally requires
the invariant during all possible partial applications of each wave. -/
structure Rollout (fs : List (Feed PK S)) (world : World PK S) (U R F : Finset ASN)
    (m k : ℕ) (expose : Bool) (time : ASN → ℕ) (n : ℕ) : Prop where
  ends : ∀ f ∈ fs, f.passes .legacy = true ∧ f.passes .pqOnly = true
  peak : AtMost U time k
  targets : R ⊆ prior U time n
  frozen : Disjoint (prior U time n) F
  total : (prior U time n).card ≤ m
  committed : ∀ i, Preserved fs world (prior U time i)
  partials : expose = true → ∀ i, ∀ X ⊆ batch U time i,
    Preserved fs world (prior U time i ∪ X)

theorem Rollout.window (h : Rollout fs world U R F m k expose time n) :
    Window fs U time :=
  ⟨h.ends,fun i f mem => (h.committed i f mem).1⟩

/-- Any target with a designated incoming feed has a delivered,
provenance-checked reference packet after reaching the checkpoint.
Every alternative accepted at that feed satisfies the same provenance
guarantee in the absence of fresh verification evidence. -/
theorem Rollout.target_service (h : Rollout fs world U R F m k expose time n)
    {r i : ℕ} (target : r ∈ R) (incoming : ∃ f ∈ fs, f.session.receiver = r)
    (later : n ≤ i) :
    ∃ f ∈ fs, f.session.receiver = r ∧ f.delivered (prior U time i) = true ∧
      Safe world f.session (f.packet (f.send (prior U time i))) ∧
      ∀ u, ¬FreshAt world f.crypto f.db f.session u .pq →
        admit f.crypto (f.receive (prior U time i)) f.db f.session u = true →
          Safe world f.session u := by
  obtain ⟨f,mem,rfl⟩ := incoming
  obtain ⟨inside,lt⟩ := mem_filter.mp (h.targets target)
  obtain ⟨delivered,secured⟩ := h.committed i f mem
  obtain ⟨ref,arbitrary⟩ := secured (mem_filter.mpr ⟨inside,lt_of_lt_of_le lt later⟩)
  exact ⟨f,mem,rfl,delivered,ref,fun u authentic ok =>
    Classical.byContradiction fun bad => authentic (arbitrary u ok bad)⟩

variable {xs rs frozen : List ASN} {p : Proposal}

theorem checked_rollout (trust : Trusted fs world)
    (valid : verify xs rs (fs.map Feed.contract) p = true) (unique : xs.Nodup)
    (yes : allows xs frozen (fs.map Feed.contract) p m k expose = true) :
    Rollout fs world xs.toFinset rs.toFinset frozen.toFinset m k expose p.table.time p.boundary := by
  obtain ⟨scope,ru⟩ := verified_scope valid
  obtain ⟨atomic,peak,width,exactly,strictIff⟩ := Certificate.verified valid
  have ends := atomic.endpoints_ok scope
  obtain ⟨budget,partialCheck⟩ := (Bool.and_eq_true _ _).mp yes
  have cp := (Certificate.fits_iff valid unique).mp budget
  obtain ⟨_,maxWidth,frz,cap⟩ := (checkpoint_iff scope ru).mp cp
  have lim : p.width ≤ k := width.le.trans maxWidth
  refine ⟨endpoints_feeds.mp ends,fun i => (peak i).trans lim,?_,?_,?_,
    fun i => preserve trust ends (atomic i),?_⟩
  · rw [exactly]
    exact (required_spec scope.internal ru).1
  · rwa [exactly]
  · rwa [exactly]
  · intro on i X sub
    have all := strictIff.mp (by simpa [on] using partialCheck)
    exact preserve trust ends (all i X sub)

/-- Completeness concerns the existence of *any* schedule respecting
the peak, prefix and freeze budgets. The forward proof uses exactly
the assignment and boundary in the validated certificate. -/
theorem checked_rollout_iff (trust : Trusted fs world)
    (valid : verify xs rs (fs.map Feed.contract) p = true) (unique : xs.Nodup) :
    allows xs frozen (fs.map Feed.contract) p m k expose = true ↔
      ∃ time n, Rollout fs world xs.toFinset rs.toFinset frozen.toFinset m k expose time n := by
  constructor
  · exact fun yes => ⟨_,_,checked_rollout trust valid unique yes⟩
  · rintro ⟨time,n,h⟩
    cases expose with
    | false =>
      simp only [allows,Bool.not_false,Bool.true_or,Bool.and_true]
      exact (Certificate.fits_iff valid unique).mpr ⟨time,n,
        (window_iff (verified_scope valid).1).mp h.window,h.peak,h.targets,h.frozen,h.total⟩
    | true =>
      simp only [allows,Bool.not_true,Bool.false_or]
      refine (fits_interleaved_iff valid unique).mpr ⟨time,n,?_,h.peak,h.targets,h.frozen,h.total⟩
      intro i X sub
      exact (delivered_feeds (endpoints_feeds.mpr h.ends)).mpr
        fun f mem => (h.partials rfl i X sub f mem).1

end NetworkPQC.BGP.Waves
