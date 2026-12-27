module

public import NetworkPQC.TLS.Algorithms.Wire

@[expose] public section

/-!
# Distinguishing TLS signature schemes before erasing to security lanes

Consider an already chosen full-handshake candidate. As in TLS.Client,
the client checks the algorithms of all certificates on the selected
validation path. If signature_algorithms_cert is omitted, the
signature_algorithms list applies to the issuer signatures as well.
-/

namespace NetworkPQC.TLS.Algorithms

structure Offer where
  groups : List Group
  shares : List Group
  signatures : List Scheme
  certSignatures : Option (List Scheme)
  retryBudget : Bool
  deriving DecidableEq, Repr

namespace Offer

variable (o : Offer) (c : Chain) (g : Group)

def client : Client :=
  ⟨o.groups,o.shares,o.signatures.map Scheme.lane,
    o.certSignatures.map (List.map Scheme.lane),o.retryBudget⟩

def issuers := o.certSignatures.getD o.signatures

def schemes :=
  decide (c.leaf.scheme ∈ o.signatures) && c.signers.all (fun s => decide (s ∈ o.issuers))

theorem schemes_iff :
    o.schemes c = true ↔
      c.leaf.scheme ∈ o.signatures ∧ ∀ e ∈ c.wire, e.issuer ∈ o.issuers := by
  rw [schemes,← c.wire_issuers]
  simp

theorem projected_issuers :
    o.client.certSignatures.getD o.client.signatures = o.issuers.map Scheme.lane := by
  cases h : o.certSignatures <;> simp [client,issuers,h]

theorem compatible (exactSchemes : o.schemes c = true) :
    o.client.compatible (c.profile g) = true ↔ g ∈ o.groups := by
  simp only [schemes,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at exactSchemes
  rw [Client.compatible,o.projected_issuers]
  simp only [Chain.profile,Bool.and_eq_true,List.all_eq_true,
    List.forall_mem_map]
  exact ⟨fun h => of_decide_eq_true h.1.1,fun mem =>
    ⟨⟨decide_eq_true mem,decide_eq_true (List.mem_map_of_mem exactSchemes.1)⟩,
      fun _ hx => decide_eq_true (List.mem_map_of_mem (exactSchemes.2 _ hx))⟩⟩

/-- Budget counts the entire Certificate and CertificateVerify messages.
Any reservation for other handshake messages is external. -/
def attempt (p : Policy) (budget : ℕ) : Option Profile :=
  if o.schemes c && c.fits budget then o.client.run p [c.profile g] else none

theorem attempt_iff (p : Policy) (budget : ℕ) :
    o.attempt c g p budget = some (c.profile g) ↔
      o.schemes c = true ∧ c.Encodable ∧ c.authBytes ≤ budget ∧
        o.client.run p [c.profile g] = some (c.profile g) := by
  unfold attempt
  split
  · rename_i h
    rw [Bool.and_eq_true,Chain.fits_iff] at h
    simp [h.1,h.2.1,h.2.2]
  · rename_i h
    rw [Bool.and_eq_true,Chain.fits_iff] at h
    simp only [reduceCtorEq,false_iff]
    exact fun ok => h ⟨ok.1,ok.2.1,ok.2.2.1⟩

theorem strict_iff (budget : ℕ) :
    o.attempt c g strict budget = some (c.profile g) ↔
      o.schemes c = true ∧ c.Encodable ∧ c.authBytes ≤ budget ∧
        o.client.run optional [c.profile g] = some (c.profile g) ∧
        (c.profile g).Protected := by
  rw [attempt_iff,Client.strict_run_iff]

theorem loss_iff {before after : ℕ}
    (ok : o.attempt c g strict before = some (c.profile g)) :
    o.attempt c g strict after = none ↔ after < c.authBytes := by
  obtain ⟨valid,enc,_,run⟩ := (o.attempt_iff ..).mp ok
  have fits := c.valid_iff.mpr enc
  simp [attempt,Chain.fits,fits,valid,run]

/-- The coarse security lanes can be identical while the algorithm
identities, DER lengths and feasible message sizes change. -/
theorem replacement_loss_iff (next : Chain) {budget : ℕ}
    (ok : o.attempt c g strict budget = some (c.profile g))
    (same : next.profile g = c.profile g) :
    o.attempt next g strict budget = none ↔
      o.schemes next = false ∨ ¬next.Encodable ∨ budget < next.authBytes := by
  have run := ((o.attempt_iff ..).mp ok).2.2.2
  simp [attempt,Chain.fits,same,run,← next.valid_iff]
  cases o.schemes next <;> cases next.valid <;> simp

end Offer

end NetworkPQC.TLS.Algorithms
