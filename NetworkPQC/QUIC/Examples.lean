import NetworkPQC.QUIC.Main
import LatticeCrypto.MLDSA.Params

/-! Synthetic UDP payloads, not serialized TLS or QUIC packets. -/

namespace NetworkPQC.QUIC.Examples

/-- Later receipts cannot retroactively justify an earlier transmission. -/
theorem final_total_insufficient :
    let es : List (Event Unit) :=
      [⟨(),.receive 1200⟩,⟨(),.transmit 3601⟩,⟨(),.receive 1200⟩]
    Safe (tally start es) ∧ check start es = false := by
  exact ⟨fun () => Or.inr (by decide), by decide⟩

/-- Validation on path A gives no allowance to a new path B. -/
def switched : List (Event Bool) :=
  [⟨false,.receive 1200⟩,⟨false,.validate⟩,⟨false,.transmit 5000⟩,
    ⟨true,.receive 1200⟩,⟨true,.transmit 3601⟩]

theorem new_path :
    check start switched = false ∧ extra fresh (demand false switched) = 0 ∧
      extra fresh (demand true switched) = 1 ∧
      check (prefund start fun p => if p then 1 else 0) switched = true := by decide

theorem retransmission :
    check start (flight 1200 [1200,1200]) = true ∧
    check start (flight 1200 [1200,1200,1200]) = true ∧
    check start (flight 1200 [1200,1200,1200,1]) = false := by decide

def client : TLS.Client := ⟨[.hybrid],[.hybrid],[.pq],none,false⟩
def profile : TLS.Profile := ⟨.hybrid,[.pq],.pq⟩

/-- A hypothetical fixed 1,400 bytes besides one raw signature. This
illustrates a size boundary, not a prediction of a certificate chain. -/
def payload : List Nat := [1200,1200,1200,220]

theorem protected_but_limited :
    payload.sum = 1400 + MLDSA.mldsa44.signatureBytes ∧
    client.run TLS.strict [profile] = some profile ∧
    offer client [profile] 1200 (fun _ => payload) = none ∧
    extra ⟨1200,0,false⟩ payload.sum = 74 ∧
    offer client [profile] 1273 (fun _ => payload) = none ∧
    offer client [profile] 1274 (fun _ => payload) = some profile ∧
    offer client [profile] 2400 (fun _ => payload) = some profile := by decide

end NetworkPQC.QUIC.Examples
