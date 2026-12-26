import NetworkPQC.Examples.Adoption
import NetworkPQC.DNSSEC.Main
import NetworkPQC.TLS.Main
import NetworkPQC.QUIC.Main
import NetworkPQC.IKEv2.Main

/-!
Reproduce the synthetic comparisons in docs/architectures.md.
Run from the repository root with
lake env lean --run examples/Protocols.lean
-/

open NetworkPQC

private def comparison (label : String) (actual expected : List Bool) : IO Unit := do
  unless actual == expected do
    throw (IO.userError s!"{label}　期待値 {expected}　計算値 {actual}")
  let statuses := actual.map fun x => if x then "成立" else "不成立"
  IO.println (label ++ "　" ++ String.intercalate " / " statuses)

open NetworkPQC.Examples.Adoption in
private def bgp : IO Unit := do
  let cases := [covered,missing,optional]
  comparison "BGPsec　配置1・2・3の対象ASで全接続がPQC必須"
    (cases.map fun w => decide (64498 ∈ w.required)) [true,true,false]
  comparison "BGPsec　同じ3配置で候補の署名者がそろう"
    (cases.map fun w => workload.delivered w.signers) [true,false,true]

open NetworkPQC.DNSSEC NetworkPQC.DNSSEC.Examples in
private def dns : IO Unit := do
  comparison "DNSSEC　中間ゾーンで署名 / 別のゾーンで署名"
    ([1,4].map fun id =>
      (Deployment.replay node (validator 10) (survey id).signers).evidence query (answer 42) .pq)
    [true,false]
  comparison "DNSSEC　拡大後の応答を取得可能。TCP再試行なし / 4096バイトまで可"
    ([0,4096].map fun bytes => Transport.complete (traffic bytes) true) [false,true]

open NetworkPQC.TLS NetworkPQC.TLS.Examples in
private def tls : IO Unit := do
  comparison "TLS 1.3　厳格な受理方針で従来方式を優先 / 両条件を満たす候補を優先"
    ([[classic,complete],[complete,classic]].map fun order => (ready.run strict order).isSome)
    [false,true]
  comparison "TLS 1.3　従来の発行者署名が残る試行で鍵交換 / PQ署名検証 / 認証経路全体"
    [partialAuth.used .key,partialAuth.checkedPQ,partialAuth.used .auth] [true,true,false]

open NetworkPQC.QUIC in
private def quic : IO Unit := do
  let sizes := [1200,1200,1200,220]
  comparison "QUIC　3820バイトの応答。受信1200 / 1273 / 1274バイト"
    ([1200,1273,1274].map fun n => check start (flight n sizes)) [false,false,true]
  let missing := extra ⟨1200,0,false⟩ sizes.sum
  unless missing == 74 do throw (IO.userError "QUIC　追加受信量が期待値と異なります。")
  IO.println s!"QUIC　受信1200バイトから必要な追加受信量は最小{missing}バイト"

open NetworkPQC.IKEv2 NetworkPQC.IKEv2.Examples in
private def ike : IO Unit := do
  comparison "IKEv2　追加のPQC鍵交換とPQC認証が必須。2往復 / 3往復 / 3往復で認証のみ従来方式"
    ([(2,true),(3,true),(3,false)].map fun (budget,strong) =>
      !(plans capable capable optional strict pq strong budget).isEmpty)
    [false,true,false]
  comparison "IKEv2　追加交換2段のうち1段だけ完了 / 2段とも完了"
    [test [one],test [one,two]] [false,true]

def main : IO Unit := do
  IO.println "5プロトコルの合成例。各行は記載の順で条件の成否を示します。"
  bgp
  dns
  tls
  quic
  ike
