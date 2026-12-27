import NetworkPQC.Examples.Adoption
import NetworkPQC.DNSSEC.Main
import NetworkPQC.TLS.Main
import NetworkPQC.QUIC.Main
import NetworkPQC.IKEv2.Main
import NetworkPQC.BGP.Sessions.Main
import NetworkPQC.Examples.Transit
import NetworkPQC.TLS.Resumption.Main
import NetworkPQC.SSH.Main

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

open NetworkPQC.BGP.Sessions NetworkPQC.BGP.Sessions.Examples in
private def sessions : IO Unit := do
  comparison "BGPsec　同じ必須率でIPv4 / IPv6の旧要件を残し、IPv4広告の従来署名を廃止"
    ([first,second].map (fun b => b.recheck measured [retire request] 0)) [false,true]
  let changes := [0,1,2].map fun t => (plan t).map Finset.card
  unless changes == [some 2,some 3,none] do throw (IO.userError "BGPsec　接続変更件数の不一致")
  IO.println "BGPsec　署名停止を0 / 1 / 2か所許すときの最小方針変更数　2 / 3 / 達成不能"
  let widths := NetworkPQC.Examples.Waves.compare
  unless widths == [3,2,1] do throw (IO.userError "BGPsec　最小同時切替台数の不一致")
  IO.println s!"BGPsec　5 ASで先頭から0 / 1 / 2接続を拡張した場合の最小同時切替台数　{widths}"
  let span := NetworkPQC.Examples.Transit.timing
  unless span.width == 6 do throw (IO.userError "BGPsec　送信時刻の区間幅が不一致")
  IO.println s!"BGPsec　切替10〜13、遅延1〜4で併記または保留が必要な送信区間　[{span.start}, {span.stop})"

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
  comparison "TLS 1.3再開　起点の両保証 / 新たなハイブリッド鍵交換 / 両条件"
    (Resumption.Examples.compare keyOnly (.share .hybrid)) [false,true,false]
  let counts := [[1,1,1],[1,2,1]].map Resumption.Examples.processed
  unless counts == [1,2] do throw (IO.userError "TLS 1.3　早期データの受理回数の不一致")
  IO.println s!"TLS 1.3　同じ早期データの受理回数。記録の共有範囲が1 / 2ゾーン　{counts}"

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

open NetworkPQC.SSH NetworkPQC.SSH.Examples in
private def ssh : IO Unit := do
  let n := (Fleet.pairs clients servers clientOffer serverOffer).card
  let m := Fleet.cost clients servers clientOffer serverOffer
  unless n == 11 && m == 3 do throw (IO.userError "SSH　対応数の不一致")
  IO.println s!"SSH　PQC方式が一致する組は{n}/16。全組を満たす最小追加対応は{m}台"
  let plans := [0,1,2].map (Links.checkedReserve clientOffer serverOffer requests)
  unless plans == [.selected {0},.selected {0,5,6},.impossible] do
    throw (IO.userError "SSH　巻き戻し耐性の不一致")
  unless Links.checkedReserve (fun _ => noComposite) serverOffer [(0,4)] 0 == .ineligible do
    throw (IO.userError "SSH　対象外の構成を受理")
  IO.println "SSH　指定3接続で0 / 1 / 2台の巻き戻しを許す場合の最小追加対応　1 / 3 / 達成不能"

def main : IO Unit := do
  IO.println "6プロトコルの合成例。各行は記載の順で条件の成否を示します。"
  bgp
  sessions
  dns
  tls
  quic
  ike
  ssh
