# 他のネットワークへの拡張

このリポジトリでは、経路上の全員に署名を求める方式と、必要な数の承認を集める方式をモデル化しました。[BGPsec](../NetworkPQC/BGP)と[投票証明書の交差条件](../NetworkPQC/Threshold/Quorum.lean)が現在の検証対象です。以下のDNSSEC、TLS、QUIC、IKEv2の行は、文献から抽出した次の検証課題です。

## 方式ごとの違い

| 対象 | 保護する判断 | PQC移行時の懸念 | 新たに必要なモデル |
|---|---|---|---|
| BGPsec・RPKI | 受信ASでの経路採用 | 途中での署名欠落、旧方式だけでの受理、方式別の権限差、広告長 | [採用済み](model.md)。現在の実装は通常のeBGP、単一プレフィックスを対象とする |
| 投票型の承認 | 相反する証明書を許さない | 非対応IDが多い状態、移行前後の共通メンバー不足 | [台数と重なりを証明済み](thresholds.md)。重み付き投票、複数ビュー、実際の合意プロトコルには追加の規則が必要 |
| DNSSEC | 得られたレコード集合を検証済みとしてキャッシュする | 応答増大、切詰めや再試行、鍵切替とキャッシュの期限 | DS・DNSKEY・RRSIGの委任、TTL、署名有効期限、否定応答、UDPとTCPの再試行を結ぶ状態機械 |
| TLS 1.3 | セッション相手の認証と鍵確立 | 証明書と署名の増大、対応方式の合意、認証と鍵交換の移行時期の差 | 交渉とトランスクリプト、証明書選択、鍵導出と認証済み状態、再開時の方針 |
| QUIC | アドレス検証前後のハンドシェイク | 大きな証明書列を1回で送れない、追加往復、未検証アドレス宛の送信制約 | 各経路の受信・送信累積バイト、パケット損失、Retry、アドレス検証状態 |
| IKEv2/IPsec | 複数の交換後に確立したセキュリティ関連付け | 追加の鍵交換が完了する前に利用開始する、片側だけが方式変更を認識する | IKE_INTERMEDIATEとIKE_AUTHの順序、追加鍵交換の合意、鍵世代、再鍵交換 |

## 設計の根拠

- [RFC 4035 §5](https://www.rfc-editor.org/rfc/rfc4035.html#section-5) のDNSSEC検証では、信頼点から対象の鍵・レコード集合までの検証が中心です。Goertzen & Stebilaの [PQCrypto 2023論文](https://www.douglas.stebila.ca/research/papers/PQCrypto-GoeSte23/)は、要求に基づく分割をシミュレーションで評価しています。そこで得られた性能を全DNS応答の保証とみなすことはできません。
- [RFC 8446 §§4.2, 4.4](https://www.rfc-editor.org/rfc/rfc8446.html#section-4.4) のTLS 1.3では、認証署名と鍵交換の選択・検証を別々に追う必要があります。Kampanakisの [NIST第5回PQC標準化会議資料](https://csrc.nist.gov/csrc/media/Events/2024/fifth-pqc-standardization-conference/documents/papers/the-impact-of-data-heavy-post-quantum.pdf)は、ハンドシェイク後も含むデータ転送完了への影響を調べています。評価には接続開始から最初のバイトまでの時間と転送完了までの時間の両方が関係します。
- [RFC 9000 §8.1](https://www.rfc-editor.org/rfc/rfc9000.html#section-8.1) により、QUICでは未検証のアドレスへ送信できるデータは、そのアドレスから受信したバイト数の3倍までです。固定長の1メッセージを調べるBGPの容量式は流用できません。送受信を交互に実行する間の不変条件が必要です。
- [RFC 9370](https://www.rfc-editor.org/rfc/rfc9370.html) はIKEv2で複数回の鍵交換を扱います。方式ごとの結果を保持する共通部分を再利用しても、鍵の合成、各鍵を使う時点、交渉結果の認証についての義務は別に残ります。

## 新しい検証対象を追加する手順

1. 検証器と独立に、守りたい事実を述語にします。BGPの例は `Safe` です。対象、発信者、時点、信頼点を明示します。
2. [`Core.Policy`](../NetworkPQC/Core/Policy.lean) の方式別判定と、[`Core.Authority`](../NetworkPQC/Core/Authority.lean) の権限の範囲を具体化します。方式ごとに検査成功から事実を導く定理が必要です。鍵交換の機密性のように署名方式のANDで表せない対象には、別の合成定理を用意します。
3. 保持するデータとキャッシュキーを決めます。[`Gate`](../NetworkPQC/Core/Control.lean) の再検査の意味が合えば、状態機械の不変条件と[複数ノードの操作列](../NetworkPQC/Core/Network.lean)を再利用できます。段階の巻き戻しや期限切れを許す場合には、遷移を追加して保存則を再証明します。
4. 安全に受理した事例だけでなく、条件を満たす入力が到達できることを示します。必要なID集合が定まるなら[経路被覆](../NetworkPQC/Threshold/Topology.lean)、しきい値による判断なら[投票の交差条件](../NetworkPQC/Threshold/Quorum.lean)、検証処理の滞留には[作業量の待ち行列](../NetworkPQC/Core/Queue.lean)を使えます。
5. バイト列の正規形式、符号化・復号、サイズ制約、署名対象の一意性を証明します。署名の確率評価が必要な場合は、[VCVioの単一鍵実験への帰着](../NetworkPQC/Core/OracleBound.lean)に、未記録の検証成功の抽出条件を与えます。
6. 正常例と、前提を1つずつ欠いたときの境界例を追加し、[`NetworkPQC.lean`](../NetworkPQC.lean) にインポートします。[`scripts/check.py`](../scripts/check.py) で全モジュールを監査します。
