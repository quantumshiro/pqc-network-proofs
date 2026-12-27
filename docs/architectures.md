# 6つのネットワークプロトコルで何を保証できるか

**PQCの実装率だけから、ネットワークが耐量子性を備える割合は決まりません。** 経路を構成するAS、信頼の連鎖に必要な鍵、同じ接続で選んだ方式、交換が完了した時点を区別する必要があります。次の表はプロトコルごとの主定理への入口です。いずれも対象を限定した条件付きの保証です。

[方式を変えた場合の比較](algorithms.md)には、同じネットワーク条件での容量と移行可否、各参加者が使える方式の共通部分、1系統を停止した後に選べる代替方式をまとめました。個別の定理は [BGPsec](algorithms.md)、[DNSSEC](dnssec-algorithms.md)、[TLS](tls-algorithms.md)、[QUIC](quic-algorithms.md)、[IKEv2](ikev2-algorithms.md)、[SSH](ssh-algorithms.md) にあります。

| 対象と解説 | Leanの入口 | 検証した条件 | 主な範囲外 |
|---|---|---|---|
| [BGPsec・RPKI](model.md) | [経路の由来](../NetworkPQC/BGP/MainResult.lean)・[導入率](../NetworkPQC/BGP/Adoption.lean)・[接続台帳](bgp-sessions.md)・[切替順序](migration-waves.md) | 保護経路表から選ばれた経路の起点権限と広告意思。全受信接続の方針、候補経路と署名者の配置 | 実ルーターの実装、経路の鮮度、ネットワーク全体の収束 |
| [DNSSEC](dnssec.md) | [migration](../NetworkPQC/DNSSEC/Main.lean) | 正の応答について、信頼点からの認可と、転送・署名・キャッシュを考慮した候補の存在 | 否定応答、CNAME、実際の再試行の完了 |
| [TLS 1.3](tls.md) | [preserve_and_protect_iff](../NetworkPQC/TLS/Main.lean)・[再開時の保証](tls-resumption.md) | 同じ接続でのハイブリッド鍵交換とサーバー認証。再開で引き継ぐ保証と新規鍵交換、0-RTT重複受理 | 外部PSK、暗号演算とトランスクリプトの実装 |
| [QUIC](quic.md) | [minimum_input_iff](../NetworkPQC/QUIC/Budget.lean)・[offer_iff](../NetworkPQC/QUIC/Main.lean) | 未検証の相手への送信上限を各時点・各経路で満たす条件。TLSで選んだ応答の送信可否 | アドレス検証の実装、輻輳制御、実時間の遅延 |
| [IKEv2](ikev2.md) | [strict_safe](../NetworkPQC/IKEv2/Assurance.lean)・[mem_plans_iff](../NetworkPQC/IKEv2/Planning.lean) | 初期IKE SAの追加鍵交換の順序と完了、鍵状態の保護と認証、往復数の予算 | 再鍵交換、Child SA、ESP、具体的な鍵導出 |
| [SSH](ssh.md) | [safe_of_hardened](../NetworkPQC/SSH/Evidence.lean)・[minimum_service_iff](../NetworkPQC/SSH/Service.lean) | 提示順、ホスト鍵の認証、双方向の再鍵交換、全組の接続に必要な追加対応台数 | ユーザー認証、パケット復号、鍵管理の実装 |
| [固定メンバーの投票](thresholds.md) | [both_iff](../NetworkPQC/Threshold/Participation.lean) | 矛盾する承認の防止と、誠実な必須票だけで定足数を満たせる条件 | 重み付き投票、複数ビュー、合意の終了 |

## 導入割合を比較する前に

[実装・使用・必須](adoption.md)の分子と分母を固定します。BGPsecとDNSSECでは[同じ集合モデル](../NetworkPQC/Core/Adoption.lean)で署名者と検証者を区別できます。TLSでは[鍵交換と認証の2軸](../NetworkPQC/TLS/Deployment.lean)を同じ試行で照合します。QUICの送信上限は経路ごとのバイト数、IKEv2の完了条件は相手と合意した交換列に依存します。

- **BGPsecとDNSSEC**　母集団中の使用者数を固定しても、必要な署名者が経路や委任の途中にいなければ、保護した候補がなくなります。署名の生成を停止できるサイト数と、検証側の必須設定は別々に評価します。
- **TLS**　100件中、鍵交換が80件、認証が75件で条件を満たすとき、同じ接続での達成数は55〜75件です。単発のPQC署名検証だけを数えると、認証経路に残る従来署名を見落とします。
- **QUIC**　選んだTLS候補が両方の条件を満たしても、アドレス検証前に応答を送り切れるとは限りません。追加の受信で利用可能な送信量が変わります。
- **IKEv2**　追加鍵交換を1つ合意しても、途中で止まれば利用を許可しません。通常の初期交換と認証が各1往復なら、実方式の追加数だけ必要な往復が増えます。
- **SSH**　合成例では全員がいずれかのハイブリッド鍵交換を提示しても、方式の合う組は16組中11組です。残りの5組をすべて満たすには、追加の対応先を選べば3台、単独方式の6台からどれを選んでも保証するには5台の変更が必要です。

[共通の移行モデル](migration-waves.md)は、2端点の新旧4通りの組み合わせで判定できる条件を扱います。全条件を維持できる最小の一括切替台数と、対象到達までに移す必要のある最小集合を計算します。接続の履歴や候補間の選択が影響する場合は、各プロトコルの状態機械や集合モデルで扱います。

## 設計の根拠

- [RFC 4035 §5](https://www.rfc-editor.org/rfc/rfc4035.html#section-5) のDNSSEC検証では、信頼点から対象の鍵・レコード集合までの検証が中心です。Goertzen & Stebilaの [PQCrypto 2023論文](https://www.douglas.stebila.ca/research/papers/PQCrypto-GoeSte23/)は、要求に基づく分割をシミュレーションで評価しています。そこで得られた性能を全DNS応答の保証とみなすことはできません。
- [RFC 9846 §§4.3, 4.5](https://www.rfc-editor.org/rfc/rfc9846.html#section-4.5) のTLS 1.3では、認証署名と鍵交換の選択・検証を別々に追う必要があります。Kampanakisの [NIST第5回PQC標準化会議資料](https://csrc.nist.gov/csrc/media/Events/2024/fifth-pqc-standardization-conference/documents/papers/the-impact-of-data-heavy-post-quantum.pdf)は、ハンドシェイク後も含むデータ転送完了への影響を調べています。評価には接続開始から最初のバイトまでの時間と転送完了までの時間の両方が関係します。
- [RFC 9000 §8.1](https://www.rfc-editor.org/rfc/rfc9000.html#section-8.1) により、QUICでは未検証のアドレスへ送信できるデータは、そのアドレスから受信したバイト数の3倍までです。固定長の1メッセージを調べるBGPの容量式は流用できません。送受信を交互に実行する間の不変条件が必要です。
- [RFC 9370](https://www.rfc-editor.org/rfc/rfc9370.html) はIKEv2で複数回の鍵交換を扱います。各鍵を使う時点、交渉結果と認証の対応を検査します。鍵の合成が保護を維持する性質は、暗号実装への仮定として明示します。
- [RFC 9846 §2.2](https://www.rfc-editor.org/rfc/rfc9846.html#section-2.2) に基づき、TLSの再開でチケットの起点の保証を追跡します。早期データの重複受理には、受理記録を一貫して共有する範囲も影響します。
- [RFC 4253 §7.1](https://www.rfc-editor.org/rfc/rfc4253.html#section-7.1) に基づき、SSHはクライアントの提示順と共通候補を調べます。[RFC 10042](https://www.rfc-editor.org/rfc/rfc10042.html) と [RFC 9941](https://www.rfc-editor.org/rfc/rfc9941.html) に対応したハイブリッド鍵交換を区別します。モデルの複合ホスト署名は[草案に基づく例](ssh.md)です。

## 新しい検証対象を追加する手順

1. 検証器と独立に、守りたい事実を述語にします。BGPの例は `Safe` です。対象、発信者、時点、信頼点を明示します。
2. [`Core.Policy`](../NetworkPQC/Core/Policy.lean) の方式別判定と、[`Core.Authority`](../NetworkPQC/Core/Authority.lean) の権限の範囲を具体化します。方式ごとに検査成功から事実を導く定理が必要です。鍵交換の機密性のように署名方式のANDで表せない対象には、別の合成定理を用意します。
3. 保持するデータとキャッシュキーを決めます。[`Gate`](../NetworkPQC/Core/Control.lean) の再検査の意味が合えば、状態機械の不変条件と[複数ノードの操作列](../NetworkPQC/Core/Network.lean)を再利用できます。段階の巻き戻しや期限切れを許す場合には、遷移を追加して保存則を再証明します。
4. 安全に受理した事例だけでなく、条件を満たす入力が到達できることを示します。必要なID集合が定まるなら[経路被覆](../NetworkPQC/Threshold/Topology.lean)、しきい値による判断なら[投票の交差条件](../NetworkPQC/Threshold/Quorum.lean)、検証処理の滞留には[作業量の待ち行列](../NetworkPQC/Core/Queue.lean)を使えます。
5. バイト列の正規形式、符号化・復号、サイズ制約、署名対象の一意性を証明します。署名の確率評価が必要な場合は、[VCVioの単一鍵実験への帰着](../NetworkPQC/Core/OracleBound.lean)に、未記録の検証成功の抽出条件を与えます。
6. 正常例と、前提を1つずつ欠いたときの境界例を追加し、[`NetworkPQC.lean`](../NetworkPQC.lean) にインポートします。[`scripts/check.py`](../scripts/check.py) で全モジュールを監査します。
