# TLS 1.3 で鍵交換とサーバー認証を段階的に移行する

[方式別の検証](tls-algorithms.md)では署名方式・証明書チェーン・TLSレコード数の比較を扱います。

100 台のクライアントが 1 回ずつ接続を試み、80 台がハイブリッド鍵交換を使い、75 台がサーバー認証の全段階で PQ 署名を検証したとします。**同じ接続で両方を満たすのは 55〜75 台**です。この範囲の整数はすべて、全台に両機能を実装した状態で実現できます。[Lean で検証した例](../NetworkPQC/TLS/Examples.lean)では、接続に失敗した台も母数に残します。

ここでの保証は量子計算機を持つ相手を想定し、従来方式の成功だけから機密性や認証を推論しないという仮定に基づきます。保証が成立しない接続について、実際に情報が漏れた、あるいはなりすましが起きたという結論は導けません。

## 標準仕様とモデルの境界

対象は、サーバー証明書を使う TLS 1.3 のフルハンドシェイクです。基本仕様は RFC 8446 を置き換えた [RFC 9846](https://www.rfc-editor.org/rfc/rfc9846.html) です。

| 参照する仕様・資料 | [Handshake.lean](../NetworkPQC/TLS/Handshake.lean) での扱い |
|---|---|
| [RFC 9846 §4.3.7–8](https://www.rfc-editor.org/rfc/rfc9846.html#section-4.3.7) の対応群と鍵共有値、[§4.2.3](https://www.rfc-editor.org/rfc/rfc9846.html#section-4.2.3) の HelloRetryRequest | クライアントが広告する群 `groups` と初回に共有値を送る群 `shares` を区別します。対応群の共有値が欠けるときは 1 往復を追加できるかを `retryBudget` で表します。 |
| [RFC 9954](https://www.rfc-editor.org/rfc/rfc9954.html) の設計と [RFC 10024 §§3–4](https://www.rfc-editor.org/rfc/rfc10024.html#section-3) のハイブリッド群 | 例として X25519 と X25519MLKEM768 の 2 群を比較できます。`Group.hybrid` は双方が同じハイブリッド群を選べる場合を表します。異なるハイブリッド群の相互運用性を仮定しません。 |
| [RFC 9846 §4.3.3](https://www.rfc-editor.org/rfc/rfc9846.html#section-4.3.3) と [§4.5](https://www.rfc-editor.org/rfc/rfc9846.html#section-4.5) の認証 | `signature_algorithms` と `signature_algorithms_cert` を分け、後者の省略時は前者を証明書にも適用します。信頼点自体の自己署名は検査対象から外します。 |
| [ML-DSA の TLS 1.3 への適用案 draft-ietf-tls-mldsa-06](https://datatracker.ietf.org/doc/html/draft-ietf-tls-mldsa-06) | 参照版は Internet-Draft です。実験では双方が共通に扱う 1 つの PQ 署名方式を `Lane.pq` とし、符号点や暗号演算を抽象化します。 |

**実験で設定した規則**は、サーバーが候補リストの先頭から互換性のあるものを 1 件選ぶこと、検証経路の全署名がクライアントの許可方式と一致すること、追加往復を許すかをあらかじめ決めることです。選択後に予算や受理方針に合わなければその試行は失敗します。クライアントが別の設定で接続し直す動作は含みません。TLS 仕様が全実装に同じ選好や予算を求めるわけではありません。

実測では、ハンドシェイク完了時間とデータ転送完了時間への影響が転送量や損失率によって変わります。[Kampanakis の NIST 第 5 回 PQC 標準化会議論文](https://csrc.nist.gov/csrc/media/Events/2024/fifth-pqc-standardization-conference/documents/papers/the-impact-of-data-heavy-post-quantum.pdf)は両者を比較しています。`retryBudget` が表すのは鍵共有値を追加で要求する 1 往復の可否に限ります。証明書のバイト数、輻輳、再送や実時間を予測する機能はありません。

## 何を安全性の仮定に置くか

- `Profile.Confidential` は、正しく完了した正直な端点間の通信を受動的に記録した相手に対する機密性を扱います。選んだハイブリッド群でこの機密性が得られることを外部仮定に置きます。[RFC 10024 §6](https://www.rfc-editor.org/rfc/rfc10024.html#section-6) が強調する TLS 1.3 のトランスクリプトへの依存も、この仮定に含みます。
- `Profile.Authenticated` は、信頼点から検証経路の各鍵を経て、サーバーの `CertificateVerify` まで信用を伝えられるかを扱います。`PathRules` では、直前の鍵が信頼でき、PQ 署名の検証に成功すれば次の主張が得られると仮定します。`pathRules_iff` と `Profile.authenticated_path_iff` は、この規則だけで最終主張を保証するために全段階の PQ 署名が必要十分だと示します。従来署名の発行者が途中に 1 つ残る例が `Examples.classical_issuer` です。
- `Profile.Protected` は同じ接続で両方の保証が成立することです。`Examples.split_sessions` では、同じクライアントが別の接続で一方ずつを満たしてもどちらの接続にも両方の保証がないことを確認できます。

入力には整形式の ClientHello と、鍵・証明書・名前・有効期限・トランスクリプト・Finished などの基礎検査が成功する候補を与えます。このページの対象は証明書を使うフルハンドシェイクです。そこから発行されたチケットに基づくPSK、再開、0-RTTは[再開時の保証](tls-resumption.md)で別途検証します。暗号方式自体の安全性、パーサー、トランスクリプトの構築、鍵導出、証明書経路探索、相互認証、能動的な攻撃者との通信全体は証明対象外です。

## 導入率を読む

[Deployment.lean](../NetworkPQC/TLS/Deployment.lean) では、母集団 `U` の各 ID に計画した 1 回の試行を割り当てます。`Deployment.rates` は鍵交換と認証について別々に、実装率・実利用率・必須率を有理数で返します。空の母集団や、広告・要求と実装の記録が矛盾する入力は `none` になります。1 台が何度も試行する場合は試行ごとに ID を付け、その比率を接続単位で解釈してください。

| 集合 | 鍵交換 `.key` | 認証 `.auth` |
|---|---|---|
| `installed` | ハイブリッド群を実装 | PQ 署名検証を実装 |
| `users` | 接続が完了しハイブリッド群を使用 | 接続が完了し検証経路と CertificateVerify がすべて PQ |
| `required` | 従来群の選択を拒否する設定 | 認証のどこかに従来署名が残れば拒否する設定 |

`Deployment.inclusion` によれば、実利用者と必須設定者はそれぞれ実装者に含まれます。必須にした接続で実利用が従うには接続の成功が必要です。[4 台のモデル](../NetworkPQC/TLS/Examples.lean)では両軸とも実装率 100%、実利用率 50%、必須率 50% ですが、実利用者と必須設定者の顔ぶれが異なります。接続成功は 3 台、両方の保証を得るのは 1 台です。

一部の検証だけで PQ 署名を使った接続も数える場合は、`Deployment.authActivity` を使います。`auth_activity_bounds` は「全段階で PQ を使用した集合 ⊆ 少なくとも 1 回 PQ 署名を検証した集合 ⊆ 実装した集合」を示します。`Examples.all_active_none_covered` では、**全台がハイブリッド鍵交換と PQ 署名検証を実際に使っても、両方の保証を得る接続は 0 件**です。すべての検証経路に従来方式の発行者署名が残っているためです。

母数を `N`、鍵交換と認証の実利用台数を `m, n` とします。各軸を満たす集合の重なり方を知らない場合、次が成り立ちます。

- 台数がちょうど `m, n` なら、両方を満たす台数は `max(0, m + n − N)` 以上、`min(m, n)` 以下です。[既存の交差数の定理](../NetworkPQC/Threshold/Coverage.lean)と TLS の具体的な交渉結果を結び、`Deployment.attainable_iff` で全中間値も実現できると証明しました。
- `m, n` がそれぞれ実利用の下限で `0 < k` なら、両方の保証を少なくとも `k` 台に与えるための必要十分条件は **`m + n ≥ N + k`** です。`Deployment.guaranteed_iff` は[任意の配置の重なり](../NetworkPQC/Threshold/Handover.lean)を使います。両軸の独立性は仮定しません。

この境界は固定した試行群の実利用数に対する保証です。インターネット全体の実装率から個別サービスの安全性を推定することはできません。

## どこで可用性が失われるか

`optional` は両軸を任意にし、`strict` は両軸を要求します。片方だけを要求する設定も `Policy` に指定できます。

1. **候補の選択順**。従来方式を先に選べると、後ろに保護された候補があっても、局所的に必須化した接続は失敗し得ます。`Client.strict_run_iff` から、選好と広告が固定のときに必須化で通るのは元から両方の保証がある接続だけと分かります。[strict_availability_iff](../NetworkPQC/TLS/Main.lean) は、すべての選好順で成功するには互換候補が存在し、かつ全互換候補が予算と両方の保証を満たす必要があると示します。
2. **追加往復**。`Examples.retry_boundary` では、ハイブリッド群を優先する候補を加えると初回共有値が足りず、追加往復を許さない設定で可用性が落ちます。追加往復を許すと同じ候補で成功します。
3. **配備先**。受理方針だけを変更する [Rollout.lean](../NetworkPQC/TLS/Rollout.lean) では、変更前は全員が `optional`、変更後は集合 `E` だけが `strict` とします。実際の設定に適用するときは、両機能を実装済みのクライアントから `E` を選びます。変更前に成功した接続のうち両方の保証がそろわない集合を `X` とします。両方の保証を得る集合は変わらず、失われる成功はちょうど `X ∩ E` です。変更後の成功すべてに保証が付く条件は `X ⊆ E` です。`loss_range_iff` は必須化できる候補と台数から失われる成功数の全範囲を与えます。全成功を維持して両方の保証を得られるのは `X` が空のときだけです。
4. **選択方針の事前調整**。サーバーが選択前にクライアントの制約を把握しているという別の配備条件では、互換性、追加往復の予算、両保証を満たす候補が 1 つでもあれば足ります。`Client.coordinated_strict_iff` と `Client.coordinated_preserves` はその条件と、従来成功していた試行では同じ候補が選ばれることを示します。制約の伝達手順は仮定に含めています。

[QUICとの接続](quic.md)では、TLSで選べる候補を、アドレス検証前の応答の送信上限でも検査します。

## 再検証

リポジトリのルートで `lake build NetworkPQC.TLS.Main` を実行します。[入口のモジュール](../NetworkPQC/TLS/Main.lean)から定理と具体例をまとめて読み込めます。Lean 上の名前空間は `NetworkPQC.TLS` です。
