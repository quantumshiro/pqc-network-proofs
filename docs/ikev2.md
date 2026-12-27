# IKEv2で追加の鍵交換が終わるまでの条件

[方式別の検証](ikev2-algorithms.md)ではML-KEMなどの追加鍵交換と方向別の断片化条件を扱います。

**両端がPQCに対応していても、実際の鍵交換にPQCが含まれるとは限りません。** IKEv2の初期セキュリティ関連付け（IKE SA）について、提案、方式の選択、交換の完了、認証を経て利用を許可するまでをLeanで検証しました。

例えば、最初の鍵交換に従来方式を使い、追加交換としてPQC方式または `NONE` を提案する場合を考えます。両端とも追加交換に対応し、PQCに対応した認証も成功するとします。

| 受理の条件 | 許す往復数 | 実行できる選択 |
|---|---:|---|
| 通常の認証成功 | 3 | PQCを追加する選択と、追加しない選択の両方 |
| 鍵交換と認証の両方でPQC必須 | 2 | なし |
| 鍵交換と認証の両方でPQC必須 | 3 | PQCを追加する選択だけ |
| 同じ必須設定で、認証だけ従来方式に変更 | 3 | なし |

[合成例の証明](../NetworkPQC/IKEv2/Main.lean)にある `optional_boundary` と `independent_auth` がこの境界を検査します。ここで1往復は要求と応答が1組成功することです。再送や複数往復の認証は対象から外しています。

## どの時点で何を確認するか

1. **提案と合意**　[IKE_SA_INITの規則](https://www.rfc-editor.org/rfc/rfc9370.html#section-2.2.1)に従い、1つの提案に含まれる最初の方式と最大7つの追加方式の選択を照合します。追加方式を指定した提案を扱うには、双方が `IKE_INTERMEDIATE` の利用に合意している必要があります。明示した追加枠で `NONE` を選べるのは提案に含まれた場合です。省略した番号は `NONE` として処理します。このモデルでは最初の方式を追加枠で再利用することも運用方針として禁止しました。[交渉モデル](../NetworkPQC/IKEv2/Negotiation.lean)
2. **途中の交換**　[IKE_INTERMEDIATEの順序](https://www.rfc-editor.org/rfc/rfc9242.html#section-3.2)と[追加方式ごとの鍵更新](https://www.rfc-editor.org/rfc/rfc9370.html#section-2.2.2)に従い、選択した実方式を番号順に1つずつ完了します。交換番号は1から連番です。最初の鍵世代を0とし、同じ往復の要求と応答にその時点の世代を使います。ローカルで完了を確認したときだけ世代を進めます。[状態遷移](../NetworkPQC/IKEv2/Exchanges.lean)
3. **認証**　[基本のIKE_AUTH](https://www.rfc-editor.org/rfc/rfc7296.html#section-1.2)に加え、[途中の交換を認証に含める規則](https://www.rfc-editor.org/rfc/rfc9242.html#section-3.3.2)に対応します。初期の要求・応答と選択、各往復の双方向の内容、最初の認証メッセージ番号、鍵世代が揃った検証記録を要求します。識別子が照合対象を一意に表すこと、認証結果と保証水準を信頼できるローカル検証器が供給することを仮定します。[認可判定](../NetworkPQC/IKEv2/Handshake.lean)
4. **PQC必須の判定**　鍵交換のPQC要件と、相手認証のPQC要件を別々に指定します。どの設定でも、合意どおりの交換の完了と認証の成功が必要です。[RFC 9370 §4](https://www.rfc-editor.org/rfc/rfc9370.html#section-4)は、鍵交換の移行と相手認証の保証を分けて論じています。ここでいうPQC必須は本プロジェクトのローカルな受理方針です。

例えばADDKE2とADDKE5で実方式を選択し、間のADDKE3で `NONE` を選択した場合、途中の交換番号は1と2で、認証の番号は3です。1番目でPQCを使っていても2番目が未完了なら利用を認めません。`sparse_completed` と `fail_closed` は途中停止、順序違い、鍵世代の不一致、内容が異なる認証記録などを検査します。

## 形式化した境界

| Leanの定理 | 結果 |
|---|---|
| [`run_iff`](../NetworkPQC/IKEv2/Exchanges.lean) | 任意の長さの処理列が成功する必要十分条件は、合意した先頭部分を規定の交換番号・方式・鍵世代で完了し、残りの方式と新しい鍵世代が一致することです |
| [`authorize_iff`、`bound_agreement`](../NetworkPQC/IKEv2/Handshake.lean) | 認可には合意、全交換の完了、対応する認証成功、方針の充足が必要十分です。同じ認証記録で認可される2つの実行では、初期の文脈と途中の記録が一致します |
| [`missing_support`](../NetworkPQC/IKEv2/Handshake.lean) | 最初の方式が従来方式でPQC鍵交換が必須の場合、片側でも途中の交換に対応しない、または共通のPQC方式がないと認可できません |
| [`within_budget_iff`](../NetworkPQC/IKEv2/Handshake.lean) | 合意・方針と認証の水準が整い、実方式の追加数が $k$ なら、正常な初期SAの実行記録が存在する最小の往復数は $2+k$ です。$0\le k\le 7$ です |
| [`mem_plans_iff`、`plans_empty_iff`](../NetworkPQC/IKEv2/Planning.lean) | 1提案の候補を列挙し、指定した認証の水準と往復数で認可可能な選択を過不足なく返します。結果が空なら、その提案では条件を満たす選択がありません |
| [`tightening_iff`](../NetworkPQC/IKEv2/Assurance.lean) | 通常の認証で通る実行を固定します。両要件を必須にして通らなくなる必要十分条件は、PQC鍵交換が1つもないか、認証に要求水準がないことです |
| [`strict_safe`](../NetworkPQC/IKEv2/Assurance.lean) | 下記の仮定のもとで両要件を必須にして認可すると、最後の鍵状態に要求した保護があり、実際の通信記録について認証の保証が得られます |

### 暗号実装に依存する前提

`KeyModel.Sound` は、初回にPQCを使えば所定の保護を得られ、追加交換が成功すると、その交換がPQCを用いた場合または直前の鍵が保護済みの場合に、更新後の鍵も保護されると仮定します。認証には独立の仮定を置きます。認証成功かつ要求水準に達したという判定から、その認証対象について相手の正当性が導けることです。Leanはこの2つの仮定から、交換が何段あっても認可後の保証が成り立つことを示します。

この証明には具体的な鍵導出関数、鍵カプセル化方式、認証方式、IntAuthのバイト列、属性の正規化処理の検証を含めていません。提案をまたぐ選択順序、実際のパケット損失や断片化、計算資源、EAP、再開、再鍵交換、Child SAの生成やESPのデータ保護は対象外です。正常な実行記録の存在は、その実行が実環境で完了することを保証しません。

## 導入率調査での使い方

分母を固定したゲートウェイ数と接続相手の組数に分けます。各装置の台帳には実装済みの方式、各接続には提示と合意の結果、実際に完了した交換列、認証結果、受理方針を記録します。実装済みのゲートウェイが多くても、対象の2台に共通の方式と往復の余裕が必要です。実際にPQC交換が終わった割合と、両方の要件を満たして認可された割合を分けます。実データからの導入率推定は行っていません。

### 再現

```sh
lake build NetworkPQC.IKEv2.Main
```

Leanファイルで次の計算を実行できます。数値はテスト用の方式名です。最初の計算は空のリスト、次は追加方式2を選んだ1件を返します。

```lean
import NetworkPQC.IKEv2.Main
open NetworkPQC.IKEv2 NetworkPQC.IKEv2.Examples
#eval plans capable capable optional strict pq true 2
#eval plans capable capable optional strict pq true 3
#check NetworkPQC.IKEv2.strict_safe
```
