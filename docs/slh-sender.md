# SLH-DSAで生成したBGPsec広告が受理される条件

IPv4の /24 を4区間通る経路で、各ASがSLH-DSA-SHA2-192sまたはSLH-DSA-SHAKE-192sのどちらかに統一済みとします。各区間に署名があり、受信側の鍵・経路・起点の条件が整っていても、追加属性が**475バイトなら通り、476バイトなら通りません**。拡張メッセージの上限65,535バイトに対し、追加属性を除くUPDATEだけで65,060バイトを使うためです。通常の上限4,096バイトではどちらも通りません。

[送信側のLean証明](../NetworkPQC/BGP/SLHSender.lean)の `four_hop_192s` はこの境界を、実際に鍵と署名を計算する送信関数について証明します。一般の `admit_iff` は[FIPS 205 表2](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf#page=53)の全12方式、任意の有限経路、IPv4とIPv6、任意の追加バイト数を扱います。各実行では方式を1つに固定し、耐量子署名だけを送り、受信者もその署名を必須とします。

## 受理の必要十分条件

受信側の耐量子用の鍵一覧に、経路上で鍵を持つ各ASの「AS番号、鍵識別子、生成した公開鍵」の組が登録されていると仮定します。これが `Registered` です。鍵を持たないASがあってもこの仮定は成立し得ます。

この仮定の下で、[送信関数](../NetworkPQC/BGP/Export.lean) `Export.generate` が作ったUPDATEを `admit` が受理することと、次の3条件がすべて成立することは同値です。

1. **受信条件が整っている。** [`Reception`](../NetworkPQC/BGP/Producer.lean) はBGPsecの有効化、受信AS番号とプレフィックスの妥当性、直前のASと経路先頭の一致、各区間の形式、受信ASのループ不在、検証用情報の準備完了、起点ASを許可するVRPの存在を要求します。
2. **経路上の全ASが鍵を持つ。** `Covered` は経路に登場する各ASに選択方式の署名用データがあることを表します。1区間でも欠けると、その先のASが署名可能でも完全な署名ブロックは作れません。
3. **経路の区間数が受信上限に収まる。** `path.length` はSecure_Pathの区間数です。同じASが複数区間に現れる場合はそれぞれの署名を数えます。1区間内のpCountでは署名数は増えません。

受信上限を `L`、経路属性の値の外側のバイト数を `O = overhead n extra`、選択方式の署名長を `S` とすると、空でない経路の[サイズ条件](../NetworkPQC/BGP/Capacity.lean)は次式です。`extra` は追加属性などのバイト数を表します。

```text
O + 5 + path.length × (28 + S) ≤ L
```

たとえば上の192sでは、`47 + 5 + 4 × (28 + 16,224) = 65,060` です。公開鍵は受信側の鍵一覧にあり、各区間には20バイトの鍵識別子、2バイトの署名長、6バイトの経路情報と署名が入ります。

## 署名成功をどこで証明しているか

送信者はASごとに鍵識別子と3つのシードを受け取ります。区間と署名入力に応じた乱数も外部入力です。[VCVioの鍵生成と署名](https://github.com/Verified-zkEVM/VCVio/blob/72d5a06854a24492ca40b65f7c91b65c7023057a/HashSig/SLHDSA/External.lean)を呼び、`Wire.encode` のバイト列と、方式名を含む[検証器と共通のコンテキスト](../NetworkPQC/BGP/SLH.lean)を使います。

| 定理 | 内容 |
|---|---|
| `issue_spec` | [`honest_round_trip`](../NetworkPQC/PQC/SLH.lean) から、任意の供給済みシードと乱数について、署名が生成され、符号化した公開鍵と署名の長さが一致し、その署名が検証に通ることを導きます。 |
| `ready` | `Registered`、`Reception`、`Covered` から `Export.Ready` の署名能力を含む全条件を導きます。署名成功や復号成功を仮定しません。 |
| `size_eq` | 生成した各署名の実長に基づいてUPDATEのサイズが上の式に一致することを示します。上限を超える場合も含みます。 |
| `admit_iff` | 追加バイト数を含むUPDATEの受理を3条件で判定します。 |
| `transmit_iff` | 追加属性のない[バイト列の読み取り](../NetworkPQC/BGP/Reader.lean)では、上の3条件に次ホップ長の一致を加えると、生成したフレームがそのまま復元・受理される必要十分条件になります。 |
| `all_links_iff` | [経路上の各接続](../NetworkPQC/BGP/Deployment.lean)で、その時点までの経路について登録を仮定します。全接続で受理される条件は、各接続で受信方針が `pqOnly` であり、各受信側の鍵一覧、追加バイト数、受信上限に対して3条件を満たすことです。空経路では検査対象の接続がありません。 |

## 保証の範囲と再検査

この送信者は入力を与えれば署名する参照モデルです。鍵の保管、乱数生成の品質、署名要求ごとの経路広告の許可、ネットワークでの配送や経路選択は別途扱う必要があります。受理と署名の機能的正しさだけから、偽造困難性や経路の由来は結論できません。任意の受信データに対する由来の保証には、[`safe_import`](../NetworkPQC/BGP/SLH.lean) の信頼情報や署名記録に関する前提が必要です。[OpenSSLとの照合](interop-slh.md)は別の実行テストで、署名生成にはOpenSSLを使います。

```sh
lake build NetworkPQC.BGP.SLHSender
lake env lean --stdin <<'LEAN'
import NetworkPQC.BGP.SLHSender
#print axioms NetworkPQC.BGP.SLH.Sender.issue_spec
#print axioms NetworkPQC.BGP.SLH.Sender.ready
#print axioms NetworkPQC.BGP.SLH.Sender.size_eq
#print axioms NetworkPQC.BGP.SLH.Sender.admit_iff
#print axioms NetworkPQC.BGP.SLH.Sender.transmit_iff
#print axioms NetworkPQC.BGP.SLH.Sender.all_links_iff
#print axioms NetworkPQC.BGP.SLH.Sender.four_hop_192s
LEAN
```
