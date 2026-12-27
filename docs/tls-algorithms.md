# TLS 1.3で証明書の署名方式を変えたときの境界

**サーバーの公開鍵、証明書発行者の署名、サーバー自身の署名を分けて計上します。** 例えばML-DSA-44を全段で使用し、サーバー証明書を1枚送る合成例では、生の鍵と署名が6,152オクテット、TLSの認証2メッセージが6,490オクテットです。中間証明書を1枚加えると10,544になります。

[既存のTLS検証](tls.md)に、具体的な署名方式の一致、X.509の符号化長、TLSの長さ欄、送信可能な容量の条件を加えました。対象は圧縮なしのX.509証明書を使うサーバー認証です。サイズは実測値ではありません。

## 17方式の比較

各証明書の `TBSCertificate` で、署名方式の識別子と `SubjectPublicKeyInfo` を除く部分を符号化済み256オクテットと仮定します。TLSの証明書ごとの拡張は空にします。各行ではすべての鍵・署名に同じ方式を使用し、ローカルに置いた信頼点は送信しません。

最後の列だけが中間証明書1枚を加えた場合の2メッセージの合計です。それ以外はサーバー証明書だけを送る場合です。レコード数を除く単位はオクテットです。

| 方式 | Certificate | CertificateVerify | 合計 | 最小レコード数 | 中間1枚あり |
|---|---:|---:|---:|---:|---:|
| ML-DSA-44 | 4,062 | 2,428 | 6,490 | 1 | 10,544 |
| ML-DSA-65 | 5,591 | 3,317 | 8,908 | 1 | 14,491 |
| ML-DSA-87 | 7,549 | 4,635 | 12,184 | 1 | 19,725 |
| SLH-DSA-128s | 8,214 | 7,864 | 16,078 | 1 | 24,284 |
| SLH-DSA-128f | 17,446 | 17,096 | 34,542 | 3 | 51,980 |
| SLH-DSA-192s | 16,598 | 16,232 | 32,830 | 3 | 49,420 |
| SLH-DSA-192f | 36,038 | 35,672 | 71,710 | 5 | 107,740 |
| SLH-DSA-256s | 30,182 | 29,800 | 59,982 | 4 | 90,156 |
| SLH-DSA-256f | 50,246 | 49,864 | 100,110 | 7 | 150,348 |
| FN-DSA-512（実験） | 1,893 | 674 | 2,567 | 1 | 4,452 |
| FN-DSA-1024（実験） | 3,403 | 1,288 | 4,691 | 1 | 8,086 |

SLH-DSAの各行は同じ長さのSHA2版とSHAKE版をまとめています。[共通の方式一覧](../NetworkPQC/PQC/Signature.lean)では別々の識別子です。鍵と署名の寸法は [FIPS 204 表2](https://nvlpubs.nist.gov/nistpubs/fips/nist.fips.204.pdf#page=26)、[FIPS 205 表2](https://nvlpubs.nist.gov/nistpubs/fips/nist.fips.205.pdf#page=53) および [draft-ietf-cose-falcon-07 表1](https://datatracker.ietf.org/doc/html/draft-ietf-cose-falcon-07#table-1) を使います。FN-DSAはJOSE・COSE用IETF草案の固定長パディング形式を使う仮想例です。

[IANAのTLS SignatureScheme登録簿](https://www.iana.org/assignments/tls-parameters)にはML-DSA-44・65・87が掲載されています。[ML-DSAのTLS適用文書](https://datatracker.ietf.org/doc/html/draft-ietf-tls-mldsa-06)も参照しました。この比較ではSLH-DSAとFN-DSAのTLS側の方式識別子・相互対応を仮定します。X.509用の識別子があっても、TLSでその署名方式を交渉できるとは限りません。

## 鍵の持ち主と署名者が異なる場合

[証明書経路のモデル](../NetworkPQC/TLS/Algorithms/Certificate.lean)は、検証順に信頼点、中間認証局、サーバーを配置します。各証明書には次の主体の公開鍵と、その鍵を認証する直前の発行者の署名が入ります。TLSで送る順序はサーバー証明書が先頭です。`CertificateVerify` はサーバー自身の鍵で署名します。

[混在例](../NetworkPQC/TLS/Algorithms/Main.lean) `Scenario.mixed_chain` では信頼点がML-DSA-44、中間認証局がML-DSA-65、サーバーがML-DSA-87です。

| 送信内容 | 公開鍵 | 署名 | 長さ |
|---|---|---|---:|
| サーバー証明書のDER | ML-DSA-87 | ML-DSA-65 | 6,218 |
| 中間証明書のDER | ML-DSA-65 | ML-DSA-44 | 4,689 |
| CertificateVerify全体 | 掲載なし | ML-DSA-87 | 4,635 |

`Certificate` 全体は10,925、認証2メッセージの合計は15,560です。クライアントが `signature_algorithms` でML-DSA-87、`signature_algorithms_cert` でML-DSA-44と65を許せば、予算15,560なら通り、15,559では失敗します。後者の拡張を省略すると前者が発行者署名にも適用され、この例では予算が足りても失敗します。[RFC 9846 §4.3.3](https://www.rfc-editor.org/rfc/rfc9846.html#section-4.3.3) の拡張の区別に従い、選んだ経路の発行者署名をすべて照合する実験用方針です。

- `Chain.authenticated_iff` は、既存の信頼伝達規則で認証を保証するには全発行者の署名と `CertificateVerify` がともにPQCであることが必要十分と示します。信頼点自体の自己署名は経路に含めません。`Scenario.classical_issuer` は従来方式のEd25519で発行したPQCサーバー鍵の例です。
- [方式照合の定理](../NetworkPQC/TLS/Algorithms/Selection.lean) `Offer.replacement_loss_iff` は、既存の2分類では同じ接続候補への置換でも、具体的な方式の不一致、長さ欄の超過、送信予算の超過のいずれかで、変更前の成功を失うことを示します。`Scenario.same_size_different_scheme` ではSLH-DSAのSHA2版とSHAKE版はサイズも同じですが、一方だけを広告したクライアントでは結果が変わります。

## X.509とTLSの長さ欄

[RFC 5280 §4.1](https://www.rfc-editor.org/rfc/rfc5280.html#section-4.1) の構造に沿い、公開鍵と署名は未使用ビット数の1オクテットを持つBIT STRINGにします。発行者の `AlgorithmIdentifier` は `TBSCertificate` の中と外に1回ずつ入ります。公開鍵の識別子は主体側の方式です。[ITU-T X.690 §§8.1.3, 10.1](https://www.itu.int/rec/dologin_pub.asp?id=T-REC-X.690-202102-I%21%21PDF-E&lang=e&type=items) に沿って、1オクテットのタグとDERの長さ欄を各階層で計上します。TLS証明書長に収まる範囲では、内容長128、256、65,536で長さ欄が1オクテットずつ増えます。長すぎる入力は外側のTLS検査で拒否します。

[ML-DSAのRFC 9881](https://www.rfc-editor.org/rfc/rfc9881.html) と [SLH-DSAのRFC 9909](https://www.rfc-editor.org/rfc/rfc9909.html) に基づき、パラメーターなしの識別子全体を13オクテットとします。FN-DSAにも同じ識別子長を仮定しました。従来方式の例は [RFC 8410](https://www.rfc-editor.org/rfc/rfc8410.html) と [RFC 8032 §5.1](https://www.rfc-editor.org/rfc/rfc8032.html#section-5.1) に従い、Ed25519の識別子7、公開鍵32、署名64です。

[TLSの長さ検査](../NetworkPQC/TLS/Algorithms/Wire.lean)では、[RFC 8446 §4.4.2](https://www.rfc-editor.org/rfc/rfc8446.html#section-4.4.2) と [§4.4.3](https://www.rfc-editor.org/rfc/rfc8446.html#section-4.4.3)、および同RFCを置き換えた [RFC 9846 §4.5.1](https://www.rfc-editor.org/rfc/rfc9846.html#section-4.5.1) と [§4.5.2](https://www.rfc-editor.org/rfc/rfc9846.html#section-4.5.2) の形式を使います。

| 項目 | 計上する長さ |
|---|---|
| 証明書ごとのTLS拡張 | 各拡張に型2、長さ2、ペイロード長を加えた総和 $X$ |
| CertificateEntry | 証明書長欄3、DER証明書、拡張列長欄2、拡張列 $X$ |
| Certificate | Handshakeヘッダー4、空の要求コンテキスト長欄1、証明書列長欄3、全Entryの合計 $L$ |
| CertificateVerify | Handshakeヘッダー4、署名方式2、署名長欄2、サーバー署名長 $S$ |

**証明書列の実効上限は16,777,211です。** [Handshake本体の長さ欄](https://www.rfc-editor.org/rfc/rfc9846.html#section-4) は24ビットで、証明書列の外に4オクテット必要です。`Chain.encodable_iff` は、この列長の上限と各Entryの $X ≤ 65535$ が入れ子の全長さ制約に必要十分と示します。対象の全署名方式は `CertificateVerify` の16ビット欄に収まります。`Scenario.nested_limits` は証明書列の境界と、拡張1件のペイロード長65,531と65,532の境界を検査します。

認証2メッセージの合計は $16+L+S$ です。各Entryの長さが同じ $E$、使用できる容量が $B$ のとき、`Chain.uniform_limit_iff` が送信可能枚数を示します。拡張列が収まり、$B ≥ 16+S$ なら、サーバー証明書を含む枚数の上限は次式です。

$$
\left\lfloor \frac{\min(16777211,\ B-16-S)}{E} \right\rfloor
$$

## TLSレコードとQUICでの違い

**通常のTLSレコード**では、[RFC 9846 §5.1](https://www.rfc-editor.org/rfc/rfc9846.html#section-5.1) の内容長上限16,384を使います。[レコード分割の定理](../NetworkPQC/TLS/Algorithms/Records.lean) `Records.budget_iff` は、同じ暗号化レベルでこの2メッセージだけを隙間なく分割できるときの最小個数を与えます。表はパディングなしで、追加のレコードサイズ制限を交渉していない例です。合計が65,535を超えても、各メッセージの各欄が収まり、分割できればこの検査を通ります。TCPセグメント数や往復回数はこの個数からは決まりません。

`Scenario.single_record` が示すように、上の仮定で1レコードに収まるのは17方式のうち7方式です。中間証明書を加えるとML-DSA-87とSLH-DSA-128sのSHA2版・SHAKE版が2レコードを要するため、1レコードに収まるのは4方式になります。

**QUIC**は [RFC 9001 §4](https://www.rfc-editor.org/rfc/rfc9001.html#section-4) に従いTLSのハンドシェイクを直接運びます。[QUICとの接続](../NetworkPQC/TLS/Algorithms/QUIC.lean)ではTLSレコードのヘッダーを加えません。`Bridge.raw_eq` は信頼点からサーバーまでの方式が一致すれば、鍵・署名の生の長さが[QUICの既存モデル](quic-algorithms.md)の `Auth.bytes` と等しいことを示します。`Bridge.billed` は残りのDER・TLSの長さを正確に1回だけ加えることを証明します。`Bridge.attempt_iff` はアドレス検証前のQUIC送信上限をTLSの受理条件と結び付けます。

[具体例](../NetworkPQC/TLS/Algorithms/Main.lean) `Scenario.flight` では、ClientHelloの `key_share` にX25519MLKEM768の1件だけを入れ、最大UDPペイロード1,350、データグラムごとの固定部分64を仮定します。認証2メッセージ以外のHandshakeストリームは312です。受信2,550に対する [RFC 9000 §8.1](https://www.rfc-editor.org/rfc/rfc9000.html#section-8.1) の3倍制約とパケット化を合わせると、認証に使えるのは5,728です。

- ML-DSA-44では、先のQUIC比較で生の認証データ以外に割り当てた650が、312と符号化分338の和になります。追加の受信量が最低276必要です。これは必要なバイト数であり、その大きさのデータグラムを単独で送る手順ではありません。
- FN-DSA-1024の実験例は拡張なしで4,691です。拡張1件の型・長さ欄で4を使うので、ペイロードは1,033まで収まります。`Scenario.quic_extension_iff` はどの非負整数の長さについても、この境界が必要十分と示します。

**符号化分を見落とすと判断が逆転する例**もあります。鍵交換のグループを [RFC 10024 §4](https://www.rfc-editor.org/rfc/rfc10024.html#section-4) のSecP384r1MLKEM1024に変更すると、認証予算が4,532になります。FN-DSA-1024の生の鍵と署名の合計4,353は収まりますが、認証2メッセージの4,691は上限を超えます。`Scenario.overhead_matters` がこの例を検証します。一般に、認証予算が生の長さ以上かつ符号化後の長さ未満のときに限り、符号化分を省くと誤って送信可能と判定します（`Bridge.omitted_overhead_iff`）。

## 再現と範囲

`lake build NetworkPQC.TLS.Algorithms.Main` の後、Leanで表と個別例を確認できます。

```lean
import NetworkPQC.TLS.Algorithms.Main
open NetworkPQC.TLS.Algorithms.Scenario

#eval table
#eval (mixed.certificate, mixed.certificateVerify, mixed.authBytes)
-- (10925, 4635, 15560)
#eval base.authBudget path
-- some 5728
```

サーバーの選択候補は固定し、証明書経路や署名・トランスクリプトの基礎検査が成功することを前提にしています。符号化器や証明書パーサーの検証、各方式の暗号学的強度、実際の証明書鎖、再送、処理時間、配備率は評価していません。大きな長さの反例は数値上の検査用で、そのような証明書を発行できるという主張は含みません。
