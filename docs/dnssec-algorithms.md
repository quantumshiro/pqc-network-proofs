# DNSSECで署名方式を変えると、どの応答が届かなくなるか

**委任先の署名付きDNSKEYを新たに取得するには、今回の17方式ではすべて、UDP上限1,232オクテットを超える応答を運べる経路が必要です。** 最小の組でも、PQC公開鍵1個とPQC署名1個にレコードの固定部分を加えただけで1,605オクテットになります。ここには名前も質問もDNSヘッダーも含めていません。

[委任経路の定理](../NetworkPQC/DNSSEC/Algorithms/Chain.lean) `Layout.service_needs_tcp` は、子のDNSKEY集合に含まれるPQC鍵と、それを覆うPQC署名を応答サイズに計上し、子のUDP上限を1,232以下とした場合の結果です。DNSSEC検証を通る委任であれば、署名サイトの配置にかかわらず、再取得に使えるTCPの容量は少なくとも1,605必要です。キャッシュだけで検証できる場合は対象外です。

## 同じ名前で方式を比較する

[合成例](../NetworkPQC/DNSSEC/Algorithms/Scenario.lean)では、認証済みのルート鍵から `org.` を経て `example.org.` のAレコードを取得します。委任ごとに親のDSと子のDNSKEY、最後にA応答の計5通を要求します。従来署名を維持し、各鍵集合にPQCの鍵署名鍵（KSK）とゾーン署名鍵（ZSK）を1個ずつ、各レコード集合にPQC署名を1個追加します。

表の単位はオクテットです。鍵と署名の列はバイナリ値の長さ、後ろの4列は各DNSメッセージの全長です。DSは親の `org.` が返す `example.org.` 向けの応答を示します。最後の列では、子のDNSKEY集合にPQCのKSKをもう1個載せ、新旧KSKの両方で署名します。

| 方式 | 公開鍵 | 署名 | A | DS | DNSKEY | KSK交代中のDNSKEY |
|---|---:|---:|---:|---:|---:|---:|
| ML-DSA-44 | 1,312 | 2,420 | 2,626 | 2,690 | 5,426 | 9,217 |
| ML-DSA-65 | 1,952 | 3,309 | 3,515 | 3,579 | 7,595 | 12,915 |
| ML-DSA-87 | 2,592 | 4,627 | 4,833 | 4,897 | 10,193 | 17,471 |
| SLH-DSA-128s | 32 | 7,856 | 8,062 | 8,126 | 8,302 | 16,249 |
| SLH-DSA-128f | 32 | 17,088 | 17,294 | 17,358 | 17,534 | 34,713 |
| SLH-DSA-192s | 48 | 16,224 | 16,430 | 16,494 | 16,702 | 33,033 |
| SLH-DSA-192f | 48 | 35,664 | 35,870 | 35,934 | 36,142 | **71,913** |
| SLH-DSA-256s | 64 | 29,792 | 29,998 | 30,062 | 30,302 | 60,217 |
| SLH-DSA-256f | 64 | 49,856 | 50,062 | 50,126 | 50,366 | **100,345** |
| FN-DSA-512（実験） | 897 | 666 | 872 | 936 | 2,842 | 4,464 |
| FN-DSA-1024（実験） | 1,793 | 1,280 | 1,486 | 1,550 | 5,248 | 8,380 |

SLH-DSAは同じパラメーターのSHA2版とSHAKE版を表の各行にまとめました。Leanでは別の方式として扱います。鍵と署名の長さは [FIPS 204 表2](https://nvlpubs.nist.gov/nistpubs/fips/nist.fips.204.pdf#page=26) と [FIPS 205 表2](https://nvlpubs.nist.gov/nistpubs/fips/nist.fips.205.pdf#page=53) に基づきます。**FN-DSAは [IETF草案 draft-ietf-cose-falcon-07 表1](https://datatracker.ietf.org/doc/html/draft-ietf-cose-falcon-07#table-1) の固定長パディング形式だけ**を使用しています。JOSE・COSE用の提案から寸法を借りた実験です。

[IANAのDNSSEC登録簿](https://www.iana.org/assignments/dns-sec-alg-numbers)にはML-DSA-44が番号18で掲載されています。この方式の[DNSKEYとRRSIGの草案](https://datatracker.ietf.org/doc/html/draft-westerbaan-dnssec-mldsa-03#section-3)にあるバイナリ値の直接格納を、ほかの方式にも仮定しました。表全体についてDNSSECでの標準化、実装の存在、相互運用性を主張していません。MTL形式や公開鍵復元形式は対象外です。

## 鍵と署名のどちらが効くか

固定部分を変えず、PQC公開鍵を $k$ 個、PQC署名を $r$ 個載せる場合、方式ごとに比較すべき量は $kK+rS$ です。$K$ は公開鍵長、$S$ は署名長です。[サイズの証明](../NetworkPQC/DNSSEC/Algorithms/Wire.lean) `Reply.total_le_iff` はほかのフィールドを相殺してこの式を導きます。

SLH-DSA-128sはML-DSA-44より鍵1個で1,280オクテット小さく、署名1個で5,436オクテット大きくなります。前者の応答が小さくなる必要十分条件は $5436r < 1280k$ です（`Reply.slh128_vs_ml44`）。署名が1個なら、鍵が5個以上で大小が逆転します（`Scenario.five_keys`）。通常時の表は鍵が2個なので、ML-DSA-44の方が小さくなります。これは同じ数の鍵と署名を載せた場合の比較です。

## どこで可用性を失うか

**UDPに最終回答が収まっても、認証に必要な途中の応答が届かないことがあります。** 採用した1,232というUDP上限は [RFC 9715](https://www.rfc-editor.org/rfc/rfc9715.html) が紹介する設定例です。FN-DSA-512ならA応答は872、DS応答は936ですが、子のDNSKEYには2,842必要です。従来方式だけの5通はUDPで取得でき、併記後はTCPが使えないと検証に必要な全応答がそろいません（`Scenario.small_answer`）。

**TCPの容量を増やしても回避できない上限があります。** [RFC 1035 §4.2.2](https://www.rfc-editor.org/rfc/rfc1035.html#section-4.2.2) のTCP長フィールドは2オクテットなので、1通のDNSメッセージはそのフィールドを除いて最大65,535です。`rdata_fits` により、17方式はどれも単独のDNSKEY・RRSIGのRDATA長に収まります。一方でSLH-DSA-192fと256fでは、同方式の署名値2個だけでそれぞれ71,328、99,712になります。`Reply.overlap_impossible` と `Scenario.fast_overlap` により、所有者名の圧縮や公開鍵の短縮ではこの制約を解消できません。

**切替前後に収まっても、重複期間に失敗する場合があります。** TCP上限が8,192なら、ML-DSA-44の通常構成は5,426、ML-DSA-65の通常構成は7,595です。前者の鍵集合に後者のKSKと署名を1個ずつ追加した段階で10,746に達します（`Scenario.mixed_overlap`）。この計算は更新した鍵集合を両KSKで署名し直す想定です。[RFC 6781 §4.1.2](https://www.rfc-editor.org/rfc/rfc6781.html#section-4.1.2) にある鍵交代を参考に、同時掲載時の容量だけを評価します。異方式の移行でさらにZSKやDSの変更が必要になる場合、これだけで移行手順全体が成立するとはいえません。

## サイズを再構成する

[RFC 1035 §§4.1.3–4.1.4](https://www.rfc-editor.org/rfc/rfc1035.html#section-4.1.3) にあるRRの共通部分を、実際に符号化した所有者名長 $o$ と固定10オクテットに分けます。署名者名長 $n$ には [RFC 4034 §3.1.7](https://www.rfc-editor.org/rfc/rfc4034.html#section-3.1.7) に従って圧縮前の長さを用います。

| 完全なRR 1個 | 計算式 | RDATAの根拠 |
|---|---|---|
| DNSKEY | $o+10+4+K$ | [RFC 4034 §2.1](https://www.rfc-editor.org/rfc/rfc4034.html#section-2.1) |
| RRSIG | $o+10+18+n+S$ | [RFC 4034 §3.1](https://www.rfc-editor.org/rfc/rfc4034.html#section-3.1) |
| DS | $o+10+4+32$ | [RFC 4034 §5.1](https://www.rfc-editor.org/rfc/rfc4034.html#section-5.1) と [RFC 4509 §2](https://www.rfc-editor.org/rfc/rfc4509.html#section-2) のSHA-256 |

この例は、質問1件、質問名を指す2オクテットの所有者名、オプションなしの [OPT 11オクテット](https://www.rfc-editor.org/rfc/rfc6891.html#section-6.1.2) を使います。名前の長さはルートが1、`org.` が5、`example.org.` が13です。従来方式に [ECDSA P-256](https://www.rfc-editor.org/rfc/rfc6605.html#section-4) を置き、公開鍵と署名を各64とします。従来側にもKSKとZSKがあり、対象の各集合に従来署名を1個付けます。

- 子のA応答はもともと163で、PQC署名を追加すると $206+S$ です。
- 子へのDS応答はもともと187で、PQC鍵に対応するDSと親の署名を追加すると $270+S$ です。
- 子のDNSKEY応答はもともと307で、PQC鍵2個と署名1個を追加すると $382+2K+S$ です。同方式でKSKを交代する重複期間は $441+3K+2S$ です。

`Scenario.trace` と `Scenario.sizes` がこの計算を確認します。`Reply.signature_limit_iff` と `Reply.key_limit_iff` は、ほかの項目を固定した場合に収まる署名数・鍵数の境界を与えます。固定部分自体が収まることも条件に含めるため、残容量がゼロのときに誤って成功と判定しません。

## 署名サイトの停止とTCP上限を同時に判定する

[RFC 4035 §3.1.1](https://www.rfc-editor.org/rfc/rfc4035.html#section-3.1.1) はAnswerやAuthorityに必要な署名が収まらない場合のTCビットを規定しています。[RFC 7766 §5](https://www.rfc-editor.org/rfc/rfc7766.html#section-5) は一般用途のDNS実装にTCP対応を求めます。ここでは[既存の転送モデル](../NetworkPQC/DNSSEC/Transport.lean)に、各UDP応答の実効上限と、各TCP再試行で取得できる共通の上限 $T$ を与えます。TCPで再取得できない条件は $T=0$ です。UDPで一部を受け取っても、TCPには1通全体が収まる必要があります。

`Layout.threshold` は次の手順で、必要なTCP上限 $M$ を計算します。

1. UDPで取得できる応答は0、それ以外は応答全長とします。65,535を超える応答には実現不能を示す65,536を割り当てます。
2. 各候補で、全委任のDS・DNSKEYと最終回答のうち、最大の必要量を取ります。別々の応答の合計は使いません。
3. 指定の停止集合の下で、受理方針を満たし、残るサイトでPQC署名を用意できる候補の最小値を取ります。候補がなければ65,536です。
4. 全需要と、指定数以下の署名サイトの全停止集合について最大値を取ります。停止集合によって別の候補を使えます。

`Layout.service_iff` が示す必要十分条件は、対象リゾルバーが全対象方針でPQCを必須にし、かつ $M ≤ \min(65535,T)$ となることです。`Layout.resolve` は[既存のDNSSEC移行定理](dnssec.md)と接続し、PQC側の委任・発行・認可の仮定の下で、キャッシュ再検証と再取得を合わせた結果の存在と認可を示します。全停止集合を列挙するため、大規模配置での計算時間は保証しません。

[合成例での主定理](../NetworkPQC/DNSSEC/Algorithms/Main.lean) `Scenario.service_iff` では、停止なしなら表の「DNSKEY」がそのまま必要十分なTCP上限です。ML-DSA-44なら5,425では失敗し、5,426で取得できます。必要な3署名サイトに代替がないので、任意の1サイトの停止に耐える条件を課すと、全方式で実現不能です。`Scenario.fresh_iff` は古いキャッシュを退け、新たに認可されたデータ42を取得できる境界を示します。

変更前にサービスを提供できた場合、方式変更で保証を失う必要十分条件も求めました。ある許容停止集合と問い合わせがあり、残存サイトで認証できるすべての候補について、少なくとも1通が変更後の上限を超えることです（`Layout.service_loss_iff`）。公開鍵長も署名長も増えない場合、ほかの条件が同じなら既存の保証を維持できます（`Layout.smaller_preserves`）。

方式ごとに検証器、受理方針、候補、署名サイトが同じと仮定し、寸法の影響を切り分けています。バイト列の解析、署名方式の安全性、実ネットワークでの対応率、検証時間、再送成功率、否定応答は評価していません。

## 再現する

`lake build NetworkPQC.DNSSEC.Algorithms.Main` を実行後、Leanで次を評価できます。

```lean
import NetworkPQC.DNSSEC.Algorithms.Main
open NetworkPQC.PQC NetworkPQC.DNSSEC.Algorithms.Scenario

#eval table
#eval (retry .ml44 0, retry .ml44 1, retry .fn512 0)
-- (5426, 65536, 2842)

#eval Sig.all.filterMap fun s => if retry s 0 ≤ 8192 then some s.name else none
-- ["ML-DSA-44", "ML-DSA-65", "FN-DSA-512", "FN-DSA-1024"]
```
