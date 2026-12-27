# QUIC の最初の応答に収まる鍵交換とサーバー認証

**クライアントの鍵共有値が増えても、QUIC サーバーが送れる量は増えないことがあります。** 本稿の合成例では、RFC 10024 の3方式のどれを1つ提示しても、サーバーが受け取る UDP ペイロードは合計 2,550 バイトです。増えた分がパディングを置き換えるためです。一方、ServerHello は選ぶ方式により 1,290〜2,550 バイトを消費します。

同じ例で X25519MLKEM768 に加えて SecP256r1MLKEM768 も提示し、サーバーが引き続き前者を選ぶと、受信量が 3,900 バイトに増えます。ML-DSA-44 の証明書1枚と CertificateVerify を含む応答は、アドレス検証前の上限を 826 バイト超える状態から上限内に移ります。[Lean の例](../NetworkPQC/QUIC/Algorithms/Main.lean)の `extra_share` と `distribution` で両方を検証しました。

## 鍵共有値と証明書の内訳

[方式別の入力](../NetworkPQC/QUIC/Algorithms/Profiles.lean)では、[RFC 10024 §4.1](https://www.rfc-editor.org/rfc/rfc10024.html#section-4.1) と [§4.2](https://www.rfc-editor.org/rfc/rfc10024.html#section-4.2) の3つのグループを `Hybrid` で区別します。表は `key_exchange` フィールドの長さで、単位はバイトです。

| TLS グループ | クライアント | サーバー |
|---|---:|---:|
| X25519MLKEM768 | 1,216 | 1,120 |
| SecP256r1MLKEM768 | 1,249 | 1,153 |
| SecP384r1MLKEM1024 | 1,665 | 1,665 |

比較用に、[HQC 開発チームの仕様 v5.1（2026年11月9日）§4.2 表9](https://pqc-hqc.org/doc/hqc_specifications_v5.1.pdf#page=44) のカプセル化鍵と暗号文の長さを使います。[公式のサイズ表](https://pqc-hqc.org/)でも確認できます。**HQC の行は仮想的なバイト数の試算です。** 両側にそれぞれ一律 32 バイトの追加領域を仮定しました。ここで TLS グループ、暗号方式の組み合わせ、識別子、符号化方法は定めていません。`HQC.hypothetical` の返り値はサイズ計算専用の `Shares` で、グループを照合する `Framing.attempt` には渡せません。

| 入力 | カプセル化鍵 | 暗号文 | 試算のクライアント側 | 試算のサーバー側 |
|---|---:|---:|---:|---:|
| HQC-1 | 2,241 | 4,433 | 2,273 | 4,465 |
| HQC-3 | 4,514 | 8,978 | 4,546 | 9,010 |
| HQC-5 | 7,237 | 14,421 | 7,269 | 14,453 |

[TLS 1.3 の拡張の構造](https://www.rfc-editor.org/rfc/rfc9846.html#section-4.3) と [key_share の構造](https://www.rfc-editor.org/rfc/rfc9846.html#section-4.3.8) に合わせ、クライアントは拡張ヘッダー4バイト、リスト長2バイト、各項目にグループとデータ長で計4バイトを加えます。サーバーは単一の項目を返すため、追加は合計8バイトです。例えば X25519MLKEM768 だけなら拡張はそれぞれ 1,226、1,128 バイトです。

[Certificate](https://www.rfc-editor.org/rfc/rfc9846.html#section-4.5.1) と [CertificateVerify](https://www.rfc-editor.org/rfc/rfc9846.html#section-4.5.2) のうち、`Auth.bytes` は送信する証明書それぞれの公開鍵と発行者署名、最後にサーバーの署名を数えます。ローカルにある信頼アンカー自体は送信しません。発行者とサーバーが同じ方式で中間証明書がなければ、可変分は「公開鍵1個＋署名2個」です。中間証明書を1枚増やすと、その中間認証局の公開鍵と署名が各1個増えます。証明書のその他のフィールドや長さを表すオクテットの増減は別途入力します。

| 署名方式のサイズ例 | 公開鍵 | 署名1個 | 直接発行時の可変分 |
|---|---:|---:|---:|
| ML-DSA-44 | 1,312 | 2,420 | 6,152 |
| ML-DSA-65 | 1,952 | 3,309 | 8,570 |
| ML-DSA-87 | 2,592 | 4,627 | 11,846 |
| SLH-DSA-SHA2-128s | 32 | 7,856 | 15,744 |
| FN-DSA-512（草案の固定長） | 897 | 666 | 2,229 |
| FN-DSA-1024（草案の固定長） | 1,793 | 1,280 | 4,353 |

[共通の署名プロファイル](../NetworkPQC/PQC/Signature.lean)を使います。数値は [FIPS 204 表2](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.204.pdf#page=26)、[FIPS 205 表2](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf#page=53)、[draft-ietf-cose-falcon-07 表1](https://datatracker.ietf.org/doc/html/draft-ietf-cose-falcon-07#table-1) に基づきます。`fitting` は全17候補をバイト数だけで絞り込みます。各方式の TLS への登録、X.509 での利用、実装間の相互運用はこの判定の対象外です。

## 受信量が増える正確な境界

[RFC 9000 §8.1](https://www.rfc-editor.org/rfc/rfc9000.html#section-8.1) により、アドレス検証前の応答上限は同じ経路で当該接続に一意に帰属する受信 UDP ペイロードの合計の3倍です。[同 §14.1](https://www.rfc-editor.org/rfc/rfc9000.html#section-14.1) の 1,200 バイト下限を、クライアントの Initial と、受信確認を促すサーバーの Initial を含む各データグラムに適用します。Handshake だけを運ぶデータグラムにはこの下限を適用しません。

[QUIC と TLS の境界](https://www.rfc-editor.org/rfc/rfc9001.html#section-4) に沿って、TLS ハンドシェイクのバイト列を CRYPTO フレームで運びます。TLS レコードのヘッダーは加えません。[分割モデル](../NetworkPQC/QUIC/Algorithms/Packetization.lean)は1データグラムに1パケットで、異なる暗号化レベルのパケットを同居させません。UDP ペイロードの上限を $D$、毎回確保する QUIC ヘッダーやフレーム、保護用タグなどの合計を $h$、TLS データに使える部分を $u=D-h>0$ とします。$D$ は 1,200 以上です。IP と UDP 自体のヘッダーは含めません。

`Layout.pack` は先頭から $u$ バイトずつ詰め、最後のデータグラムだけを必要に応じて下限 $m$ まで埋めます。Initial では $m=1200$、Handshake では $m=0$ です。TLS データ量 $n$ に対する合計 UDP ペイロード量を $W_m(n)$ とします。空なら0です。予算 $b=qD+r$、$0≤r<D$ なら、収容できる最大の TLS データ量は次の通りです。

$$
R_m(b)=q u + \begin{cases}
\max(0,r-h) & r\ge m \\
0 & r<m
\end{cases}
$$

- `Layout.wire_le_iff` は $W_m(n)≤b$ と $n≤R_m(b)$ の同値性を証明します。
- `Exchange.credit_grows_iff` は、従来の受信量が $r_0$ のとき、新しい ClientHello 全体が $R_{1200}(r_0)$ バイトを超えた場合に限り、送信上限が増えると示します。
- `Exchange.regression_iff` は、従来の応答 $B$ が上限内でクライアントのデータが増える場合、応答の増分が $3r_0-B+3\Delta r$ を超えた場合に限り、新しい応答が上限に収まらないと示します。$\Delta r$ は実際に増えた UDP ペイロード量です。

[最初の応答の判定](../NetworkPQC/QUIC/Algorithms/Flight.lean)では、ClientHello をすべて受信してから送信を始め、送信前の累積送信量は0とします。応答の途中に追加受信もアドレス検証も挟みません。ServerHello を運ぶ Initial の合計を $I$、後続の Handshake で認証の可変分を除いた TLS データ量を $H$ とします。受信量 $r$ に対して $I≤3r$ かつ $H≤R_0(3r-I)$ なら、`authBudget` は $R_0(3r-I)-H$ を返します。それ以外は `none` です。`Exchange.auth_iff` は可変分がこの値以下であることが[既存の送受信検査](quic.md)を通る必要十分条件だと示します。予算がちょうど0の場合と、固定部分すら入らない場合を区別します。

## 合成例で見る分割の影響

ここでは $D=1350$、$h=64$、$u=1286$ とします。`key_share` 拡張以外の ClientHello は 280 バイト、ServerHello は 98 バイトです。Handshake の固定部分 $H$ は 650 バイトで、証明書の他のフィールド、TLS の各種ヘッダー、EncryptedExtensions、Finished などを含みます。証明書圧縮は使わず、すべての例で固定部分が同じと仮定します。

| 入力を1つ提示 | 受信 $r$ | 応答上限 $3r$ | サーバー Initial $I$ | 認証可変分の上限 | ML-DSA-44 直接発行で必要な追加受信 |
|---|---:|---:|---:|---:|---:|
| X25519MLKEM768 | 2,550 | 7,650 | 1,290 | 5,390 | 276 |
| SecP256r1MLKEM768 | 2,550 | 7,650 | 1,323 | 5,357 | 287 |
| SecP384r1MLKEM1024 | 2,550 | 7,650 | 2,550 | 4,194 | 696 |
| HQC-1 の試算 | 2,691 | 8,073 | 5,250 | 1,981 | 1,455 |
| HQC-3 の試算 | 5,250 | 15,750 | 10,650 | 4,194 | 696 |
| HQC-5 の試算 | 7,950 | 23,850 | 16,050 | 6,766 | 0 |

`comparison` が表の値を検証します。最終列は `Exchange.shortfall_iff` による最小の追加受信量で、その長さのパケットを実際に送れるという保証はありません。

**追加の UDP 受信量と ClientHello の増分は異なります。** X25519MLKEM768 と ML-DSA-44 の例では、応答は 8,476 バイトなので、受信量は最小 2,826 バイトです。合計 2,700 バイトまでの2データグラムでは届きません。3個目を使う最小の ClientHello は $2×1286+1=2573$ バイトです。元の 1,506 バイトからの増分は 1,067 バイトになります。これが `padding_threshold` です。応答量 $B>0$ を固定した一般形では、`Exchange.client_iff` と `Exchange.extra_client_iff` により、必要な ClientHello 全体の最小サイズは $R_{1200}(\lfloor(B-1)/3\rfloor)+1$ です。これはこの分割規則でのバイト数の条件です。

- X25519MLKEM768 の ClientHello は 1,506 バイトです。最初のデータグラムは 1,350、残りの TLS データ 220 バイトは下限まで埋めるため 1,200 となります。この2個の計 2,550 バイトには最大 2,422 バイトの ClientHello が入ります。鍵共有値が 2,132 バイトを超えて初めて受信量が増えます（`gain_threshold`）。
- 認証可変分を 4,353 バイトとする FN-DSA-1024 の合成例では、X25519MLKEM768 で上限内、SecP384r1MLKEM1024 で 159 バイト超過となります（`size_regression`）。一方、$D=1200$ なら3つの標準グループでいずれも受信 2,400、サーバー Initial 2,400、認証可変分の上限 3,894 です（`at_floor`）。
- `Framing.attempt_iff` は、提示グループに重複がなく、選択したグループの共有値が既にあり、[TLS の交渉条件](tls.md)を満たし、認証の可変分が上限内であることを照合します。単に両端を「ハイブリッド対応」にまとめると、異なるグループ同士を誤って一致と判定できます。 実際の署名方式の組が利用可能で、`supported_groups` と共有値の順序が整合していることは別途仮定します。
- `Framing.extend_shares` は、サーバーの選択、認証、その他のバイト数を固定すれば、重複しない共有値を任意の位置に追加してもこの判定の成功が保たれると示します。`Framing.all_choices_iff` は全候補の中でサーバーの共有値が最大のものを調べれば、どの候補でも通るかが分かると示します。ML-DSA-65 の例で X25519MLKEM768 と SecP256r1MLKEM768 の組はどちらを選んでも通ります。後者を SecP384r1MLKEM1024 に替えると、受信量は同じでもその選択では通りません（`choice_matters`）。

### 同じ個数でもパディングの配置で結果が変わる

[分割方法を変える証明](../NetworkPQC/QUIC/Algorithms/Bounds.lean)では、暗号化レベルごとに最小個数 $k=\lceil n/u\rceil$ を維持します。各データグラムに必要な領域 $h$ を確保し、バイト列を自由に分割し、空きにパディングを入れられるとします。`Layout.total_iff` は次の閉区間のすべての整数が合計量として実現できると示します。

$$
[\max(km,n+kh),\ kD]
$$

`Exchange.possible_iff` では受信量を最大、応答量を最小にしても入らなければ、どの分割も失敗します。`Exchange.guaranteed_iff` では受信量を最小、応答量を最大にしても入れば、どの分割も成功します。それぞれ逆も成り立ちます。X25519MLKEM768 を選ぶとき、ML-DSA-44 の例は共有値1つではどの分割でも上限を超え、2つ目に SecP256r1MLKEM768 を加えるとどの分割でも上限内です。ML-DSA-65 では2つ提示しても分割に依存します。

### 輻輳ウィンドウが先に上限になる場合

[RFC 9002 §§7, 7.2](https://www.rfc-editor.org/rfc/rfc9002.html#section-7.2) の推奨初期ウィンドウは $\min(10D,\max(14720,2D))$ です。例では 13,500 バイトです。先行する未確認データがなく、応答の全パケットが同時に未確認の状態で、確認応答、損失、鍵の破棄、回復や PTO の例外がない場合を考えます。`Exchange.capped_iff` は送信可能量を $3r$ と現在のウィンドウの小さい方に置き換えた必要十分条件です。`Exchange.saturated` はウィンドウが先に上限になると、応答を固定したままクライアントの送信量を増やしても認証予算が増えないと示します。

`window_limits` では3グループすべてを提示し、X25519MLKEM768 と ML-DSA-87 を選ぶ場合の応答は 14,426 バイトです。増幅制限の 15,750 バイトには収まりますが、推奨初期ウィンドウを超えます。HQC-5 の試算では ServerHello を運ぶ部分だけでも 16,050 バイトで、同じウィンドウを超えます。

## 再現と適用範囲

`lake build NetworkPQC.QUIC.Algorithms.Main` の後に評価できます。

```lean
import NetworkPQC.QUIC.Algorithms.Main
open NetworkPQC.QUIC.Algorithms NetworkPQC.QUIC.Algorithms.Examples
#eval standardized
#eval hypothetical
#eval (fitting (base .x25519MLKEM768) path).map NetworkPQC.PQC.Sig.name
#eval (other.offered two .x25519MLKEM768).authBudget path
#check Framing.attempt_iff
#check Exchange.guaranteed_iff
#check Exchange.capped_iff
```

[QUIC と PQC に関する Rahul ほかの実験（2026年12月版）](https://arxiv.org/abs/2612.10400v1)でも、ClientHello の共有値と証明書サイズを両方変えて影響を測っています。本稿の数値は独立した合成例です。検証対象は、指定したバイト数、分割条件、観測順序に対する上限です。実際の符号化、鍵や署名の検証、TLS 拡張の妥当性や上限、反復的な輻輳制御、受信バッファ、損失、経路 MTU の発見、攻撃耐性を証明しません。HelloRetryRequest、QUIC Retry や再送がある場合は、前の送信分と検証の時点も含めて[送受信の記録列](quic.md)で検査する必要があります。上限超過だけから追加往復数や接続失敗は決まりません。
