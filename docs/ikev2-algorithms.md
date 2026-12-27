# IKEv2 の方式別に見る追加鍵交換と UDP 断片化の境界

**ML-KEM-768 の追加鍵交換では、片側だけが断片化を通知した状態で要求だけが上限を超える場合があります。** IPv6 で 1,280 バイトの IP データグラムを許す下記の例では、暗号化した要求は 1,249 バイト、応答は 1,153 バイトです。IKE が使えるのは 1,232 バイトなので、要求が 17 バイト超過します。両側が通知すれば要求を 2 個に分け、応答は 1 個で送れます。

[既存の初期 SA モデル](ikev2.md)に、鍵交換の方式、方向別のデータグラム上限、1 メッセージ当たりの断片数と復元できる本文の上限、全往復で送るデータグラムの総数を追加しました。実際に届いたか、認証に成功したかは引き続き別に検査します。

## 部分導入で何が変わるか

初回は Curve25519、追加枠では ML-KEM-768 と `NONE` を提示します。両端が追加交換に対応し、認証は所定の保証を満たし、3 往復を許すとします。認証部分に仮定する小さな本文については下記を参照してください。

| IKE 断片化の通知 | 鍵交換に PQC を必須とするか | 選べる追加交換 |
|---|---|---|
| 開始側だけ | 任意 | `NONE` のみ |
| 開始側だけ | 必須 | なし |
| 両側、各方向 2 断片まで | 必須 | ML-KEM-768 |

[`partial_rollout`](../NetworkPQC/IKEv2/Algorithms/Main.lean) は、同じ装置台帳でも、可用性を優先して要件を緩めると PQC 鍵交換のない候補だけが残る例です。特定の実装が自動的にこの候補を選ぶとは仮定しません。

[RFC 9370 §§2.2.1–2.2.3](https://www.rfc-editor.org/rfc/rfc9370.html#section-2.2.1) に沿い、実際に選んだ追加方式ごとに `IKE_INTERMEDIATE` を 1 往復実行します。`NONE` の枠は飛ばします。[RFC 9242 §3.2](https://www.rfc-editor.org/rfc/rfc9242.html#section-3.2) の中間交換への対応と、[RFC 7383 §§2.2–2.5](https://www.rfc-editor.org/rfc/rfc7383.html#section-2.2) の IKE 断片化の合意は独立です。後者には `IKE_SA_INIT` で双方が `IKEV2_FRAGMENTATION_SUPPORTED` を通知する必要があります。

## 方式と方向による違い

各行は初回の [Curve25519](https://www.rfc-editor.org/rfc/rfc8031.html#section-3.1) に 1 方式だけ追加する合成例です。数字の組は要求、応答の順です。KE は 8 バイトのヘッダーを含む内側のペイロードです。未分割の列は外側の IKE ヘッダーと保護に必要な領域を含みます。

| 追加方式 | KE 長（バイト） | 未分割の IKE 長（バイト） | 中間交換の最小個数 | 初期 SA 全体の最小個数 |
|---|---:|---:|---:|---:|
| ML-KEM-512 | 808 / 776 | 865 / 833 | 1 / 1 | 6 |
| ML-KEM-768 | 1,192 / 1,096 | 1,249 / 1,153 | 2 / 1 | 7 |
| ML-KEM-1024 | 1,576 / 1,576 | 1,633 / 1,633 | 2 / 2 | 8 |
| HQC-1（仮定） | 2,249 / 4,441 | 2,306 / 4,498 | 2 / 4 | 10 |
| HQC-3（仮定） | 4,522 / 8,986 | 4,579 / 9,043 | 4 / 8 | 16 |
| HQC-5（仮定） | 7,245 / 14,429 | 7,302 / 14,486 | 7 / 13 | 24 |

両方向とも 16 断片、復元後の本文 32,768 バイトまでとし、初回の要求・応答と `IKE_AUTH` の要求・応答は各 1 個です。認証本文は両方向とも 256 バイトと仮定し、認証の保証水準は外部入力とします。この 256 バイトに PQC 署名や証明書を入れた想定はありません。認証方式を変える例は後述します。

- ML-KEM は [draft-ietf-ipsecme-ikev2-mlkem-09 §2.1 表 1](https://datatracker.ietf.org/doc/html/draft-ietf-ipsecme-ikev2-mlkem-09#section-2.1) の長さと [IANA の識別子 35・36・37](https://www.iana.org/assignments/ikev2-parameters) に固定しました。文書の[発行状況](https://datatracker.ietf.org/doc/draft-ietf-ipsecme-ikev2-mlkem/)と方式の登録は区別しています。
- HQC は [draft-reddy-ipsecme-ikev2-hqc-00 §§3.1–3.3](https://datatracker.ietf.org/doc/html/draft-reddy-ipsecme-ikev2-hqc-00#section-3.1) の表 2 に基づく試算です。方式 ID が未確定のため、[Lean の方式表](../NetworkPQC/IKEv2/Algorithms/Profiles.lean)では 16 ビットの範囲外の 65536・65537・65538 を内部名にしています。通信には使用できません。例の必須判定に数える方式は ML-KEM だけです。

### 初回に置く場合との違い

`IKE_SA_INIT` は暗号化ペイロードを持たず、IKE 断片化を使えません。初回のヘッダー 28 バイトと KE 以外の全ペイロード 172 バイトを仮定すると、ML-KEM-768 を初回に置いた要求は 1,392 バイトになります。`early_vs_extra` は IKE 上限 1,391 で失敗、1,392 で収容できる境界を検査します。初回を Curve25519 にして追加交換に回せば、双方が断片化を合意した例では 1,232 でも収まります。

この比較では初回に Curve25519 または ML-KEM を許し、HQC を追加枠だけに制限しました。上記の ML-KEM 草案は、UDP で PMTU 探索をせず PMTU が未知または制限される場合、ML-KEM-768 と ML-KEM-1024 を初回に使わないことを推奨しています。サイズ判定自体は PMTU の保証を調べません。

### 断片化の通知そのものが初回の上限を超える例

[`plansWithin_enable`](../NetworkPQC/IKEv2/Algorithms/Migration.lean) は、両方向のサイズと予算が同一なら、断片化を有効にしても既存の候補が消えないことを証明します。従来の分割をそのまま使えるため、データグラム総数の制限も維持できます。

現実には通知で初回の長さが変わります。`notification_cost` は、初回に ML-KEM-512 を使い、要求が 28 + 396 + 808 = 1,232 バイトに達している例です。開始側だけが [8 バイトの通知](https://www.rfc-editor.org/rfc/rfc7383.html#section-2.3)を追加すると 1,240 バイトになり、2 往復・4 個で成立していた候補が消えます。通知を追加した後の初回サイズを測る必要があります。

## 証明した境界

[RFC 7383 §2.5.1 と付録 B](https://www.rfc-editor.org/rfc/rfc7383.html#appendix-B) に沿い、例では 1,280 から IPv6 ヘッダー 40 と UDP 8 を引きます。拡張ヘッダーや非 ESP マーカーはありません。入力には経路と方向ごとにこれらを差し引いた値を使います。初回とその後で異なる上限を渡せます。

[RFC 5282 §3](https://www.rfc-editor.org/rfc/rfc5282.html#section-3) に基づき、AES-GCM で IV 8、タグ 16、任意のパディング 0、Pad Length 1 を選びました。IKE ヘッダー 28 に通常の SK ヘッダー 4 または [SKF ヘッダー 8](https://www.rfc-editor.org/rfc/rfc7383.html#section-2.5) を加え、本文以外は通常 57、断片ごとに 61 バイトです。中間交換の内側には KE を 1 個だけ入れます。

一方向の IKE 上限を $B$、断片数上限を $F$、復元する内側の本文の上限を $M$ とします。両側の通知がなければ $F=0$ とします。正の本文長 $n$ を収容できる必要十分条件は次の式です。減算の負の結果は 0 に丸めます。

$$
n \le \min\{M,\ \max(B-57,\ F(B-61))\}.
$$

- [`Path.fits_iff` と `Path.packets_iff`](../NetworkPQC/IKEv2/Algorithms/Fragmentation.lean) は、任意の長さの分割列について、条件を満たす分割の存在と最小個数を証明します。通常の SK に収まれば 1 個、分割が必要で可能なら $\lceil n/(B-61)\rceil$ 個です。例えば 1,192 は 1,171 と 21 に分かれます。
- `Path.threshold_iff` は逆に $B$ の最小値を求めます。$n\le M$ のとき、$F=0$ なら $57+n$、$F>0$ なら $\min(57+n,61+\lceil n/F\rceil)$ です。[`Transport.carries_iff`](../NetworkPQC/IKEv2/Algorithms/Profiles.lean) は両方向を合わせます。HQC-3 応答では 8 分割できても $M=8985$ では不足し、$M=8986$ で通ります。
- [`strict_needs_addKE` と `no_strict_plan`](../NetworkPQC/IKEv2/Algorithms/Planning.lean) は、初回が Curve25519 なら、両端が対応し方針が信頼する方式が追加枠で選ばれ、双方向に収まることが必須だと示します。このような共通方式がなければ、往復数の上限をいくら増やしても必須方針に合う候補はありません。
- [`mem_plansWithin_iff`](../NetworkPQC/IKEv2/Algorithms/Datagrams.lean) は、列挙結果に含まれることと、既存の認可を満たし両方の予算に収まる実行記録が存在することの同値を示します。ML-KEM-768 と HQC-3 を順に追加する例では 4 往復、総数 19 個、最大 8 断片が必要です。各予算を 1 だけ減らすと不成立になります。

普通の [UDP](https://www.rfc-editor.org/rfc/rfc768.html) を想定して $B$ を 65,527 以下、SKF の Total Fragments 欄に合わせて $F$ を 65,535 以下に制限しました。[通常の SK の長さ欄](https://www.rfc-editor.org/rfc/rfc7296.html#section-3.2)にも収まるよう、$M$ は 65,535 から SK 自体の付加部分 29 を引いた 65,506 以下としています。これはこのモデルで採用した保守的な上限です。

## 認証方式を変えた場合

両方向の認証本文に [FIPS 204 表 2](https://nvlpubs.nist.gov/nistpubs/fips/NIST.FIPS.204.pdf#page=26) の署名を 1 個ずつ加えます。署名以外の全データは各 256 バイトとし、証明書チェーンは送らない合成例です。追加方式は ML-KEM-768 のままです。

| 署名 | 認証本文 | 片方向の認証の最小個数 | 初期 SA の総数 |
|---|---:|---:|---:|
| ML-DSA-44 | 2,676 | 3 | 11 |
| ML-DSA-65 | 3,565 | 4 | 13 |
| ML-DSA-87 | 4,883 | 5 | 15 |

`auth_bottleneck` は 3 断片の上限で、追加交換は通るのに ML-DSA-65 の認証が収まらない例です。[draft-ietf-ipsecme-ikev2-pqc-auth-12 §3.2.1](https://datatracker.ietf.org/doc/html/draft-ietf-ipsecme-ikev2-pqc-auth-12#section-3.2.1) は断片化への対応と Identity ハッシュの通知を求めています。例では両側の対応と必要な通知を仮定し、署名の符号化や通知内容の検証は範囲外としました。

## 断片数と総数を変えて調べる

[比較画面](algorithms.md)のIKEv2タブで、認証、断片化の合意、1メッセージの上限、初期SAの総数上限を変更できます。[一覧の24行](../examples/ikev2-results.csv)は追加方式6種類に対し、認証本文を256バイトだけにした場合と、3種類のML-DSA署名をそれぞれ加えた場合を比較します。

各行で、1メッセージに必要な個数の最大値を $p$（`max_count`）、最小総数を $t$（`datagrams`）とします。両端が通知したときは、設定した正の断片数上限を $F$ とし、片側だけなら $F=1$ とします。総数上限を $D$ とすると、今回のサイズ条件で送れるための必要十分条件は **$p \le F$ かつ $t \le D$** です。[`Comparison.budgets_iff`](../NetworkPQC/IKEv2/Algorithms/Comparison.lean) は24通りのどの行でも、任意の正の断片数上限と任意の総数上限に対してこの条件が成り立つと証明します。実行できる場合には、上限を変えても最小総数は同じです。

たとえばML-KEM-768とML-DSA-65の組では $p=4$、$t=13$ です。両端の合意があっても、断片上限3では総数をいくら増やしても送れません。逆に断片上限を4に増やしても、総数上限12では足りません。

## 保証の範囲と再現

`strictUDP_safe` は [既存の鍵更新と認証の仮定](../NetworkPQC/IKEv2/Assurance.lean) の下で、認可された最終鍵と認証対象の保証に加え、実行記録の各方式に対応する分割列の存在を証明します。暗号方式自体の安全性や、実パケットの到達を保証するものではありません。

[RFC 9242 §3.3.2](https://www.rfc-editor.org/rfc/rfc9242.html#section-3.3.2) に従い、認証対象は断片化に依存しない完全な中間メッセージです。入力するタグ、合意、完了、認証証拠とサイズが同一の通信に対応することを仮定します。[RFC 7383 §§2.6、4](https://www.rfc-editor.org/rfc/rfc7383.html#section-2.6) の再構成や再送、断片の欠落、重複、内容や番号の照合、IP 断片化、TCP、損失確率は扱いません。方式ごとに初回の SA や通知、認証の長さが変わる場合は、各候補の値に差し替えて比較してください。

```sh
lake build NetworkPQC.IKEv2.Algorithms.Main
```

```lean
import NetworkPQC.IKEv2.Algorithms.Main
open NetworkPQC.IKEv2.Algorithms NetworkPQC.IKEv2.Algorithms.Examples
#eval compare
#eval totals
#eval signedTotals
#eval choices oneSided NetworkPQC.IKEv2.strict
#eval twoRounds 8 4 18
#eval twoRounds 8 4 19
#check mem_plansWithin_iff
#check strictUDP_safe
```
