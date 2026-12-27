# PQCの方式を変えると何が変わるか

**同じ経路でも、選んだ署名方式で「1拠点ずつ切替可能」「全拠点を同時に切替」「切替後も送信不可」に分かれます。** また、全拠点がPQCに対応済みでも、全員が使える方式が1つもない場合があります。

- [比較画面のHTMLをダウンロード](https://github.com/quantumshiro/pqc-network-proofs/raw/refs/heads/main/docs/algorithms-lab.html)してブラウザーで開くと、BGPsec・DNSSEC・TLS 1.3・QUIC・IKEv2・SSHの条件を変更できます。[リポジトリ内のファイル](algorithms-lab.html)だけで動作します。
- [比較結果のCSV](../examples/algorithm-results.csv)は署名17方式 × 証明書チェーン2種類 × QUICの鍵共有条件7種類の238行です。BGPsecとDNSSECの欄は、同じ署名方式なら各行で同じ値になります。
- [IKEv2のCSV](../examples/ikev2-results.csv)は追加鍵交換6方式と認証本文4種類の24通りです。[断片化の合意](ikev2-algorithms.md)と、メッセージごとの断片数、初期SA全体のデータグラム数を別々に設定できます。
- [SSHのCSV](../examples/ssh-results.csv)はクライアントの優先順に並べた6方式です。両端の対応方式、方向別の予算、停止する系列、複合ホスト署名の有無を変え、[交渉で選ばれる方式](ssh-algorithms.md)を確認できます。

ここでいう「方式」は、ハッシュ関数やパラメータを含む1つの識別名です。署名と鍵共有には別の方式を使います。比較対象は配置、通信量、方式の一致、検証成功時の保証です。暗号強度の優劣や量子計算に対する困難性は評価していません。

## 1. 同じ3拠点で切替先だけを変える

AとB、BとCの間で、それぞれ独立した経路広告を扱います。各広告は8区間、IPv4 /24を1件、追加属性2,000 B、拡張上限65,535 Bです。切替前は従来署名を各区間72 Bと仮定して2,852 Bです。上流の署名鍵は準備済みで、3拠点は送信形式と受信方針を変更します。3拠点という数と経路の8区間は別の量です。

| 切替先 | 切替後のUPDATE | 両方式の併記 | 必要な最小同時数 | 変更が一部だけ見えても成立 |
|---|---:|---:|---|---|
| ML-DSA-44 | 21,636 B | 22,391 B | 1拠点 | はい |
| ML-DSA-65 | 28,748 B | 29,503 B | 1拠点 | はい |
| ML-DSA-87 | 39,292 B | 40,047 B | 1拠点 | はい |
| SLH-DSA-128s（SHA2またはSHAKE） | 65,124 B | 65,879 B | 3拠点 | いいえ |
| SLH-DSA-128f（SHA2またはSHAKE） | 138,980 B | 139,735 B | 不可能 | いいえ |

128sでは切替後に411 Bの余裕があり、併記には344 B足りません。片側だけ切り替えた時点では必要な署名が合いません。この制約がAとB、BとCの両方で生じ、3拠点が同時に動く必要があります。一括反映できても途中状態が外から観測されるなら、この例での配送維持は保証できません。

[合成例の証明](../NetworkPQC/Examples/Algorithms.lean)に加えて、同じ条件の接続が一直線に並ぶ任意の長さについて、[`Line.work_iff` と `Line.partial_iff`](../NetworkPQC/BGP/Algorithms/Line.lean) がこの二分を示します。両端の状態が成立し、すべての接続で混在状態を許せば1拠点ずつ切替可能です。混在できないときは全拠点の切替時刻が等しくなります。一般のグラフや接続ごとに条件が異なる場合は[依存関係の強連結成分](migration-waves.md)で決まります。

### PQCから別のPQCへ移るとき

同じ8区間で追加属性をゼロにすると、ML-DSA-44単独は19,636 B、SLH-DSA-128s単独は63,124 Bです。2方式を載せると82,663 Bになり、拡張上限を超えます。従来署名72 Bから同じ128sへ移る場合は併記可能です。

さらに、5区間でSLH-DSA-SHA2-128sからSLH-DSA-SHAKE-128sへ変更すると、どちらも単独では39,472 Bですが、併記すると78,865 Bです。同じ方式を維持する場合は既存の1ブロックだけで済みます。長さから署名方式を推定するとこの差を見落とします。

[`Shrinks.optima`](../NetworkPQC/BGP/Algorithms/Schedule.lean) は、他の条件を固定してより小さい署名へ変えたときの単調性を証明します。元の候補への切替前後が成立し、その候補がどの接続でも実際の方式変更であれば、最小同時数は増えず、先に切替が必要な拠点集合も拡大しません。署名者、鍵登録、受理方針も変わる比較にはそのまま使えません。

## 2. 全拠点が対応済みなら共通方式はあるか

3拠点がそれぞれ `{A,B}`、`{B,C}`、`{A,C}` に対応しているとします。実装率は100%で、どの2拠点にも共通方式がありますが、3拠点全員が使える方式はありません。各拠点を `{A,B}` にそろえると、同じ対応数のまま全員に共通する方式が2個になります。

ここでは全員が同じ方式を使う運用を扱います。拠点ごとの方式数は、[PQCを実装・使用・必須化したノードの割合](adoption.md)と異なる指標です。実装済みでも無効な方式や鍵のない方式を、直ちに使える方式として数えることはできません。

### 対応数から導ける厳密な範囲

- $U$ は比較対象の全方式、$B \subseteq U$ はサイズ・方針・移行予算などの条件を満たす候補です。
- $R$ は同意が必要な参加者の集合です。各 $v \in R$ が使える方式の集合を $S_v \subseteq U$、方式数を $n_v = |S_v|$ とします。
- 共通方式は $C = B \cap \bigcap_{v \in R} S_v$、未対応の組の総数は $g = \sum_{v \in R} (|U| - n_v)$ です。

[`attainable_iff` と `realize`](../NetworkPQC/PQC/Common.lean) は次の条件を満たす任意の整数 $k$ が実現でき、これ以外の値は実現できないことを示します。

$$
\max(0, |B|-g) \le k \le |B|,
\qquad \forall v \in R,\quad k \le n_v.
$$

さらに、条件を満たす $k$ 個の任意の候補を指定し、その集合がちょうど $C$ になる配置を構成できます。各拠点の選択が独立またはランダムであるという仮定はありません。

### 方式の停止と系統の停止

高々 $f$ 方式を一斉に候補から除き、残りから1方式と切替計画を選び直せる条件を調べます。停止前から使っていた方式をそのまま維持する保証や、無停止の自動フェイルオーバーは含みません。切替元を必要とする接続は、その方式を切替期間中に使えることが別途前提です。

| 必要な保証 | 事前に方式をそろえられる | 各参加者の対応数しか分からない |
|---|---|---|
| 高々 $f$ 個の方式名が停止 | $f < \lvert B\rvert$、かつ全員が $f+1$ 方式以上に対応 | $f+g < \lvert B\rvert$ |
| 高々 $f$ 個の系統が停止 | 候補に $f+1$ 系統以上あり、かつ全員が $f+1$ 方式以上に対応 | 停止系統をどのように選んでも、残る候補数が $g$ より多い |

[系統別の定理](../NetworkPQC/PQC/Diversity.lean)では、方式名から系統への関数を任意に指定できます。共通の方式名を求めた**後で**系統を数えます。各拠点が同じ系統の別々の方式を使えても、同じ署名を処理できるとは限りません。系統の一括停止は運用上の仮定であり、独立性や同一の暗号学的性質を意味しません。

各拠点の対応数が同じで、拠点数 $r>0$、最悪の停止後に残る候補数が $b>0$ の場合、配置によらず保証するための[最低対応数](../NetworkPQC/PQC/Requirements.lean)は次の値です。$b=0$ なら全方式を実装しても達成できません。

$$
d_{\min} = |U| - \left\lfloor\frac{b-1}{r}\right\rfloor.
$$

**最初の3拠点の例**では、FIPS 204と205の15方式に絞ると、一括反映で使える候補はML-DSAの3方式とSLH-DSA-128sの2方式です。必ず全拠点で共通方式を残すには次の数が必要です。

| 停止条件 | 最悪時の候補数 | 各拠点の最低対応数（配置によらない保証） | 各拠点の最低対応数（事前調整可） |
|---|---:|---:|---:|
| 停止なし | 5 | 14 / 15 | 1 / 15 |
| 任意の1方式停止 | 4 | 14 / 15 | 2 / 15 |
| ML-DSAまたはSLH-DSAを一括停止 | 2 | 15 / 15 | 2 / 15 |

14方式ずつの場合、3拠点がそれぞれ異なるML-DSAを1方式ずつ使えない配置があり得ます。この配置で全員に共通する2方式はともにSLH-DSAなので、SLH-DSAの停止後に残る方式はありません。反対に、例えばML-DSA-44とSLH-DSA-SHA2-128sを全拠点で使えるように調整すれば、どちらか1系統が残ります。途中状態の成立まで求めるとML-DSAしか残らず、1系統停止への備えは不可能です。

[`Campaign.guaranteed_iff`](../NetworkPQC/BGP/Algorithms/Service.lean) では、役割の集合を実際の経路上の署名ASと最終受信ASに置き換えます。方式別の構成の下で、移行計画が成立し、各接続を通る安全な生成広告が存在することまで含む同値です。署名記録、誠実なASの送信規律、起点権限の信頼性を仮定します。上の3拠点の数値は方針変更の参加者についての計算です。経路上の署名者数や実際のインターネットに必要な導入率を推定するものではありません。

## 3. 署名の長さとBGPsecの容量

[PioppiniほかのHotNets論文、図1](https://netsec.ethz.ch/publications/papers/2026_hotnets_routing.pdf#page=2)は、Route Views 2の約1,816万ASパスを使って、署名方式を変えた場合のUPDATE長の分布を比較しています。以下は経路を1本指定したときの厳密な条件です。論文の観測分布は入力に使っていません。

[RFC 8205 §3](https://www.rfc-editor.org/rfc/rfc8205.html#section-3) の構造に合わせ、1ブロックが全経路セグメントに対する署名を持ちます。[§4.2](https://www.rfc-editor.org/rfc/rfc8205.html#section-4.2) は中継時に未対応のブロックを落とす条件を定めます。ここでは全経路で同じ方式を使い、併記するときは2つとも完全なブロックを用意します。[§5.2](https://www.rfc-editor.org/rfc/rfc8205.html#section-5.2) の標準の検証結果に加えて、本モデルでは局所的にPQC側の成功を求められます。

区間数 $h>0$、追加属性 $e$、切替前後の署名長 $s_0,s_1$ とします。IPv4 /24を1件の条件で、[`Work.single_bytes` と `Work.paired_bytes`](../NetworkPQC/BGP/Algorithms/Cost.lean) が示すバイト数は次の通りです。

$$
L_{\mathrm{single}}(s)=52+e+h(28+s),\qquad
L_{\mathrm{pair}}=55+e+h(50+s_0+s_1).
$$

署名ブロックには公開鍵そのものを載せません。サイズには区間ごとのSKIと署名長フィールドを含みます。以下は $e=0$、$s_0=72$ として [RFC 8654 §4](https://www.rfc-editor.org/rfc/rfc8654.html#section-4) の各上限に収まる最大区間数です。72 Bは固定の比較条件です。ECDSAの実長は変動します。

| 方式 | 生の公開鍵 B | 生の署名 B | 4,096 Bで単独／併記 | 65,535 Bで単独／併記 |
|---|---:|---:|---:|---:|
| ML-DSA-44 | 1,312 | 2,420 | 1 / 1 | 26 / 25 |
| ML-DSA-65 | 1,952 | 3,309 | 1 / 1 | 19 / 19 |
| ML-DSA-87 | 2,592 | 4,627 | 0 / 0 | 14 / 13 |
| SLH-DSA-128s | 32 | 7,856 | 0 / 0 | 8 / 8 |
| SLH-DSA-128f | 32 | 17,088 | 0 / 0 | 3 / 3 |
| SLH-DSA-192s | 48 | 16,224 | 0 / 0 | 4 / 4 |
| SLH-DSA-192f | 48 | 35,664 | 0 / 0 | 1 / 1 |
| SLH-DSA-256s | 64 | 29,792 | 0 / 0 | 2 / 2 |
| SLH-DSA-256f | 64 | 49,856 | 0 / 0 | 1 / 1 |
| FN-DSA-512（草案） | 897 | 666 | 5 / 5 | 94 / 83 |
| FN-DSA-1024（草案） | 1,793 | 1,280 | 3 / 2 | 50 / 46 |

- 長さの出典は [FIPS 204 表2](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.204.pdf#page=26)、[FIPS 205 表2](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf#page=53)、[draft-ietf-cose-falcon-07 表1](https://datatracker.ietf.org/doc/html/draft-ietf-cose-falcon-07#table-1) です。SLH-DSAの各行にはSHA2とSHAKEの2方式があります。入力名は例えば `SLH-DSA-SHA2-128s` と `SLH-DSA-SHAKE-128s` です。
- [方式一覧](../NetworkPQC/PQC/Signature.lean)は、SLH-DSAの署名長を各パラメータから計算します。[VCVioとの照合](../NetworkPQC/PQC/Reference.lean)で全17方式の鍵長と署名長を確認しました。FN-DSAでは草案のパディング済み固定長をFalconのパラメータと照合しただけです。FN-DSAを使った署名・検証やFalconとの互換性の証明はありません。
- [バイト列から安全性を導く定理](../NetworkPQC/BGP/Algorithms/Verifier.lean)は、設定した1方式のML-DSAまたはSLH-DSAで検証します。FN-DSAの検証要求は拒否します。ML-DSAとSLH-DSAに対し、拠点の設定で選択した方式を署名のコンテキストに含めます。実験用のコード `0xFB` を共有しているため、広告からの方式の自動判別はできません。PQC同士の併記はサイズ・方針の評価です。新たなBGPsec識別子や2種類のPQCブロックを処理する実装を規定しません。
- 署名の送信側では[ML-DSA](../NetworkPQC/BGP/Sender.lean)と[SLH-DSA](slh-sender.md)の前提が違います。後者は固定したVCVioの署名関数が検証可能な値を返すことを示します。[相互運用テスト](interop-slh.md)では全12方式のSLH-DSAについて、通常上限の超過と拡張上限の境界を実際の署名で確認します。逆方向にも、Leanの署名をOpenSSLで検証します。

## 4. 別のプロトコルで注目する量

| 何を変えるか | このリポジトリの合成例での結果 |
|---|---|
| [DNSSEC](dnssec-algorithms.md)で鍵の本数を増やす | 署名1個なら、同じ固定費で鍵が5個以上のときSLH-DSA-128sの応答がML-DSA-44より小さくなる。DNSKEYの更新時は署名数も増え、192fと256fでは2署名だけで65,535 Bを超える |
| [TLS 1.3](tls-algorithms.md)で中間証明書を1枚増やす | ML-DSA-44の認証メッセージ合計は6,490 Bから10,544 Bへ増える。鍵と署名に加え、証明書の他のフィールドや可変長の符号化が効く |
| [QUIC](quic-algorithms.md)で鍵共有の提示数を変える | X25519MLKEM768の単独提示でML-DSA-44認証を使うと、追加受信が276 B必要。パディングを考慮してClientHelloだけを伸ばすなら1,067 B必要。もう1方式提示する例では同じサーバー選択で3倍制限内に収まる |
| [IKEv2](ikev2-algorithms.md)の追加鍵交換を変える | 例の総データグラム数の最小値はML-KEM-512、768、1024で6、7、8個。HQCの仮想条件では10、16、24個。方向別の上限と断片化の通知を考慮する |
| [SSH](ssh-algorithms.md)でKEMを1系統停止する | 両端に共通の方式名を確かめてから系列を数える。sntrup761の現行名と旧名を別々に提示しても、同じ系列が停止すれば両方が失われる |

CSVの `hypothetical_shares` はHQCの仮想的な鍵共有サイズに付く印です。`draft` はFN-DSAの固定長の仮定を指します。両方が `false` でも、その組み合わせを各プロトコルで利用できるという意味にはなりません。例えば、QUICの `within_3x` は送信量だけの判定で、選択したグループや証明書を両端が利用できること、輻輳制御の上限まで含む判定は別途必要です。

## 5. 同じ入力で比較する

リポジトリ直下で `lake build` の後に実行します。

```sh
lake env lean --run Tools/Waves.lean --catalog
lake env lean --run Tools/Waves.lean --compare examples/algorithms.json
lake env lean --run Tools/Waves.lean --compare-json examples/algorithms.json > comparison.json
lake env lean --run Tools/Algorithms.lean --csv > comparison.csv
lake env lean --run Tools/Algorithms.lean --json > profiles.json
lake env lean --run Tools/Algorithms.lean --ikev2-csv > ikev2.csv
lake env lean --run Tools/Algorithms.lean --ssh-csv > ssh.csv
lake env lean --run Tools/Algorithms.lean --kex-json > exchanges.json
```

`Tools/Algorithms.lean` は固定条件での方式別の値を出力します。`--kex-json` はIKEv2とSSHの2表をまとめたものです。画面の「結果をCSV保存」では入力した条件と、その条件での判定も各行に記録します。

BGPsec用の `Tools/Waves.lean` では、入力の各 `feeds` に切替後の `suite` と、必要なら切替前の `fromSuite` を指定します。省略時は従来署名72 Bです。`--compare` は全接続の切替先だけを同じ候補に変更し、17回それぞれ計画を検査します。元の指定どおり個別の方式を使う場合は `--json` を使います。接続がない汎用条件だけの例は比較対象外で、`trials` は空になります。

`atomic` は一括反映、`interleaved` は任意の一部が先に見えてもよい場合です。各モードで `eligible` は保留条件と同時・累計上限を満たした15方式中の候補です。`basic`、`oneName`、`oneFamily` は全 `nodes` で共通に使うための配置によらない最低対応数です。`coordinatedFamily` は、事前に方式をそろえて1系統停止に耐えるための最低対応数です。`null` は全方式を導入しても不可能という意味です。CLIは移行前の方式と、上流の鍵や信頼情報が準備済みであると仮定します。

```lean
import NetworkPQC.Examples.Algorithms
open NetworkPQC.Examples.Algorithms
#eval [needed eight .ml87, needed eight sha, needed eight (.slh .sha2 .f128)]
#check family_threshold
#check planned_family
#check NetworkPQC.BGP.Algorithms.Campaign.guaranteed_iff
```

[計画の入力形式と証明書検査](migration-waves.md)、[全体の再現手順](reproduction.md)、[文献と規格](evidence.md)に、より詳しい前提と検査方法をまとめています。
