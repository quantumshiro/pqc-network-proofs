# PQC Network Proofs

Lean 4 proofs for the migration of network protocols to post-quantum cryptography.

**ネットワークプロトコルを耐量子暗号（PQC）へ段階的に移行するとき、安全性と可用性をどの条件で維持できるか**をLean 4で検証します。従来方式とPQCの併用、対応ノードの数と配置、署名サイズの増加による影響を扱います。

| Read the paper · 論文とレポート | Markdown | PDF | LaTeX |
|---|---|---|---|
| When Can BGPsec Migrate One Site at a Time? | [English](paper/report-en.md) | [Paper](output/pdf/pqc-network-proofs-en.pdf) | [Source](paper/english.tex) |
| 耐量子署名への段階移行で経路広告を維持できる条件 | [日本語](paper/report-ja.md) | [技術報告](output/pdf/pqc-network-proofs-ja.pdf) | [原稿](paper/main.tex) |

**Try it offline**　[Download the repository](https://github.com/quantumshiro/pqc-network-proofs/archive/refs/heads/main.zip), extract it and open `paper/index.html`. Read either paper, [compare adoption rates](paper/survey.html), [try a large rollout](paper/scale.html), [test service coverage](paper/services.html), [compare five protocols](paper/dependence.html), [vary shared inputs](paper/shared.html), [plan changes](paper/explorer.html) or [check a schedule](paper/inspect.html) without TeX, Lean or a server. [Results and reproduction](paper/README.md) · [Review notes](paper/review-en.md)

**導入率を比べる**　[比較画面を保存](https://github.com/quantumshiro/pqc-network-proofs/raw/refs/heads/main/paper/survey.html)して「署名者の一部が判明」を選びます。署名者を2 AS追加すると、1 ASの停止に耐えるのは上段で6通り中5通り、下段では6通り中3通りです。追加数を変えたり、自分の入力でも比較できます。[定理と図](paper/report-ja.md#sec-known)・[入力形式とLeanでの再検査](paper/data/README.md#survey)

**必要な追加数を調べる**　「配置の95%で成立」を選ぶと、1,000 ASで3種類の経路構成を比較できます。目標を95%から100%に変更して、全配置で保証するために何AS必要か調べられます。これは追加先の組合せの割合です。[図と証明](paper/report-ja.md#sec-shares)・[再現手順とCSV](paper/data/README.md#shares)

**署名者の追加順と停止確率を変える**　[確率モデルを保存](https://github.com/quantumshiro/pqc-network-proofs/raw/refs/heads/main/paper/probability.html)し、ブラウザーで開きます。6 ASの合成例で、候補が残る確率99.75%に必要な追加数が1、2、3、達成不可に分かれる理由を調べられます。[日本語](paper/report-ja.md#sec-probability)・[English](paper/report-en.md#sec-probability)・[再現用データ](paper/data/README.md#probability)

**大規模な移行を試す**　[2群のどちらを先に進めるか](paper/report-ja.md#sec-scale)は、代替経路に必要な署名者の組合せで変わります。[自分の経路をLeanで計算する](paper/data/README.md#groups)ほか、[約100万ASで全サービスが同時に成立する確率](paper/report-ja.md#sec-services)と、[ほかの5プロトコルで条件の重なりが及ぼす影響](paper/report-ja.md#sec-response)、[100万ASで上流を共有する例](paper/report-ja.md#sec-shared)を[日英の計算画面](paper/README.md#try)で試せます。

**切替計画を作る**　[計画画面を保存](https://github.com/quantumshiro/pqc-network-proofs/raw/refs/heads/main/paper/explorer.html)してブラウザーで開きます。「2つの閉路」を選び、併記できる拠点をAからBへ入れ替えると、台数が同じでも移行の可否が変わります。[配置の定理](paper/report-ja.md#sec-provision)・[日程の検査](paper/README.md#verify)・[グラフ別CSV](paper/data/README.md)・[点検記録](paper/review-ja.md)

**日程を調べる**　[検査画面だけを保存](https://github.com/quantumshiro/pqc-network-proofs/raw/refs/heads/main/paper/inspect.html)して「配送の遅れ」を選び、ID 4の切替時刻を2から3に変更すると、遅延の条件を満たします。5,000拠点の例や[自分のデータ](paper/data/README.md#inspect)でも試せます。

| 対象 | 検証内容 |
|---|---|
| [PQCの方式別比較](docs/algorithms.md) | 署名17方式、鍵交換、共通方式が残る最低対応数、1系統を停止できる条件 |
| [プロトコル共通のモデル](NetworkPQC/Core) | 方式の切替、認証情報の更新、複数ノードの状態遷移、処理負荷 |
| [実装率・使用率・必須率](docs/adoption.md) | 量子計算機を持つ攻撃者を想定した受理の安全性、保護経路を確保できる割合、部分導入で悪化する条件 |
| [必要台数と配置](docs/thresholds.md) | 経路を維持できる最小配置、同時停止の許容数、投票型の承認に必要な参加者数 |
| [最小同時切替台数](docs/migration-waves.md) | 設定変更の順序、対象までに必要な台数、配送遅延による併記・保留の最小期間 |
| [BGPsec・RPKI](docs/model.md) | 経路の署名生成、受信、選択、起点の権限と経路の由来 |
| [BGPsecの接続別移行](docs/bgp-sessions.md) | 送受信の方向とIPv4・IPv6の違い、従来署名を外せる最小変更件数 |
| [DNSSEC](docs/dnssec.md) | 信頼点からの委任、署名サイトの位置、キャッシュの再検証、応答サイズとTCPによる再試行 |
| [TLS 1.3](docs/tls.md) | 同じ接続でハイブリッド鍵交換とサーバー認証を満たす件数、受理条件の強化で失う接続数 |
| [TLS 1.3の再開](docs/tls-resumption.md) | 元の認証を引き継ぐ条件、チケットの再発行、0-RTTの重複受理 |
| [QUIC](docs/quic.md) | 経路ごとのアドレス検証前の送信上限、追加で受信すべき最小バイト数、TLSの選択との関係 |
| [IKEv2](docs/ikev2.md) | 初期IKE SAでの追加鍵交換の完了、相手認証との関係、必要な往復数 |
| [SSH](docs/ssh.md) | 方式の選択順、ホスト鍵の認証、再鍵交換の方向、全組を接続できる最小追加対応数 |

[6プロトコルの比較](docs/architectures.md)には、それぞれが保証する性質、条件、対象外の範囲をまとめました。BGPsecでは実験用の署名形式とバイト列まで検証します。他の5つでは、PQC移行の判断に関わる部分に絞って状態や集合をモデル化しました。

[再現手順](docs/reproduction.md)でビルドすると、[6プロトコルの合成例](examples/Protocols.lean)を一度に実行できます。

```sh
lake env lean --run examples/Protocols.lean
```

## PQCの方式を変えると何が変わるか

3拠点を結ぶ2接続で、各接続が8区間のBGPsec広告を扱う合成例です。IPv4 /24を1件、追加属性2,000 B、上限65,535 B、切替前の署名は各区間72 Bとします。下表は、両端の設定が異なるときは両署名の併記を必要とし、同時の変更は一括反映、配送遅延はゼロとした場合です。

| 切替先 | 切替後 | 切替前後を併記 | 必要な切替 |
|---|---:|---:|---|
| ML-DSA-87 | 39,292 B | 40,047 B | 1拠点ずつ可能 |
| SLH-DSA-128s | 65,124 B | 65,879 B | 3拠点を同時に反映 |
| SLH-DSA-128f | 138,980 B | 139,735 B | 切替後も上限超過 |

[この例の証明](NetworkPQC/Examples/Algorithms.lean)では、FIPS 204と205の15方式のうち一括反映で5方式が候補に残ります。ML-DSAかSLH-DSAのどちらかを一括停止しても共通の切替先を残すには、**事前に方式をそろえれば各拠点2方式、各拠点の対応数だけから保証するなら15方式すべて**が必要です。途中の変更が一部でも先に見える条件では、候補がML-DSAだけになり、1系統の停止には対応できません。

[旧受信側が新署名だけでも受け入れる場合](paper/report-ja.md#sec-policy)は、SLH-DSA-128sでも送信側から順に切り替えられます。最大遅延が2なら切替時刻は0、2、4です。併記が上限内に収まる場合には[別の結論](paper/report-ja.md#sec-bridge)になります。切替前に従来署名だけで通る広告には、耐量子署名の検証を前提とする保証は及びません。

[比較の条件と証明](docs/algorithms.md)　｜　[比較画面をダウンロード](https://github.com/quantumshiro/pqc-network-proofs/raw/refs/heads/main/docs/algorithms-lab.html)　｜　[署名方式のCSV](examples/algorithm-results.csv)　｜　[IKEv2のCSV](examples/ikev2-results.csv)　｜　[SSHのCSV](examples/ssh-results.csv)

```sh
lake env lean --run Tools/Waves.lean --compare examples/algorithms.json
lake env lean --run Tools/Algorithms.lean --csv
```

[DNSSECの鍵更新](docs/dnssec-algorithms.md)、[TLSの証明書チェーン](docs/tls-algorithms.md)、[QUICの応答上限](docs/quic-algorithms.md)、[IKEv2の断片化](docs/ikev2-algorithms.md)、[SSHの鍵交換と方式停止](docs/ssh-algorithms.md)にも、方式ごとの境界と再現例があります。FN-DSAは草案の長さ、HQCは仮想的な通信量の試算に限ります。

## 最初の検証対象となるBGPsecとRPKI

BGPsecはAS（自律システム）間の経路広告に署名します。資源公開鍵基盤（RPKI）は、広告権限やルーター鍵の検証に使います。

[主定理 `migration_from_packets`](NetworkPQC/BGP/MainResult.lean) は、あるASが耐量子署名を必須にした後の**任意の有限な操作列**を扱います。入力は実験用の正規形式を検査する受信器に渡す任意のバイト列です。そのASが保護対象の経路表から経路を選んだとき、次の条件が成り立ちます。

- その経路を載せたUPDATEの元のバイト列が受信履歴に存在し、選択時点の検証情報でも受理されます。
- 広告元のASは、そのIPプレフィックスを広告する権限を持ちます。
- 経路中の誠実な各ASは、その時点の経路部分と宛先プレフィックスを、署名に指定された次のASへ広告する意思を示しました。
- 経路には受信AS自身が含まれません。耐量子署名は全区間にそろい、広告の長さは受信側の上限以内です。

この保証は**条件付き**です。信頼の起点、発行者の委任規則、認証情報の更新、署名鍵の管理、検証に成功した署名と署名記録との対応が必要です。従来方式の暗号学的な安全性は主定理の前提に含めていません。[前提と証明の読み方](docs/model.md)で、各条件と外部に残る検証責任を説明します。

## 同じPQC導入率でも結果はどう変わるか

5 ASの合成例では、実装率80%、使用率60%、必須率20%に固定しても、次の3つの結果が生じます。[Leanの反例](NetworkPQC/Examples/Adoption.lean)では署名を生成したAS数も2に固定しました。

| 配置 | 対象の受信ASでPQCを必須にできているか | PQC必須を仮定した候補に署名者がそろうか |
|---|---|---|
| 必要な署名ASと受信ASに導入 | はい | はい |
| 署名したASの1つが経路外 | はい | いいえ |
| 必須化したASが別の場所にある | いいえ | はい |

**すでに署名したASを固定する場合**の[6 ASの例](examples/known-signers.json)では、追加先を選べば1 ASで足ります。追加した数しか分からない場合は、最初の署名者が1と4なら3 AS、2と4なら4 ASが必要です。[必要十分条件と最小数の証明](NetworkPQC/Threshold/KnownSigners.lean)と[配置数の証明](NetworkPQC/Threshold/Completions.lean)は、実装済みでも検証だけを行うASを除外できるモデルです。経路が残ることと受信側でPQCを必須にすることを別々に検査します。

**どの確率を求めるか**　同じ例の上段で、任意の1 ASの署名停止に耐えられる追加先は4通り中2通りです。AS 2、3、5、6が次に加わる確率を順に45%、35%、10%、10%とすると、この条件を満たす確率は80%です。観測期間中にAS 1と4の署名だけがそれぞれ独立に1%の確率で停止し、追加順と停止も独立なら、候補が残る確率は99.792%です。追加順と停止の関係が分からなければ、同じ二つの分布で99%から99.99%まで変わり得ます。これらは設定した確率に基づく可用性の値です。[経路の由来の保証](paper/report-ja.md#sec-safety)には受信方針や信頼情報などの前提があります。

[研究結果](docs/adoption.md)と[数式・入力形式](docs/adoption-methods.md)には、導入先を選べる場合、どの配置でも保証する場合、一様に配置する場合を分けて記載しました。[比較ページ](docs/adoption-lab.html)はファイルを保存してブラウザーで開けます。設定を変えて、署名者の同時停止も試せます。

```sh
lake env lean --run Tools/Adoption.lean json examples/known-signers.json
lake env lean --run Tools/Adoption.lean json examples/adoption.json
lake env lean --run Tools/Adoption.lean plan examples/adoption.json
lake env lean --run Tools/Adoption.lean sample 5 4 3 2 1 2 1 0
lake env lean --run Tools/Adoption.lean votes 100 90 80 80 67 5
```

**PQC必須**とは、受信者がPQC側の検証に成功した広告だけを受理する方針です。従来署名も合わせて求める場合を含みます。受信方針の保証だけなら、配置を選べる場合は保護対象の受信ASすべてで必須化します。必須化の場所がまったく分からず、指定した受信ASについてどの配置でも保証する場合は、母集団全体で必須化が必要です。経路の可用性には別途署名者の配置が関わります。

## PQCは何台で必須にすればよいか

[BGPsecの配置の定理](NetworkPQC/BGP/Placement.lean)と[投票型の承認の定理](NetworkPQC/Threshold/Ballots.lean)では、必要な台数を決める条件が異なります。

- **BGPsec** では、必要な経路上の各ASがPQC署名でき、各区間で広告を受理できることが必要です。例えば更新対象が4 ASで、条件を満たす候補に必要な集合が `{1, 2}` と `{3, 4}` なら、更新先を選べる場合は最少2 ASです。どのASから更新しても少なくとも1経路を残すには3 ASが必要です。全候補に共通するASが1つでも未対応なら、ほかの導入率が高くても経路を失います。PQC必須の受信者は不完全な署名列を拒否します。
- **固定メンバーの投票**では、全 $n$ 台から $q$ 票を集める方式を扱います。PQC署名を必須にする $m$ 台のうち最大 $f$ 台の不正を許し、残りの従来方式の票は信頼しないとします。矛盾する2件の承認を防ぎ、誠実なPQC票だけで定足数に達し得る必要十分条件は $m\ge f+\max(2(n-q)+1,q)$ です。異なるIDごとに1票を数え、同じ決定について誠実なIDが二重投票しないと仮定します。
- **100台中67票、最大5台の不正**なら、各承認に誠実なPQC票が1票以上入る境界は39台、矛盾防止と定足数確保の両方には72台が必要です。80台が必須化済みなら、さらに8台まで同時に必須化の対象から外せます。承認に必要な人数がいることは、通信の到達や合意の完了までは保証しません。

[台数と配置の証明・計算例](docs/thresholds.md)では、任意の配置、無作為な配置、切替前後のメンバーの重なり、同時停止数を区別します。`reserve` は複数宛先の予備を含む最小の更新先を返します。`window` は誤受理確率の上界を指定した場合に、その予算と到達性を両立できる台数を求めます。ビルド後に自分の条件で計算できます。

```sh
lake env lean --run Tools/Plan.lean quorum 100 67 5 80
lake env lean --run Tools/Plan.lean routes 4 1,2 3,4
lake env lean --run Tools/Plan.lean reserve 5 1 '1|2|3' '2|3|4'
lake env lean --run Tools/Plan.lean separate 100 10 3 2
lake env lean --run Tools/Plan.lean help
```

## 何台を同時に切り替える必要があるか

同時に変更しなければならない最小台数は、端点の混在可否から作る依存グラフの**最大の強連結成分の大きさ**です。開始・完了状態が有効で、各台を1回だけ変更し、同じ回の設定を一括で反映できる場合の結果です。反映途中の任意の状態も許容するには、相互依存する異なるノードがないことが必要です。

5 ASの[合成例](NetworkPQC/Examples/Waves.lean)では、従来署名で1,702 B、PQC署名で4,050 B、併記で4,147 Bの広告を使います。上限4,096 Bの接続が2本続くと、先頭3台が相互に依存します。先頭から1本、2本と受信上限を拡張すると、最小同時切替台数は **3台 → 2台 → 1台** と変わります。

[計画と安全性を結ぶ定理](NetworkPQC/BGP/Certified.lean)は、検査済みの切替順で全広告が受理され、切替後の由来の保証を維持できる条件を示します。[5 ASの具体的な計画](NetworkPQC/Examples/Certified.lean)は、依存関係の証拠と最初の3台の切替をLeanカーネルで検査します。

[比較ページ](docs/waves-lab.html)を保存して開くと、接続ごとの上限・併記の可否・切替対象を変えられます。[判定条件と証明](docs/migration-waves.md)では、切替前に送った広告が切替後に届く場合も扱います。[接続台帳の検査](docs/bgp-sessions.md)では、IPv4とIPv6で方針が異なる場合に、従来署名を外すための変更先を計算します。

```sh
lake env lean --run Tools/Waves.lean examples/waves.json
lake env lean --run Tools/Waves.lean --guard 10 13 1 4 examples/waves.json
```

## BGPsecの移行方針

[RFC 8205 §5.2](https://www.rfc-editor.org/rfc/rfc8205.html#section-5.2) では、対応する署名ブロックのうち1つが有効ならBGPsecのパス検証に合格します。**この結果だけでは耐量子署名の検証成功を意味しません**。[Leanで検査した反例](NetworkPQC/Examples/Scenarios.lean)には、従来側だけが有効な二重署名と、移行前の経路が再検証なしで残る場合があります。

本プロジェクトでは、RFCの検証結果とローカルの経路採用方針を分けます。以下は本プロジェクトが提案する3段階です。各方式は署名列全体と、対応する信頼情報からの起点検証を必要とします。

| 受信者の段階 | 従来方式のみの広告 | 両方式の広告 | 耐量子方式のみの広告 |
|---|---|---|---|
| `legacy` 従来署名を要求 | 可 | 可 | 不可 |
| `dual` 両署名を要求 | 不可 | 可 | 不可 |
| `pqOnly` 耐量子署名を要求 | 不可 | 可 | 可 |

表の「可」は、内容・署名・認証情報・長さの検査がすべて成功する場合です。署名のないBGPは全段階で保護対象外です。移行時は経路表を再検証し、失敗した経路を除去します。経路がなくなる可能性はあります。[移行手順と反例](docs/rollout.md)に段階ごとの判断材料を示します。

### 署名を維持して送れる長さ

耐量子署名規格[ML-DSA（FIPS 204 表2）](https://nvlpubs.nist.gov/nistpubs/fips/nist.fips.204.pdf)のパラメータを暗号検証ライブラリ[VCVio](https://github.com/Verified-zkEVM/VCVio/tree/72d5a06854a24492ca40b65f7c91b65c7023057a)から読み込みました。次の数値は[Leanが計算・証明した上限](NetworkPQC/BGP/Profiles.lean)です。IPv4の `/24` を1件、追加属性なし、従来署名を1区間72バイトとする例です。区間数は署名する経路セグメント数を表します。

| 方式 | 署名1個のバイト数 | 通常4,096バイトでの最大区間数（耐量子のみ／両方式） | 拡張65,535バイトでの最大区間数（耐量子のみ／両方式） |
|---|---:|---:|---:|
| ML-DSA-44 | 2,420 | 1 ／ 1 | 26 ／ 25 |
| ML-DSA-65 | 3,309 | 1 ／ 1 | 19 ／ 19 |
| ML-DSA-87 | 4,627 | 0 ／ 0 | 14 ／ 13 |

例えば26区間をML-DSA-44だけで署名すると63,700バイトです。移行中に従来署名を併記すると66,147バイトになり、[拡張上限](https://www.rfc-editor.org/rfc/rfc8654.html#section-4)も超えます。**移行前後には届く経路が、併用期間だけ届かない**条件を示す例です。実網の経路分布や処理時間の測定値ではありません。

### 受信バイト列と複数ノードの検証

[ML-DSAの送受信](NetworkPQC/BGP/Sender.lean)と[SLH-DSA全12方式の送受信](docs/slh-sender.md)に関する定理は、受信側の鍵登録や広告権限などが整ったとき、PQC単独広告を受理できることと、全区間の署名生成が成功して広告が上限に収まることが同値だと示します。

[受信から選択までの定理](NetworkPQC/BGP/Ingress.lean)では、外部で与える宛先とピアの組に対して入力を検査し、失敗した場合はその組の古い候補を取り除きます。[バイト列からの受理定理](NetworkPQC/BGP/Reader.lean)は、追加属性なし・次ホップ1個などに限定した正規形式について、検査に合格した広告を符号化すると正確に読み戻せることと、受理したバイト列は必ずその形式になることの両方を示します。[複数ノードの確率定理](NetworkPQC/BGP/TraceRisk.lean)は、移行後に危険な経路が選ばれる事象を、信頼情報・記録の前提を失う事象と、鍵別の署名実験の成功確率の和で上から抑えます。鍵ごとの実験で観測結果の分布を再現できることが必要です。

## 再現方法

Git、Leanのバージョン管理ツールElan、Python 3を使います。`lean-toolchain` でLean 4.37.0を指定し、依存先のリビジョンを `lake-manifest.json` に固定しています。初回は依存先とビルド済みキャッシュを取得するネットワーク接続と、数GB以上の空き領域が必要です。

```sh
git clone https://github.com/quantumshiro/pqc-network-proofs.git
cd pqc-network-proofs
lake exe cache get
python3 scripts/check.py
```

検査は `lake build`、全モジュールの公理依存監査、Leanカーネルによる証明の再検査を順に行います。キャッシュ取得に失敗しても、依存ソースを取得できれば通常のビルドが可能です。

ML-DSAの双方向署名テスト、従来方式との併用テスト、[SLH-DSAの相互運用テスト](docs/interop-slh.md)を行う場合は、ML-DSAの3方式、SLH-DSAの12方式、コンテキスト指定、ECDSA P-256に対応したOpenSSLを用意します。

```sh
python3 scripts/check.py --interop
```

SLH-DSA全12方式で、Leanが生成した署名をOpenSSLで検証する場合は、次の追加テストも実行します。

```sh
python3 scripts/emit_slh.py --native --all
```

テストはローカルの一時ディレクトリで動作します。外部のルーターへ広告を送信しません。署名テストの詳細と検証済み環境は[再現手順](docs/reproduction.md)に記載しています。

## 読む順序

1. [文献調査と仕様の対応表](docs/evidence.md)で、標準・研究結果・本プロジェクトの判断を区別します。
2. [数理モデルと定理](docs/model.md)で、受理、広告意思、署名対象の一意性、暗号実験、作業量の定義を追います。
3. [移行手順と具体例](docs/rollout.md)で、部分導入、失効、容量不足、撤回後の再送を確認します。
4. [必要台数と同時離脱数](docs/thresholds.md)で、BGPsecと投票型の承認の違いを調べます。
5. [3つの導入割合と経路保護](docs/adoption.md)で、同じ導入率でも安全性や可用性が変わる原因を調べます。
6. [接続単位の移行](docs/bgp-sessions.md)と[最小同時切替台数](docs/migration-waves.md)で、変更する場所と順序を検討します。
7. [他のネットワークアーキテクチャへの拡張](docs/architectures.md)で、再利用できる定理と新たに必要な前提を確認します。

[共通部分](NetworkPQC/Core)は経路プロトコルに依存しません。[BGP固有の実装](NetworkPQC/BGP)は、IPv4・IPv6ユニキャストの外部BGP（eBGP）を扱います。実験用の署名方式識別子とコンテキストを使っています。実運用の標準プロファイル、実ルーターのパーサーとの等価性、インターネット全体の収束性、転送経路、署名の鮮度、量子攻撃者に対するML-DSAそのものの安全性は証明範囲外です。
