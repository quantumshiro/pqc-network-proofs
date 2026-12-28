# When Can BGPsec Migrate One Site at a Time?

**耐量子署名への段階移行で経路広告を維持できる条件**　2026-12-28

| Edition | Read on GitHub | Print | Source and figures |
|---|---|---|---|
| English manuscript | [Full text](report-en.md) | [PDF](../output/pdf/pqc-network-proofs-en.pdf) | [LaTeX](english.tex) · [TikZ](en/figures/) |
| 日本語技術報告 | [全文](report-ja.md) | [PDF](../output/pdf/pqc-network-proofs-ja.pdf) | [LaTeX](main.tex) · [TikZ](figures/) |

[English review notes](review-en.md) · [査読観点の点検記録](review-ja.md) · [Data guide / データの読み方](data/README.md) · [References / 文献](references.bib)

These are two presentations of the same research. The English manuscript leads with BGPsec. The Japanese report gives a more detailed walkthrough of the examples. Both include the five other protocols. The cases are synthetic and the security statements have explicit trust and signing assumptions. Neither document has undergone external peer review.

日英で節番号と説明の順序が異なります。英語論文ではBGPsecの結果を中心に据え、他の5プロトコルを付録にまとめました。日本語版では具体例の計算を詳しく追えます。どちらも外部査読前の原稿です。

## Find a result · 読みたい箇所を探す

| Question | English | 日本語 |
|---|---|---|
| Which routes have a provenance guarantee? | [Assumptions and theorem](report-en.md#sec-model) · [Quantum threat model](report-en.md#sec-evidence) | [受理の安全性](report-ja.md#sec-safety) |
| Can three deployment rates predict coverage? | [Placement and outages](report-en.md#sec-placement) | [実装率・使用率・必須率](report-ja.md#sec-adoption) |
| How many more signers would suffice? | [Partly known identities](report-en.md#sec-known) · [Six-AS example](data/README.md#known) | [確認済みのASを固定したとき](report-ja.md#sec-known)・[配置数の計算](data/README.md#known) |
| How many additions meet a target share? | [Monotonicity](report-en.md#thm-shares) · [1,000 ASes](data/README.md#shares) | [配置割合からの逆算](report-ja.md#thm-shares)・[3条件の比較](data/README.md#shares) |
| How does a probability target change the signer count? | [Two events](report-en.md#sec-probability) · [Sharp bounds](report-en.md#thm-coupling) · [Data](data/README.md#probability) | [追加順と停止確率](report-ja.md#sec-probability)・[独立性が分からない場合](report-ja.md#thm-coupling) |
| Which group should sign first? | [Group quotas](report-en.md#sec-scale) · [Your paths](data/README.md#groups) | [追加順と群間の依存](report-ja.md#sec-scale)・[入力例](data/README.md#groups) |
| What if almost a million ASes affect the result? | [Simultaneous and partial coverage](report-en.md#sec-services) · [Data](data/README.md#services) | [平均と同時成立の違い](report-ja.md#sec-services) |
| How does dependence affect five other protocols? | [Six checks](report-en.md#sec-response) · [Joint probes](report-en.md#sec-compose) | [5プロトコルの6判定](report-ja.md#sec-response)・[複数の検査](report-ja.md#sec-compose) |
| Does one shared input change the result? | [Fixed pair laws](report-en.md#sec-shared) · [One transit signer](report-en.md#sec-transit) | [DNSSECとTLSの比較](report-ja.md#sec-fanout)・[上流を共有する100万AS](report-ja.md#sec-transit) |
| Which changes must be simultaneous? | [Components](report-en.md#sec-order) · [Byte budgets](report-en.md#sec-wire) | [最小同時切替数](report-ja.md#sec-schedule)・[署名長](report-ja.md#sec-capacity) |
| Is a schedule possible by the deadline? | [Certificate](report-en.md#sec-windows) · [Four sites](report-en.md#sec-timed) | [時間帯と遅延](report-ja.md#sec-windows)・[4拠点の計算](report-ja.md#sec-timed) |
| How can I verify thousands of sites? | [Lower bound](report-en.md#sec-bound) · [Interval test](report-en.md#sec-intervals) · [A growing gap](report-en.md#sec-barriers) | [最短性の判定](report-ja.md#sec-bound)・[作業枠の競合](report-ja.md#sec-intervals)・[判定の限界](report-ja.md#sec-barriers) |
| What changes at 65,535 bytes? | [Boundary](report-en.md#sec-bridge) · [Which senders need both blocks](report-en.md#sec-provision) | [1バイトの差](report-ja.md#sec-bridge)・[併記拠点の配置](report-ja.md#sec-provision) |
| How do these placement tests relate to prior work? | [System signatures](report-en.md#sec-tail) · [Fault-tolerant feedback vertex sets](report-en.md#sec-ftfvs) | [システムシグネチャ](report-ja.md#sec-tail)・[耐障害フィードバック頂点集合](report-ja.md#sec-ftfvs) |
| What if a family is unavailable? | [Profile selection](report-en.md#sec-case) | [方式の組合せ](report-ja.md#sec-case)・[系統をまたぐ停止](report-ja.md#sec-overlap) |
| What transfers to other protocols? | [DNSSEC, TLS, QUIC, IKEv2 and SSH](report-en.md#sec-protocols) | [他の5プロトコルとの比較](report-ja.md#sec-protocols) |

<a name="try"></a>

## Try the examples · 例を試す

**No installation needed.** [Download the repository](https://github.com/quantumshiro/pqc-network-proofs/archive/refs/heads/main.zip), extract it, and open `paper/index.html` locally. Each experiment and the portal have an English button. The offline articles use browser-native MathML. Keep the `assets/` directory beside the articles. Click any figure to enlarge it. Fourteen figures in each HTML edition also link to their experiment. Use the Back button to return to the text. GitHub shows HTML source when opened from the file list.

**インストール不要です。** [リポジトリ一式](https://github.com/quantumshiro/pqc-network-proofs/archive/refs/heads/main.zip)を展開して `paper/index.html` をブラウザーで開きます。Markdownの数式が読みにくければ [日本語HTML](read-ja.html) または [英語HTML](read-en.html) を手元で開けます。図を表示するため `assets/` も同じ場所に残してください。図を押すと拡大できます。日英ともに14点の図の下から計算例を開けます。ブラウザーの「戻る」で本文に戻れます。

**To compare adoption rates** open the [standalone survey](https://github.com/quantumshiro/pqc-network-proofs/raw/refs/heads/main/paper/survey.html) · [Source](survey.html). Choose **Identical rates** and select the second row. Add signer 64496 to restore the path. In the third row, require PQC on every session of receiver 64498. The path already has its signers. The receiver needs a policy change. Try **1,000 ASes** to compare targeted enforcement with a count-only guarantee. [Input, results and limits](data/README.md#survey)

**導入率の比較**には[比較画面を保存](https://github.com/quantumshiro/pqc-network-proofs/raw/refs/heads/main/paper/survey.html)して「3率が同じ」を開きます。2行目は署名者に64496を加えると候補が使えます。3行目は署名者がそろっているので、受信者64498の全接続でPQCを必須に変更します。「1,000 ASの例」では、同じ3率でも指定した2 ASのうち何件で両条件を満たせるかが変わります。[入力・結果と上限](data/README.md#survey)

**With partial signing logs** choose **Partly known signers**. At two extra signers, compare 5 of 6 choices with 3 of 6. Move the slider to three. Every choice now works in the first row. In the second, one of four still fails. Try the button to add a minimum set. [Reproduce the figure](data/README.md#known)

**署名者の一部が判明** では、追加数を2から3に増やしてみてください。1行目は4通りすべてで、2行目は4通り中3通りで1 ASの停止に耐えられます。追加先を選べる場合は、提案ボタンで署名者を1 AS増やした結果も比較できます。[図の再計算](data/README.md#known)

**To see what 95% means** choose **95% of placements**, select the middle row and click **Test the minimum above**. Of 302 eligible but unconfirmed ASes, 287 additions suffice for that target. At 301 there is still one failing choice. [Input and all 909 counts](data/README.md#shares)

**配置の95%で成立** の2行目で「この最小追加数で試す」を押します。302 ASのうち287 ASを追加すると目標に届きます。301 ASでも失敗する配置が1通りあるため、全配置で保証するには302 AS必要です。[入力と全909件の計算](data/README.md#shares)

**To vary rollout and outage probabilities** save the [standalone page](https://github.com/quantumshiro/pqc-network-proofs/raw/refs/heads/main/paper/probability.html) · [Source](probability.html). Select English. Start with one addition. Of four choices, two tolerate any one loss. The weighted order chooses one of them with probability 80%. Under independent order and losses the probability of a surviving candidate is 99.792%. Select **Always together** to see why the 99.75% target is then out of reach. [Reproduce the 20 cases and 40 extremal couplings](data/README.md#probability).

**追加順と署名停止の関係を試す**　[確率モデルを保存](https://github.com/quantumshiro/pqc-network-proofs/raw/refs/heads/main/paper/probability.html)して開きます。初期設定の目標99.75%に届くのは、追加順と停止が独立なら重み付きで1 AS、均等なら2 ASです。追加順と停止の関係にかかわらず保証するには3 AS必要です。次に「常に同時」を押すと、両方のASが同時に止まるため、全員が加わっても99%にとどまります。[前提と再現方法](data/README.md#probability)

**To try larger networks and other protocols** download any of these self-contained pages. Each uses a synthetic model. The counts and probabilities refer to the stated checks only.

**大規模な例とほかのプロトコルを試す**　次の4画面はそれぞれ単独で保存して使えます。数値はすべて合成例です。

| Save and open · ダウンロード | Try this · 操作例 | Details · 詳細 |
|---|---|---|
| [Group quotas · 2群の追加順](https://github.com/quantumshiro/pqc-network-proofs/raw/refs/heads/main/paper/scale.html) | With 151 per group, change the backup from either signer to both. Alternation now helps if group orders are independent. 群間独立で一方だけなら一群を先に埋める方が有利です。両方必要なら交互が有利です。 | [Source](scale.html) · [72 cases](data/README.md#scale) |
| [Service coverage · 同時成立](https://github.com/quantumshiro/pqc-network-proofs/raw/refs/heads/main/paper/services.html) | Compare 25 and 26 services, then try 111,111 with a 99.9% coverage target. 全件成立、99.9%以上の成立、成立割合の平均を比べます。 | [Source](services.html) · [23 sizes](data/README.md#services) |
| [Protocol checks · 5プロトコル](https://github.com/quantumshiro/pqc-network-proofs/raw/refs/heads/main/paper/dependence.html) | Raise the overlap with both input rates fixed. The DNSSEC delivery rate falls while the TLS agreement rate rises. 二つの条件が重なる確率だけを変え、各判定の動きを見比べます。 | [Source](dependence.html) · [Inputs](data/README.md#response) |
| [Shared inputs · 共通の設定](https://github.com/quantumshiro/pqc-network-proofs/raw/refs/heads/main/paper/shared.html) | Compare ten DNSKEY deliveries, then choose BGPsec at 24, 25 and 111,111 services. ゾーンの状態や上流の署名者を共有した場合と、各回で選び直す場合を比べます。 | [Source](shared.html) · [49 cases](data/README.md#shared) |

**For a proposed schedule** use the [standalone inspector](https://github.com/quantumshiro/pqc-network-proofs/raw/refs/heads/main/paper/inspect.html) · [Source](inspect.html). Choose **Late delivery**, then **Issues only**. Move site 4 from index 2 to 3 to satisfy the delay constraint. For the 5,000-site chain, find site 5000 and move it one tick earlier to see why a larger batch would not help. [Input format, limits and exports](data/README.md#inspect)

**指定した日程の検査**には[検査画面だけを保存](https://github.com/quantumshiro/pqc-network-proofs/raw/refs/heads/main/paper/inspect.html)して開きます。「配送の遅れ」で「違反箇所のみ」に絞り、ID 4の切替時刻を2から3に変えると、遅延の条件を満たします。「5,000拠点の直列」で末端のID 5000を検索し、時刻を1つ早めると、同時切替枠を増やしても短縮できない理由が分かります。[入力の形式と上限、出力](data/README.md#inspect)

**To find a schedule for three or four sites** open the planner. **3〜4拠点の最短案を探す**には計画画面を使います。

[Download the planner alone / 計画画面だけを保存](https://github.com/quantumshiro/pqc-network-proofs/raw/refs/heads/main/paper/explorer.html) · [Source](explorer.html)

| Example · 例 | Change one input · 一つだけ変えてみる | Expected result · 結果 |
|---|---|---|
| Three senders · 3送信者が集中 | Increase `k` from 2 to 3. | The earliest final index falls from 3 to 2. 最終時刻が3から2へ。 |
| Paired blocks · 3拠点で併記 | Select partial visibility, then change extra bytes from 1,657 to 1,656. | All mixed states become admissible. 1バイト減ると部分反映も可能。 |
| Sender first · 送信側を先行 | Increase `D` from 2 to 3 while `H=4`. | The earliest indices become 0, 3, 6. 期限に2刻み不足。 |
| Two cycles · 2つの閉路 | Move permission to pair from A to B alone. | A and C still conflict. 同じ1拠点でも可否が変わる。 |
| Two cycles · 2つの閉路 | Apply the minimum set for one possible loss. | A, B and C suffice with replanning. 台数しか分からなければ4拠点必要。 |

**Open saved JSON** restores a single three- or four-site plan and compares the saved times with the earliest schedule. Adjust the inputs to see which saved times cease to work. **Restore file settings** resets to the last valid file. The editor preserves numeric IDs when saving. The plan JSON records the effective latest time at each site, after applying H. With older files it uses the largest effective latest time as H and the first feed's delay as D. It preserves the other effective bounds as overrides.

**保存したJSONを開く** で3〜4拠点の日程を読み戻せます。現在の条件で保存時刻が使えるかを表示し、画面上部の最短案と比較できます。読み込みは端末内で行います。保存するのは再計算した案です。元の条件に戻すには「読込時の条件に戻す」を押します。画面で扱うのは自己接続のない単独の計画で64 KiBまでです。日程の配列や自己接続にはLeanの検査コマンドが使えます。

The matrix sends from rows to columns. A site switching at index `i` uses the new rule from tick `i+1`. Even isolated sites must switch. The results count delivery of the specified independent advertisements. A pre-cutover receiver can still accept classical-only evidence. The provisioning panel changes the order after a loss. A downloaded JSON contains one concrete schedule for the currently selected senders.

行が送信側、列が受信側です。時刻0から数え、切替の次の時点で新設定を使います。併記を許可した送信拠点が新旧両署名を実際に送れるのは、上限に収まる場合です。実装・使用・必須の3率は [導入率の画面](survey.html) で別に調べられます。併記拠点の割合からPQCの安全性は判定できません。

<a name="verify"></a>

## Check a saved schedule · 保存した切替計画を検査する

Run from the repository root. For a new checkout first obtain the pinned dependencies with Elan, Git and Lake. See the [environment guide](../docs/reproduction.md). The example has three senders and one receiver. The file format and exit statuses are documented in the [data guide](data/README.md#plan).

```sh
lake exe cache get
make -C paper verify
make -C paper verify FILE="$HOME/Downloads/bgpsec-plan.json"
```

`make -C paper verify` checks [the included example](data/star.json) by default. Use the last command with your downloaded file. Relative paths start from `paper/`. The Lean checker evaluates the submitted indices. For up to four sites it also rules out an earlier finish by searching bounded ranks independently of the browser. For larger site sets it compares the submitted finish with a certified lower bound. Equality proves optimality. A gap gives `optimal: null`. The checker says nothing about the software that supplied the file or the readiness of a live router.

実行場所はリポジトリのルートです。初回は依存の取得とビルドに時間がかかります。2行目は同梱例、3行目は保存した日程の検査です。`accepted` は保存した時刻の可否です。4拠点までは順序を列挙し、5拠点以上でも下限と一致すれば最短だと証明できます。`optimal` が `true` なら最短、`false` なら短縮可能、`null` なら最短性は未判定です。

[Examples and JSON fields / 出力の見方と違反理由](data/README.md#plan)

```sh
python3 paper/scripts/make_plan.py line 5000 | make -s -C paper verify FILE=-
python3 paper/scripts/make_plan.py forest 3 | make -s -C paper verify FILE=-
python3 paper/scripts/make_plan.py barriers 1 | make -s -C paper verify FILE=-
```

The line of 5,000 sites meets its lower bound of 4,999. In the second plan, three groups of three senders compete for one slot per index. Checking the receivers separately gives 13. Counting all nine senders together raises the bound to 17 and certifies the submitted plan. Inspect `intervalWitness` and [the interval theorem](report-en.md#thm-interval).

The third plan illustrates the limit. [Eight sites](data/barriers.json) finish at four with a bound of three. The CLI returns `optimal: null`. A [separate proof](Barriers.lean) establishes optimality here. Try `barriers 100` for a 100-tick gap at unchanged capacity and delay.

最初の例は5,000拠点の直列で、時刻4,999が最短です。次の例では、受信先ごとに数えた下限は13ですが、9送信拠点を一緒に数えると17になり、最短と判定できます。`intervalWitness` の意味は[共通の時間帯の定理](report-ja.md#thm-interval)で説明しています。

最後の[8拠点の例](data/barriers.json)では下限3、完了時刻4で、検査結果は `optimal: null` です。[この構成についての証明](Barriers.lean)で4が最短だと分かります。`barriers 100` では、同時切替上限と遅延を変えなくても差が100刻みに広がります。

<a name="reproduce"></a>

## Reproduce · 再現する

Use the **current full checkout** for the supplementary proofs, survey interface and reproduction commands. The manuscript links each cited core declaration to its source line in [the version we tested](https://github.com/quantumshiro/pqc-network-proofs/tree/e24878883f8525975f63c243c325f64f5c23b2d4).

研究本体の参照先は固定版です。論文で加えた補足証明を再検査する場合は、この原稿が入った版のリポジトリ全体を使ってください。

| Command from the repository root | Scope · 対象 |
|---|---|
| `make -C paper` | Build both PDFs. `en` or `ja` builds one edition. PDFのみならLean不要。 |
| `make -C paper check` | Recompute the eleven study CSVs and both compact group examples in Python. Check the figures, Markdown, labels, citations, fonts, links and tables against the PDFs and data. Validate MathML structure and compare each TeX annotation with the Markdown. |
| `make -s -C paper groups` | Compute exact two-group placement probabilities and minimum signer counts. Supply `FILE=...` for [your own input](data/README.md#groups). |
| `make -C paper proof` | Build the research core, audit all 37 supplementary modules and replay them with `leanchecker`. |
| `make -C paper reproduce` | Run `proof` and cross-check the studies and both JSON readers against independent cases. |
| `python3 scripts/check.py --interop` | Audit and replay the 167 research modules. Run the core tests and OpenSSL interoperability tests. |
| `python3 scripts/emit_slh.py --native --all` | Produce SLH-DSA test signatures in Lean and verify them with OpenSSL. |
| `python3 paper/scripts/check_github.py` | Optional after publication. Use GitHub CLI to compare the two local Markdown files with the published sources and check the rendered formulas, anchors, figures and tables. Reads only. |
| `make -C paper browser` | Check both readers and the example screens offline. Compare the survey, planner and inspector with Lean. Check rollout, service and protocol probabilities against independent computations. Requires the web dependencies below. |
| `make -C paper archive` | Check the manuscript and produce reading and source ZIPs under `output/`. |

The two ZIPs open at `index.html` in the extracted directory. The reading edition includes the data, figures, examples and selected proofs. The source edition contains the full checkout without the Git history or dependency caches. To test either unpacked copy, run `node paper/scripts/check_reader.cjs "/path/to/extracted-folder"` from the checkout with the web dependencies installed.

配布用ZIPは展開したフォルダーの `index.html` から開けます。閲覧版にはデータ・図・例・主要な証明を、ソース版にはGit履歴と依存キャッシュを除くリポジトリ一式を収録します。展開先で `shasum -a 256 -c SHA256SUMS` を実行すると、同梱ファイルの内容を検査できます。

**Build tools.** Python 3.9 or later, GNU Make, TeX Live 2025 with LuaLaTeX, LuaTeX-ja, Biber, latexmk and the Libertinus, Harano Aji and Inconsolata fonts. Poppler supplies `pdfinfo`, `pdftotext`, `pdffonts`, `pdfimages` and `pdftocairo`. The Lean checks use the pinned `lean-toolchain` and `lake-manifest.json`. Interoperability checks need OpenSSL with the relevant signature profiles. See [tested versions](report-en.md#sec-evidence).

**Dependencies for editing the web editions.** The checked-in HTML is readable offline. Updating it requires Node.js and the pinned packages. The optional browser checks use Chrome or the executable specified in `CHROME_BIN`. Run these after editing the sources.

```sh
make -C paper figures
make -C paper markdown
npm ci --prefix paper --ignore-scripts
npm --prefix paper run readers
npm --prefix paper run check
make -C paper browser
make -C paper check
```

**Optional browser checks.** The same suite can use Playwright’s Firefox or WebKit. WebKit uses touch input, Firefox and Chrome use a mouse. Each run checks both languages at eight widths from 320 to 1,440 CSS pixels. To test only reading and navigation, replace `make -C paper browser` with `node paper/scripts/check_reader.cjs`. This shorter test does not need Lean.

**別のブラウザーで表示を検査する場合**　通常の閲覧には以下の操作は不要です。開発時には、日英の数式、図の拡大、例への移動をFirefoxのマウス操作とWebKitのタッチ操作でも確認できます。実機の検査は含みません。

```sh
paper/node_modules/.bin/playwright-core install firefox webkit
PAPER_BROWSER=firefox make -C paper browser
PAPER_BROWSER=webkit make -C paper browser
```

公開後は `python3 paper/scripts/check_github.py` でGitHub上の数式と手元の原稿を比較できます。既定では公開リポジトリの `main` を読み取り、`--ref` で別のコミットを指定できます。ローカルのファイルは送信しません。

原稿の編集元は [英語本文](en/sections/) と [日本語本文](sections/) です。図を変更したらTikZからMarkdown用の画像を再生成します。Markdownは本文、組版時のラベルと文献順から生成し、HTMLはMarkdownから生成します。生成先の直接編集は次回更新で上書きされます。著者名・所属・開示事項は [metadata.tex](metadata.tex) にまとめました。

## Proof map · 証明の入口

| File | Where to start |
|---|---|
| [KnownSigners.lean](../NetworkPQC/Threshold/KnownSigners.lean) | `guaranteed_iff`, `minimumExtra_spec`, `minimumChosen_iff`. Count extra signers with and without control over placement. |
| [Completions.lean](../NetworkPQC/Threshold/Completions.lean) | `countPassing_eq`, `positive_iff`, `full_iff` and `figure_counts`. Exact counts across demands. `share_mono` proves monotonicity and `minimumForShare_spec` certifies the first count attaining a target share. |
| [Checks.lean](Checks.lean) | `atomic`, `partialVisibility`, `coordinated`, `arbitrary`. Length boundaries and failure scenarios. |
| [Policy.lean](Policy.lean) | `delivery_eq`, `eight_iff`, `eight_blocked`. Sender-first admission and the last old message. |
| [Windows.lean](Windows.lean) | `certificate_iff`, `order_iff`, `schedule_iff`, `optimal_iff`, `faults_iff` and `mem_faults`. Order search, feasibility of the supplied indices and earliest completion. |
| [Bounds.lean](Bounds.lean) | `completion_le`, `tight`, `Forest.finish_iff`, `Forest.shortfall`. Certify a finish time or exhibit an unbounded gap. |
| [Intervals.lean](Intervals.lean) | `bracket`, `recount_le`, `dominates`, `lower_le`, `tight`. Use both directions of the timing constraints and count sites across receivers. |
| [Barriers.lean](Barriers.lean) | `finish_iff`, `any_thresholds`, `shortfall`. The gap grows even at fixed capacity and delay. |
| [Bridge.lean](Bridge.lean) | `bridge_eq`, `preserves`, `bridge_iff`. Combining two cutover rules and the piecewise deadline. |
| [Provision.lean](Provision.lean) | `placement_iff`, `outage_iff`, `arbitrary_iff`, `fixed_iff` and `check_iff`. Targeted, arbitrary and fixed-order guarantees. |
| [Comparisons.lean](Comparisons.lean) | `share_eq_tail`, `tail_antitone`, `differences_sum` and `example_tail` relate the placement count to the structural signature. `flexible_iff_directedFT`, `fixed_iff_acyclic` and `two_sites` distinguish scheduling after faults from fixing times in advance. |
| [Probability.lean](Probability.lean) | `uniform_eq_share`, `full_support_iff`, `nested_mono`, `realized_mono`, `availability_lower`. Finite laws on additions and signing outages. |
| [ProbabilityExample.lean](ProbabilityExample.lean) | `oneLoss_iff`, `actual_iff`, `availability_formula` and `target_iff`. Enumerate the orders and four loss states. |
| [Coupling.lean](Coupling.lean) | `joint_range`. Realize each rational value between the Fréchet bounds while preserving both complete distributions. |
| [Availability.lean](Availability.lean) | `availability_range`, `required_readiness`, `common_extrema` and `robust_target_iff`. Invert a target and attain an entire lower or upper curve with one coupling. |
| [Strata.lean](Strata.lean) · [Prefixes.lean](Prefixes.lean) · [RankCoupling.lean](RankCoupling.lean) | `draw_prob`, `prefix_fiber`, `simultaneous`. Realize group quotas as prefixes and attain both dependence bounds for all quota pairs. |
| [CompactSampling.lean](CompactSampling.lean) · [QuotaSearch.lean](QuotaSearch.lean) · [GroupSurvey.lean](GroupSurvey.lean) | `pattern_prob`, `evaluate_works`, `minimum_some_iff`, `Inventory.exact` and `first_iff`. Remove identities outside the candidate paths, then find the first count meeting a placement target. |
| [Scale.lean](Scale.lean) · [ScaleAvailability.lean](ScaleAvailability.lean) · [StrataBounds.lean](StrataBounds.lean) | `optimal`, `threshold`, `group_range` and `worst_extrema` compare all feasible splits for three backup rules. |
| [ScaleTargets.lean](ScaleTargets.lean) · [OrderGuarantee.lean](OrderGuarantee.lean) · [NestedCoupling.lean](NestedCoupling.lean) · [JointSchedule.lean](JointSchedule.lean) | `minimum_iff`, `minimum_orders`, `nested_lower`, `one_experiment`. For each of 72 cases one joint law witnesses all earlier misses. |
| [ParallelServices.lean](ParallelServices.lean) · [ServiceShare.lean](ServiceShare.lean) | `joint_range`, `independent_threshold`, `attains_range` and `large_target_range`. Separate all-service success from reaching a given share and from the average. |
| [Response.lean](Response.lean) · [ProtocolEvents.lean](ProtocolEvents.lean) · [ReserveEvents.lean](ReserveEvents.lean) · [ProtocolLaws.lean](ProtocolLaws.lean) · [ServiceEvents.lean](ServiceEvents.lean) | `binary`, `Affine.range`, `example_report` and `compose` map concrete protocol verdicts to attainable probability intervals for single and joint tests. |
| [SharedLaw.lean](SharedLaw.lean) · [SharedBounds.lean](SharedBounds.lean) | `disintegrate`, `all_range`, `share_range` and `copies_le`. Keep the full law of every shared and local pair. Attain both endpoints and all intermediate rational values. |
| [Transit.lean](Transit.lean) · [SharedChecks.lean](SharedChecks.lean) | `event_eq`, `every_node_matters`, `transit_guarantee`, `transit_share`, `protocol_range`, `dns_range` and `tls_conflict`. Relate one physical signer or setting to many checks. |
| [Audit.lean](Audit.lean) | Declaration-level axiom audit. The [schedule reader](CheckPlan.lean), [group reader](CheckGroups.lean) and test harnesses remain outside this proof count. |

[Source-line links for the core results](report-en.md#tab-proofs) · [本体の定理と本文の対応](report-ja.md#tab-proofs)
