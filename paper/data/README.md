# Data and saved plans · 公開データと切替計画

[English paper](../report-en.md#sec-study) · [日本語の説明](../report-ja.md#sec-policy) · [Reproduction / 再現手順](../README.md#reproduce) · [Adoption and placement / 導入率と配置](#survey) · [Probability model / 確率モデル](#probability)

[Group quotas / 2群の追加順](#scale) · [Group JSON / 自分の経路で計算](#groups) · [Services / 同時成立](#services) · [Five protocols / 5プロトコル](#response) · [Shared inputs / 共通の設定](#shared)

All files here use synthetic inputs. The three per-graph CSVs enumerate the same 4,096 directed graphs on four labeled sites with no self feeds. They are **three studies of one graph set**. Each includes the empty graph and graphs with both directions of a pair. The counts give no estimate of deployment frequency on the Internet.

グラフ別の3つのCSVは同じ4,096グラフを異なる条件で調べたものです。観測された経路でも、別々に抽出した標本でもありません。各拠点は1回ずつ変更し、接続のない拠点も作業枠に数えます。

## Graph ID · グラフを指定する

`mask` is a decimal integer. A set bit enables a feed from the first site to the second. Bit 0 is the least significant bit. `feeds` is the number of set bits. Feed directions are independent of prerequisite directions. A, B, C and D correspond to identifiers 64496 through 64499 in plan files.

| Bit | Feed | Bit | Feed | Bit | Feed | Bit | Feed |
|---:|---|---:|---|---:|---|---:|---|
| 0 | A → B | 3 | B → A | 6 | C → A | 9 | D → A |
| 1 | A → C | 4 | B → C | 7 | C → B | 10 | D → B |
| 2 | A → D | 5 | B → D | 8 | C → D | 11 | D → C |

10進数の `mask` のビットが1なら、その方向に広告します。例えば `292 = 4 + 32 + 256` はA・B・CからDへの3本です。`75 = 1 + 2 + 8 + 64` はAとB、AとCの間にそれぞれ両向きの接続がある例です。

## Results · 結果の読み方

- [rollouts.csv](rollouts.csv) uses zero delay with eight signed segments and 2,000 extra bytes. Each classical signature occupies 72 bytes. The target is SLH-DSA-SHA2-128s. Single messages fit and a pair exceeds 65,535 bytes. `*_width` gives the smallest possible maximum atomic batch size, `*_partial` is 1 if every subset of a batch may be exposed under some schedule. [Python enumeration](../scripts/policy_study.py) · [Policy rules](../Policy.lean)
- [deadlines.csv](deadlines.csv) uses the same sizes with sender-first admission, partial visibility and delays from 0 through 2. `last_k1` through `last_k4` give the earliest final switch index for capacities 1 through 4. **Blank means no finite deadline works. Zero means all changes fit at index zero.** [Direct timing calculation](../scripts/windows_study.py) · [Lean search](../Windows.lean)
- [provisioning.csv](provisioning.csv) assumes pairs fit, the old receiver accepts either check, and only selected senders use pairs. There are no calendar constraints. Partial visibility requires each unpaired sender to precede its receivers. The suffix `0` or `1` is the maximum number of senders that can lose pairing. An order can be chosen after the loss. [Order enumeration](../scripts/provision_study.py) · [Lean obstruction test](../Provision.lean)

`rollouts.csv` は一括反映の最小同時切替数と部分反映の可否、`deadlines.csv` は同時切替上限別の最短時刻です。空欄はどの期限でも不成立、0は時刻0で完了を表します。`provisioning.csv` は併記できる拠点を選んだときの結果で、作業時間帯や期限の制約を課していません。画面で個別に制約を加えると、CSVより多くの拠点が必要になることがあります。

### Sender subsets · 併記を許可する集合

A subset `i` uses bits 0 through 3 for A through D. For example `i=5` selects A and C. The bit at position `i` in `ok_z` is 1 exactly when this subset works after **every** allowed loss. The lowest set bit is for the empty subset. `targeted_z` is the smallest number of senders in any working subset. `arbitrary_z` is the smallest number that guarantees success for all subsets of that size. The number of usable senders is monotone under adding permissions with fixed delays.

**One possible pairing loss.** For the [directed deletion test](../report-en.md#sec-ftfvs), combine every graph with each of the 16 sender sets. In 8,688 of 65,536 cases, an order can be chosen before the loss. A further 10,051 admit a schedule for each loss only when the order may change. The remaining 46,797 fail even then. These are the same cases recorded in `ok_1`. Counting set bits gives 18,739 adaptive successes, including the fixed ones. The [reproduction script](../scripts/provision_study.py) checks each decision by deleting vertices and enumerating orders. [Lean equivalences](../Comparisons.lean)

[併記機能を最大1拠点が失う場合](../report-ja.md#sec-ftfvs)、4,096グラフと16配置の全65,536通りで、事前に日程を固定できるのが8,688通り、障害後に日程を選べる場合に限り成立するのが10,051通り、どちらでも成立しないのが46,797通りです。`ok_1` で値が1のビットを全行で数えると、前の二つの合計18,739通りになります。

`ok_0` と `ok_1` は16通りの集合の可否をビットでまとめた整数です。`targeted_0` などは事前に配置を選べる場合の最低台数、`arbitrary_0` などは配置が分からない場合に保証できる最低台数です。0台でも単独の耐量子署名は全拠点で扱えると仮定します。

```python
import csv
from pathlib import Path

def row(name, mask):
    with (Path("paper/data") / name).open(encoding="utf-8") as f:
        return next(r for r in csv.DictReader(f) if int(r["mask"]) == mask)

assert row("deadlines.csv", 292)["last_k2"] == "3"
r = row("provisioning.csv", 75)
assert (int(r["ok_0"]) >> 1) & 1      # A alone
assert not (int(r["ok_0"]) >> 2) & 1  # B alone
assert (int(r["ok_1"]) >> 7) & 1      # A, B and C
```

<a name="bounds"></a>

## Completion bounds · 最短性の判定

[lower-bounds.csv](lower-bounds.csv) is a separate summary by site count and capacity. Its inputs have zero release indices, two ticks of delay, partial visibility and the sender-first rule. Each row covers every acyclic graph at that size. The reference calculation enumerates actual times. The [Lean replay](../BoundReplay.lean) computes two lower bounds without such enumeration.

| Column | Meaning |
|---|---|
| `sites`, `capacity` | Number of sites and simultaneous switches permitted per index. |
| `numbered` | Forward edge masks evaluated on a fixed topological order. |
| `dags` | Labeled directed acyclic graphs after exact multiplicity adjustment. |
| `critical_tight` | Cases where the longest path alone gives the exact optimum. |
| `capacity_tight` | Cases where the maximum of that path and the total slot bound gives the optimum. |
| `grouped_tight` | Cases where grouping senders gives the optimum. |
| `gap_1`, `gap_2plus`, `max_gap` | Counts and maximum shortfall for the first, grouped bound. |
| `interval_tight`, `interval_max_gap` | Exact matches and maximum shortfall after counting shared intervals. |

`numbered` is the number of comparisons per capacity, before weighting. For each forward mask the exact label weight is the factorial of the site count divided by the number of permissible topological orders. The [study script](../scripts/bounds_study.py) also checks the weighted totals by inclusion and exclusion. See the [derivation](../report-en.md#sec-census) and the [unbounded family](../report-en.md#fig-forest).

この表では拠点数と同時切替上限ごとに有向非巡回グラフを集計します。`numbered` は番号順に調べたグラフの数です。`dags` 以下の件数はトポロジカル順序の重複を除いてラベル付きの件数に換算しています。`grouped_tight` は[組ごとの下限](../report-ja.md#sec-bound)と最短時刻が一致した件数です。今回の最大差は1刻みですが、規模や遅延が変われば[差はいくらでも大きくなります](../report-ja.md#fig-forest)。

[mixed-delays.csv](mixed-delays.csv) gives a second census. Choose no edge, a one-tick gap or a two-tick gap for every forward pair. Each of the four release indices varies independently over zero and one. For five sites all releases are zero. `release_vectors` counts these assignments. `numbered` includes them before weighting, `labeled` after weighting. For each site count the entire family of release assignments is closed under relabeling. See [Python enumeration](../scripts/mixed_study.py) and [Lean replay](../MixedReplay.lean). The two censuses overlap.

[共通の時間帯](../report-ja.md#sec-intervals)も使うと、最初の表で判定できなかった例もすべて最短時刻に一致します。別の[遅延を変えた集計](mixed-delays.csv)では各対を接続なし、間隔1、間隔2から選びます。4拠点では各開始可能時刻を0または1とし、5拠点ではすべて0です。この集計でも一致しますが、[8拠点の例](../report-ja.md#sec-barriers)では差が生じます。両集計は一部重複します。

<a name="plan"></a>

## Submit a schedule · 日程の検査

From the repository root in a complete checkout, with the Lean dependencies available, run one of the following. The last argument may also be an absolute path.

```sh
make -C paper verify FILE=data/star.json
make -C paper verify FILE=data/bridge.json
```

[star.json](star.json) uses indices `[0, 0, 1, 3]` on graph 292. [bridge.json](bridge.json) uses `[2, 0, 1, 3]` on graph 75. The CLI accepts one object or a nonempty array. The examples are complete input templates.

| Field | Meaning |
|---|---|
| `format` | `pqc-network-proofs/1` |
| `profile` | Exact `profile` string from [the profile table](../../examples/algorithm-results.csv). FN-DSA uses draft lengths only. |
| `hops`, `extra`, `extended` | Positive segment count, additional bytes outside the path, and a Boolean choosing 65,535 or 4,096 bytes. Same workload on every feed. |
| `policy` | `paired` requires classical evidence before cutover and PQ after, sending both when possible. `sender-first` sends one block and accepts either check early. `bridge-first` accepts either early and prefers an admissible pair. All three require PQ after cutover. |
| `pairedSenders` | Optional array of distinct site IDs only for `bridge-first`. Omission allows every sender to pair. An empty array allows none. No sender pairs above the message limit. |
| `visibility`, `capacity` | `atomic` or `partial` and a nonnegative integer batch bound. Zero cannot serve a nonempty site list. |
| `sites` | Nonempty list of distinct `id` values from 1 to 4294967294, with inclusive `earliest`, `latest` and proposed `switchAt`. A global deadline is applied by lowering each `latest`. |
| `editor` | Optional screen settings for blank delay and window controls. Lean ignores these hints. The planner uses them only if they reproduce every effective delay and deadline in the file. |
| `feeds` | Ordered `source` and `receiver` from the site list and a nonnegative upper bound `delay`. At most one entry per ordered pair. The CLI accepts a self feed. The interactive grid omits self feeds. |

A switch at index `i` takes effect at tick `i+1`. Times and lengths are nonnegative integers. On an empty feed list the endpoint test is vacuously true. The site constraints still apply. In a nonempty file the reported lengths are for the common workload. Each independently prepared feed is assumed ready under the stated local rules.

The underlying [Lean CLI](../CheckPlan.lean) returns **0** when all plans pass, **1** when at least one well-formed plan fails, and **2** for a malformed request, such as an unknown endpoint. GNU Make itself may turn any nonzero recipe exit into status 2. Inspect `accepted` in the JSON array to identify schedule failures. The parser and browser are outside the proof. [`schedule_iff` and `optimal_iff`](../Windows.lean) apply to the compiled constraints.

### Understanding a verdict · 結果を読む

`accepted` concerns the proposed indices. `lowerBound` is a necessary lower bound on the final index of **any** feasible plan under these constraints. It still has meaning on a rejected submission, but cannot establish that another plan exists. `lastSwitch` is the maximum submitted index. The browser and JSON reader operate outside the formal proof. Once the inputs have been translated, [`faults_iff` and `mem_faults`](../Windows.lean) cover feasibility and the diagnostics.

| `optimalityCheck` | `optimal` | Interpretation |
|---|---|---|
| `rank` | `true` or `false` | At most four sites. [Rank search](../Windows.lean) tests whether a plan can finish earlier. |
| `bound` | `true` | Five or more sites. A feasible plan attained the [proved interval bound](../Intervals.lean). |
| `unresolved` | `null` | A feasible plan finished later than the bound. It might still be optimal. |
| `infeasible` | `null` | The proposed schedule failed. See `firstIssue`. |

`groupedBound` is the bound from the forward pass. `intervalWitness` records `start`, `tail`, `count` and `bound`. At least `count` sites must switch at or after `start` and leave at least `tail` ticks until the last switch. For positive capacity and count, the interval bound is `start + floor((count - 1) / capacity) + tail`. The checker uses the larger of the two bounds. It tries zero and up to 32 distinct positive tails, largest first. Lean proves the result for any proposed thresholds. A zero capacity always fails for these files.

`groupedBound` は受信先ごとの計算による下限です。`intervalWitness` は共通時間帯に入る拠点の情報です。[5拠点の入力](contention.json)では開始時刻0、切替後に必要な刻み数2、対象3拠点です。同時切替上限2なら少なくとも2回に分けて切り替えるので、完了時刻は `0 + 1 + 2 = 3` 以上です。`lowerBound` には両下限の大きい方が入ります。

`firstIssue` is null exactly when the plan is accepted. A rejected plan reports one witness. A single change might leave other issues unresolved.

| `kind` | What to inspect · 確認箇所 |
|---|---|
| `endpoint` | The steady-state message exceeds `limitBytes`. 移行前または移行後の長さが上限を超えます。 |
| `capacity` | `count` sites share one index. その時刻の同時切替数を減らすか上限を見直します。 |
| `window` | `switchAt` falls outside the inclusive interval. 拠点の切替時刻と許容時間帯を確認します。 |
| `precedence` | The cutover order or strict separation fails. `earlier` から `later` の順に必要な間隔を確保します。 |
| `delay` | A last old message can arrive too late. `minimumGap` は必要な間隔、`shortBy` は不足分です。 |

時刻・長さは非負整数です。時刻 `i` の変更は次の時点から有効です。接続がない場合は拠点の作業条件だけを検査します。`accepted` は指定日程の可否です。`optimal=true` は最短、`false` は短縮可能、`null` は未判定です。失敗した日程を直しても、別の制約に抵触することがあります。実際の鍵の配備やルーターの動作は入力の前提です。

<a name="inspect"></a>

### Check a plan offline · 検査画面を使う

Open [inspect.html](../inspect.html) locally and choose **Open plan JSON**. The inspector evaluates one schedule at its submitted times, including self feeds. It uses the lower bound at every size. If a feasible schedule does not meet that bound, optimality remains unresolved in the browser. For up to four sites the Lean command also tests for a shorter schedule.

手元で [inspect.html](../inspect.html) を開き「計画JSONを開く」で読み込みます。入力は単独の日程です。自己接続も扱えます。時刻を指定して検査する画面なので、短縮できるか調べるには、3〜4拠点なら[計画画面](../explorer.html)やLeanの順序探索も利用できます。「元に戻す」は最後に開いた例やファイルに戻ります。

| Browser input · 読み込み条件 | Limit · 上限 |
|---|---|
| File · ファイル | 1 object, 16 MiB |
| Sites and directed feeds · 拠点数と有向接続数 | 1–50,000 sites, 0–200,000 feeds |
| Site ID · 拠点ID | 1–4,294,967,294 |
| Segment count · 署名区間数 | 1–1,000,000 |
| Time, delay, batch limit, extra bytes · 時刻・遅延・同時切替上限・追加バイト | 0–1,000,000,000 |

**Save JSON** exports the applied times and settings, even after rejection. It does not include the verdict. **Export CSV** lists all sites in input order regardless of the filter. `lowerBound` in each CSV row refers to that site. The Lean response gives a bound on the last switch across all sites. `batchSize` counts sites at that index and `hasIssue` flags sites involved in a violation. `tail` is the per-site lower bound on remaining time. `inInterval` marks members of the selected interval group.

「JSONを保存」は適用済みの条件と日程を保存します。不成立の日程も保存できます。判定内容は含みません。「CSVを保存」は絞り込みにかかわらず全拠点を入力順で出力します。各行の `lowerBound` はその拠点の時刻の下限です。Leanの出力では日程全体の完了時刻の下限を示します。`batchSize` は同時切替数、`hasIssue` が1の拠点は満たさない条件に関係します。`tail` は切替後に必要な刻み数の下限です。`inInterval` が1なら共通時間帯の計算で数えた拠点です。

### Try large inputs · 大規模な例を再現する

Run in a full checkout with the Lean dependencies installed. A dash reads standard input. Silent Make keeps the JSON array on standard output and build messages on standard error.

```sh
python3 paper/scripts/make_plan.py line 5000 | make -s -C paper verify FILE=-
python3 paper/scripts/make_plan.py forest 3 | make -s -C paper verify FILE=-
make -s -C paper verify FILE=data/contention.json
make -s -C paper verify FILE=data/barriers.json
python3 paper/scripts/make_plan.py barriers 100 | make -s -C paper verify FILE=-
```

| Input | Sites | `groupedBound` | `lowerBound` | `lastSwitch` | `optimalityCheck` |
|---|---:|---:|---:|---:|---|
| `line 5000` | 5,000 | 4,999 | 4,999 | 4,999 | `bound` |
| `forest 3` | 12 | 13 | 17 | 17 | `bound` |
| [contention.json](contention.json) | 5 | 2 | 3 | 3 | `bound` |
| [barriers.json](barriers.json) | 8 | 3 | 3 | 4 | `unresolved` |
| `barriers 100` | 800 | 498 | 498 | 598 | `unresolved` |

The last two plans are optimal by the [fixed-delay theorem](../report-en.md#thm-barriers). The general-purpose test misses both. The [generator](../scripts/make_plan.py) uses consecutive synthetic site IDs starting at one. Each line edge needs one tick. In `forest Q` each of Q receivers has its own Q senders, the delay bound is Q squared and capacity is one.

後の2例は[遅延を固定したときの定理](../report-ja.md#thm-barriers)で最短だと分かりますが、汎用の下限だけでは判定できません。数値は実機の性能測定値ではありません。

<a name="survey"></a>

## Adoption and placement · 導入率と配置

Open [survey.html](../survey.html) locally. Select a case to see the receiver rules, available candidates and one minimum set of signer losses that would remove all active candidates for the chosen demand. Each edit adds a comparison row. Opening another file or preset replaces the table. Save before switching.

[比較画面](../survey.html)を端末で開き、ケース名を押します。受信者と宛先を選ぶと、使える候補と、全候補が失われる最小の停止集合の一例を確認できます。変更案は元の行を残して表に追加します。別のファイルや例を開く前に、残したいケースを保存してください。

[Mathematical model](../report-en.md#sec-placement) · [モデルと前提](../report-ja.md#sec-adoption) · [Sample input / 入力例](../../examples/adoption.json)

| Preset · 例 | What changes · 見どころ |
|---|---|
| Identical rates · 3率が同じ | At 80%, 60% and 20%, one signer can be off path, or one target session can still allow classical evidence alone. 候補不足と受信方針の例外を別々に再現します。 |
| All rates rise · 3率が上がる | Deployment rises from 60/60/20% to 80/80/40%. Receiver 64498 gains a classical-only exception. 3率の上昇と対象での保証の喪失が同時に起こります。 |
| 100% use · 使用率100% | Verification alone counts as use. 全ASが検証に成功していても、今期の署名者数はゼロの場合があります。 |
| One signer lost · 1署名者の停止 | Sharing one signer reduces the minimum cut from two to one. 1 ASを共有すると、二つの候補を同時に失う場合があります。 |
| Retiring classical signatures · 従来署名の終了 | Both policies require PQC. A dual policy also needs classical evidence. 両方を要求する接続が残ると、従来署名を外せません。 |
| Partly known signers · 署名者の一部が判明 | Keep two known signers. A coordinator needs one more. Unknown identities may require three or four. [Figure data / 図の再計算](#known) |
| 95% of placements · 配置の95%で成立 | Find the least number of additions attaining a target share. [Three curves and exact counts · 3条件の計算](#shares) |
| 1,000 ASes · 1,000 ASの例 | At 90%, 60% and 0.2%, moving enforcement or one signer reduces the number of targets meeting both conditions from two to one. 同時停止を最大1 ASとし、対象を2 ASに限定した合成例です。 |

In the last example there are 598 signers and two additional verifiers. Each target has two disjoint candidate signer sets. The first row places all eight relevant signers and both enforcing receivers where needed. The second moves enforcement away from receiver 1000. The third replaces signer 1 with 599. Before any loss, receiver 999 still has one active candidate. Losing signer 3 or 4 removes it. Only three ASes have listed inbound rules in this example.

最後の例では598 ASが署名し、別の2 ASが検証します。必須化したASは2つです。2行目では受信者1000の必須化を解除し、代わりにAS 1で必須にします。3行目では署名者1を599に入れ替えると、受信者999の候補が1本になります。さらに3または4が停止するとその候補も失われます。例で受信方針を持つのは3 ASです。0.2%はこの対象を指定したときの値であり、他のASへの保護を含みません。

<a name="known"></a>

### Reproduce the signer counts · 追加配置数を再現する

Open **Partly known signers** or load [known-signers.json](../../examples/known-signers.json). Each target is receiver 6. It must retain a path after any one signer stops. Both rows have two confirmed signers, four unconfirmed eligible ASes and three candidate sets. Choose a row and move the slider. The upper table still describes the original observations.

「署名者の一部が判明」を開くか、[6 ASの入力](../../examples/known-signers.json)を読み込みます。受信者は6で、どの1 ASが署名を停止しても候補を一つ以上残すのが目標です。ケース名を選び、追加数を変えてみてください。表の3率は観測記録のままです。

| Confirmed · 確認済み | Add 0 | Add 1 | Add 2 | Add 3 | Add 4 |
|---|---:|---:|---:|---:|---:|
| 1 and 4 | 0/1 | 2/4 | 5/6 | 4/4 | 1/1 |
| 2 and 4 | 0/1 | 1/4 | 3/6 | 3/4 | 1/1 |

Each cell counts successful choices over all choices of the given size. In the first row, either 2 or 3 can help. In the second, 1 is indispensable. Pick **Compare a case with these signers** to add one minimum set without changing the receiver rules. The [theorem and diagram](../report-en.md#sec-known) distinguish choosing the extra signers from knowing only how many exist.

**Read each row from right to left** to get the [tail signature](../report-en.md#sec-tail). Subtract each entry from its predecessor. The first row gives `(0,1/6,1/3,1/2)`. The second gives `(1/4,1/4,1/4,1/4)` because AS 1 is equally often first, second, third or last in the 24 orders. Enumerating when the placement first fails the outage test gives `(0,4,8,12)` and `(6,6,6,6)` orders respectively.

各セルは「成立数 / 全配置数」です。1行目は2か3のどちらか、2行目は1の追加が必要です。「この署名者を加えたケースを比較」を押すと、受信方針を変えずに最小の追加例を試せます。追加場所を選べるか不明かで[必要な追加数](../report-ja.md#sec-known)は変わります。全配置に一様な確率を仮定した場合に限って、この比をその配置モデルでの成立確率と解釈できます。量子攻撃の成功確率や運用中の障害頻度は推定しません。

各行を右から読むと[システムシグネチャの末尾和](../report-ja.md#sec-tail)になります。隣り合う項の差は、上段が `(0,1/6,1/3,1/2)`、下段が `(1/4,1/4,1/4,1/4)` です。下段ではAS 1を外した時点で初めて停止への耐性を失います。全24通りの順序で、AS 1を外す位置は1番目から4番目まで各6通りです。

```sh
lake env lean --run Tools/Adoption.lean json examples/known-signers.json
```

In row three of **1,000 ASes**, only one of the 302 remaining eligible ASes restores the missing signer. With m extra signers, the successful fraction is m/302. Set the slider to 151 to see the exact integers behind 1/2. To exclude verification-only ASes, supply the eligible set explicitly. The examples allow ASes to sign other advertisements even if they appear on none of these paths.

「1,000 ASの例」の3行目では、追加できる302 ASのうちAS 1が必要なので、指定数を m とすると成立数の比は m/302 です。追加数151ならちょうど半分です。例では対象の経路に登場しないASも別の広告に署名できると仮定します。検証専用ASが分かっている場合は `eligibleSigners` から除外します。

<a name="probability"></a>

### Rollout order and outages · 追加順と停止確率

[Offline experiment / 計算画面](../probability.html) · [Paper](../report-en.md#sec-probability) · [日本語の説明](../report-ja.md#sec-probability) · [20 rows](probability.csv) · [Enumeration](../scripts/probability_study.py) · [Lean proofs](../Availability.lean)

Use the first entry of [known-signers.json](../../examples/known-signers.json). AS 6 enforces PQ verification. ASes 1 and 4 already sign. The alternatives require {1,2}, {1,3} or {4}. All probabilities below are synthetic. A window records which ASes cannot sign. No distribution over time or measured service level is assumed.

AS 2、3、5、6のうち、初めの追加先を一様に選ぶか、順に45%、35%、10%、10%で選びます。残り3 ASの順序は一様です。各順序の先頭から `extra` 個を追加するので、追加数を増やすと前の配置が含まれます。

| Field | Interpretation · 読み方 |
|---|---|
| `order` | `uniform` assigns each of the 24 orders weight 1. In `weighted` each order has weight 9, 7, 2 or 2 according to its first AS. Each possible first AS has six orders. 重みの総和は24または120です。 |
| `outage` | Only ASes 1 and 4 can stop in the sampled window. Both have marginal outage probability 1%. In the order **neither, only 1, only 4, both**, weights are (9801, 99, 99, 1) under `independent` and (9900, 0, 0, 100) under `shared`. この列はAS間の停止の関係を指定します。 |
| `extra` | Prefix length from 0 to 4. 既に署名している2 ASは含みません。 |
| `passing_weight / order_weight` | Probability R of selecting a placement that survives **any** single signer loss. 追加したASの署名停止も含めて判定します。 |
| `available_weight / joint_weight` | Probability A of a surviving candidate **after the sampled outage**, assuming order and outage are independent. 各順序の重みと各停止状態の重みを掛けて足します。分母は `order_weight × 10000` です。 |
| `lower_weight / joint_weight` and `upper_weight / joint_weight` | Sharp bounds on A for that stage when all 24 order and four outage probabilities are fixed but their dependence is unknown. 追加順と停止の関係を変えて実現できる、追加数ごとの下限と上限です。 |

**One addition, weighted order.** R is 96/120. With independent AS losses, only AS 4 stops in 99 of 10,000 equally weighted outage states. Under independent rollout the chance of a surviving candidate is 1,197,504/1,200,000 = 99.792%. Place those 99 units entirely among orders missing a backup to attain 99%, or among orders with a backup to attain 99.99%. Both preserve every order probability and every outage probability. A probability-one statement about all placements needs positive probability for each admissible placement.

**目標から逆算する例**　AS 4が止まらない確率は99%です。AS 4だけが止まる0.99%のうち、目標99.75%に届くには0.75ポイント分を代替経路で補う必要があります。追加順と停止が独立なら R は 0.75/0.99 = 25/33 以上で足ります。すべての組合せで保証するには、代替のない配置の確率が 0.99% − 0.75% = 0.24% 以下、つまり R が99.76%以上である必要があります。[必要十分条件の証明](../Availability.lean)は `required_readiness` です。

**Change the assumptions.** The page lets you vary the first four weights, marginal outage probability p, target and shared-draw probability c. On a shared draw both ASes follow the same outage indicator. Otherwise they draw independently. The joint outage probability is q = (1 − c)p² + cp. The page explores the range from independence to simultaneous outages. The bounds on A hold for each chosen outage law. At p = 1%, a 99.75% target is impossible once q exceeds 0.25%, even after every addition.

**全段階の端点を同時に実現する**　先頭2 ASで下限を取る結合なら、先頭1 ASで候補が残る確率はそれ以下です。一方、どの段階でもAS 4だけで99%を確保できるので、1 ASでも下限に一致します。上限は先頭1 ASで達成する結合を使います。残りの追加数0、3、4では上下限が等しくなります。これは同じ停止集合で各段階を比較した結果で、時間ごとの障害の推移は扱いません。[Leanの証明](../Availability.lean)は `common_extrema` です。

**操作する例**　「常に同時」を選ぶと、各ASが止まる確率は1%のまま、両方が止まる確率が0.01%から1%に上がります。このとき R は変わりませんが、A はどの追加数でも99%です。受信方針、暗号方式の安全性、実際の転送経路の確率は計算の対象外です。

From the repository root, the first command needs only Python. The full proof replay also compares the seven enumeration columns with [Lean output](../ProbabilityReplay.lean). The last two columns are checked by reconstructing both endpoint distributions and summing every row and column. For each of the four scenarios one coupling realizes the entire lower curve and one realizes the entire upper curve.

```sh
python3 paper/scripts/probability_study.py
make -C paper reproduce
```

<a name="shares"></a>

### Set a target share · 配置割合の目標を指定する

Select **95% of placements** in the [offline comparison](../survey.html) or load [shares.json](shares.json). The three rows have identical installation, usage and enforcement rates. They differ only in the alternatives for one demand. The goal is a fraction of placements of signing roles. Each successful placement tolerates **every** permitted loss. The fractions have a probability interpretation under uniform placement. No frequencies of outages or attacks enter this calculation.

[比較画面](../survey.html)で **配置の95%で成立** を選ぶか、[3ケースの入力](shares.json)を読み込みます。1,000 ASのうち確認済みの署名者は598 AS、未確認で署名可能なのは302 ASです。1 ASの署名停止に耐えられる配置が全体の何割かを調べます。実装率90%・使用率60%・必須率0.2%は3行とも同じで、受信者999の候補だけが異なります。割合の分母は指定数の追加先の選び方です。

| Extra signing roles needed · 必要な役割 | Selected IDs · 指定可能 | 50% | 75% | 95% | 99% | 100% |
|---|---:|---:|---:|---:|---:|---:|
| Either AS 1 or AS 600 · 少なくとも一方 | 1 | 89 | 151 | 235 | 272 | 301 |
| AS 1 required · 1が必要 | 1 | 151 | 227 | 287 | 299 | 302 |
| Both IDs · 両方 | 2 | 214 | 262 | 295 | 301 | 302 |

**Try it.** Choose row two, set the target to 95 and use **Test the minimum above**. The slider moves to 287. Step back one signer. The passing fraction falls from 287/302 to 286/302, below the target. Set 100 instead and the minimum becomes 302. With the pool and paths fixed, [the share cannot decrease](../report-en.md#thm-shares) as the number added increases. Changing the confirmed set, the policies, demands, eligible pool or outage limit starts a new comparison.

**試し方**　2行目で目標に95を入力し、**この最小追加数で試す** を押します。287から左に1つ戻すと、287/302から286/302に下がって未達になります。100に変えると、302 ASすべてが必要です。この[割合が下がらないという定理](../report-ja.md#thm-shares)は確認済みの集合や候補、停止条件などを固定したときの結果です。署名者の入れ替えや受信方針の変更は別ケースで比較します。

[shares.csv](shares.csv) gives the exact denominator `total` and three counts `either`, `one` and `both` for `extra` from 0 through 302. Import the count columns as **text** when using a spreadsheet. Some counts have 90 digits. For each of the 303 rows the [independent Python check](../scripts/share_study.py) enumerates the four possible memberships of IDs 1 and 600 and tests all relevant single losses. It counts the other choices by binomial coefficients and verifies all 909 results against the formulas in the paper. With `--lean` it checks the first successful count and the preceding count for all three cases at 50%, 75%, 90%, 95%, 99%, 99.9% and 100%.

[配置数CSV](shares.csv)は追加数0〜302の303行で、`total` が全配置数、`either`、`one`、`both` が順に各条件の成立数です。最大90桁になるため、表計算ソフトでは件数の列を文字列として取り込んでください。次のコマンドをリポジトリのルートで実行すると、Pythonの計算結果とLeanによる各目標の直前・到達時の結果を確認できます。

```sh
python3 paper/scripts/share_study.py --lean
lake env lean --run Tools/Adoption.lean json paper/data/shares.json
```

The web version uses integer arithmetic throughout the share comparison. If `r` of the `N` unconfirmed IDs occur on paths, one fixed subset of `j` of those `r` IDs contributes the fraction `(m)ⱼ (N−m)ᵣ₋ⱼ / (N)ᵣ` for `m` additions, where `(x)ₖ` is a falling factorial. This follows by cancelling factorials in the binomial ratio. Lean uses the counts directly. The two tests use the same cross multiplication for the target. A skipped search does not assert that the goal is unattainable.

目標の判定には丸める前の整数を使います。たとえば2/3を画面で66.67%と表示していても、目標を66.67%とすると未達です。0%や100%と紛らわしい値は小数第3位まで表示し、それでも区別できない場合は不等号を付けます。入力欄を空にすると目標を取り消せます。

### Input · 入力

Use a survey object or a nonempty array. Each object fixes one population, observation window, protocol profile and set of demands. Use the same scope when comparing rows. Include **all** in-scope inbound rules for each receiver. The tool cannot detect an omitted rule.

単独のケースまたは1件以上の配列を使います。観測期間、方式、母集団、保護対象をそろえて比較してください。受信方針の収集漏れは自動判定できません。ASごとに対象の接続をすべて含めます。

| Field | Meaning · 意味 |
|---|---|
| `name` | Case label. ケースの識別名。 |
| `population` | AS IDs in the denominator, including inactive ASes. 通信がなかったASも含む分母。 |
| `installed` | IDs in the population with the relevant PQ function. 対象機能を実装したAS。 |
| `signed`, `verified` | Successful signing and verification events at installed ASes. Repeated IDs count once. 両方の記録があるASも使用数では1 ASです。 |
| `eligibleSigners` | Optional upper bound on signing IDs. Include all confirmed signers and only installed ASes. Defaults to `installed`. 確認済みの署名者を含め、検証専用ASを除けます。 |
| `testAdditional` | Optional number of extra signers to test, from zero to the remaining eligible count. Defaults to one if possible, otherwise zero. スライダーで指定した値を保存します。署名者の記録を変更すると、残りの候補数を超えた場合に限り上限まで下げます。 |
| `goalBasisPoints` | Optional integer from 0 to 10,000. The input field uses percent. For 95%, write 9500 in JSON. 配置割合の目標を0.01%単位の整数で指定します。 |
| `policies` | One `[id, rule]` per inbound session. `legacy` requires classical evidence, `dual` requires both, `pqOnly` requires PQ evidence. The latter two require installation. 受信接続ごとの設定です。 |
| `losses` | Maximum number of signing roles lost at once. 同時に署名できなくなるAS数の上限です。受信側の停止は対象外です。 |
| `demands` | Each entry gives a `receiver` with listed policy, a `name` and `paths`. Each path lists required signer IDs in the population and excludes the receiver. どれか1本を残したい候補は同じ配列に入れ、すべて満たしたい宛先は別の要素にします。 |

Check the origin, direction, signing profile, verification keys and size on each candidate first. Recheck after any policy or algorithm change. The calculation assumes that recorded signers can sign the relevant advertisement. A previous verification may refer to a different route. `paths: []` supplies no candidate. `paths: [[]]` supplies an alternative independent of all variable signers.

各候補はPQCを必須にする条件で、広告権限・向き・方式・検証鍵・サイズを事前に検査してください。方針・方式を変えたら再検査が必要です。署名実績のあるASが当該広告に署名できると仮定します。過去の検証実績が当該経路に対するものとは限りません。`[]` は候補なし、`[[]]` は可変の署名者がいなくても使える候補が1本ある場合です。

### Results · 判定と再検査

**Save all cases** writes `pqc-surveys.json`. **Save selected case** writes `pqc-survey.json`. Both contain arrays of inputs. Only the documented fields are preserved. **Save results** writes `pqc-survey-results.json` in table order. Run from a full checkout after `lake build`. The `json` command produces one result per case. A successful command can report `ready: false`. Malformed input returns status 1.

「全ケースを保存」と「選択中のケースを保存」は入力の配列を保存します。上記の項目以外は引き継ぎません。「判定結果を保存」は全行の結果です。次のコマンドはリポジトリのルートで `lake build` の後に実行します。`-` は標準入力です。判定が不成立でも正常終了します。入力に誤りがあると終了コードは1です。

```sh
lake env lean --run Tools/Adoption.lean json examples/adoption.json
lake env lean --run Tools/Adoption.lean json - < "$HOME/Downloads/pqc-surveys.json"
lake env lean --run Tools/Adoption.lean report "$HOME/Downloads/pqc-survey.json"
```

| Output | Interpretation · 判定の読み方 |
|---|---|
| `population`, `installed`, `used`, `required`, `signers`, `verifiers` | Exact counts. Divide the respective counts by `population` for rates. 必須数は対象の受信接続が1件以上あり、全件でPQCを要求するAS数です。 |
| `targets`, `policyGaps`, `mixed` | Targets are distinct receivers in demands. Gaps are targets without full enforcement. Mixed rules include any AS with both enforcing and non-enforcing sessions. 混在は対象外のASも数えます。 |
| `withoutVerification`, `needsClassical` | Targets with no verification record or with at least one session still requiring classical evidence, respectively. 検証実績がない対象と従来署名を外せない対象を分けます。 |
| `losses`, `demands` | Per demand, `listed` counts paths, `active` counts those with all signers and `survives` tests every loss of up to `losses` signers. `cut` and `activeCut` give the smallest hitting-set size before and after filtering paths. 全候補が失われる最小停止数です。停止だけでは失われない場合は母集団の数に1を加えた値です。 |
| `robust`, `ready`, `served` | `robust` requires every demand to survive. `ready` also requires all target receivers to enforce. `served` lists receivers meeting both for every one of their demands. 過去の検証実績は別項目です。 |
| `logRange` | Allow every signer set between the recorded and eligible sets. `observed` means the recorded set suffices, `impossible` means even all eligible signers fail, and `uncertain` permits both. 署名ログだけに欠落があり得るときの経路条件です。 |
| `eligibleSigners`, `additionalAny` | Size of the possible signer pool, then the minimum extra count guaranteeing all demands at any placement with the existing signers fixed. `null` means the full pool fails. 上限集合の要素数と、確認済みのASを動かさず追加数だけで保証できる最低数です。 |
| `additionalChosen`, `choiceStatus` | Minimum additions when you choose the signers. `exact` gives a number. `impossible` and `skipped` give `null` for different reasons. 追加先を選べるときの最低数です。達成不能と探索省略を区別します。 |
| `completions` | `extra` is the tested count. `passing` and `total` are exact decimal strings. `passing` can be `null` if a search was skipped. 追加数、全需要で停止に耐える配置数、全配置数です。受信方針と過去の検証実績は数えません。 |
| `shareGoal` | `null` when no goal was requested. Otherwise `basisPoints` repeats the target, `minimum` gives the first passing count, and `status` is `exact`, `impossible` or `skipped`. A 100% goal uses `additionalAny` even if targeted enumeration is skipped. 計算省略と達成不能を区別します。目標0%なら追加は不要です。 |
| `minServed`, `maxServed` | Exact range if only enforcement moves among installed receivers with listed sessions. 必須数と署名者の配置を固定し、必須化する受信者だけを入れ替えます。 |
| `cut`, `signersForAnyPlacement` | Across all demands, let κ be the smallest cut before filtering paths. With enforcement at all targets, population N and loss limit t, the minimum signer count for **all** placements is N + 1 − κ + t. Return `null` above N and zero if κ = N + 1. 現在の実装数・使用数を固定せず、母集団全体から署名者を選ぶ場合です。 |
| `anyPlacement` | A count-only guarantee allowing arbitrary enforcement placement as well. For the nonempty target set this also needs `required = population`. 必須化の位置も不明な場合です。 |

**Search limits.** The number for arbitrary additions uses the two-budget test in the paper. For an uncertain case, let r count eligible, unconfirmed IDs appearing on any input path. The optional targeted search requires r ≤ 10, at most 18 candidates per demand and a work estimate at most 262,144. Start with the number of distinct confirmed signers plus one. For each demand add its longest distinct-ID path length (at least one) times two raised to its candidate count. Multiply the sum by two raised to r. These are computation limits. A skipped search leaves `additionalAny` available. Even after a skip, the number passing is known at zero additions and at or above the guaranteed threshold.

**探索の上限**　未確認で署名可能なASのうち入力経路に現れる数を r とします。配置を選ぶ探索は r が10以下、各需要18候補以下、上の式による計算量の目安が262,144以下のときに行います。省略した場合も追加数だけで保証できる境界は表示されます。ブラウザーでは次の入力上限も適用します。

The HTML tool accepts up to 32 cases and 8 MiB, including the saved input array. Each case accepts 1–50,000 population entries, IDs 0–4,294,967,295, a loss limit of 0–1,000,000,000, 1–256 demands, at most 16 paths per demand and 256 IDs per path. A name can have 512 UTF-16 code units. For each demand multiply two raised to its path count by the longest input path length, using one for a zero length. The sum cannot exceed 3,000,000. The Lean search has a different cost and can be expensive on overlapping families.

ブラウザーでは32件・8 MiBまでです。1ケースにつき母集団は最大50,000件、需要は最大256件、1需要16候補、1候補256 IDまでです。探索量にも上限があります。Leanとブラウザーの計算方法は異なります。`make -C paper browser` は、経路に現れ得る3 IDの候補集合・実装状況・署名実績・停止数・追加数を変えた82,944件を含めて照合します。画面とJSONの読み書きは証明の対象外です。

<a name="scale"></a>

## Two rollout groups · 2群の追加順

[Experiment / 計算画面](../scale.html) · [scale.csv](scale.csv) · [Recompute / 再計算](../scripts/scale_study.py) · [English](../report-en.md#sec-scale) · [日本語](../report-ja.md#sec-scale)

**What does a row certify?** It gives the first number of extra signers for a 99.75% chance of retaining a candidate for each demand. The baseline has 1,000 ASes, 598 already signing, 302 eligible to start and 100 outside the rollout. The larger example multiplies these counts by 1,000, keeping all candidate paths fixed. Within each group the order is a uniform random permutation drawn once. A single joint law can witness all earlier misses in each row.

**1行の意味**　全需要に候補が残る確率を99.75%以上にする最小追加数です。1,000 ASの内訳は署名済み598 AS、追加可能302 AS、今回の対象外100 ASです。100万ASの例では候補経路を固定し、各区分のAS数だけを1,000倍にしています。群ごとに一様な順序を一度選び、その先頭から追加します。各行について、最小数に達するまで全段階で目標を下回る一つの同時分布が存在します。

| Columns | Interpretation · 読み方 |
|---|---|
| `population`, `confirmed`, `group_size` | Total ASes, fixed signers, eligible ASes **per** group. 総AS数、署名済みAS数、各群の追加可能数 n。 |
| `group_law` | `product` draws the two orders independently. `all` guarantees the target for every coupling of those orders. 群間の順序の独立性を仮定するか、任意の依存を許すかを選びます。 |
| `outage_coupling` | `product` makes rollout independent of the outage pair. `all` permits every dependence between the two. ASes 2 and 3 still stop independently with probability 1% each. 追加順と停止の関係だけを変え、AS 2と3の停止同士は独立に保ちます。 |
| `requirement` | The backup needs AS 2 and either AS 1 or AS 600 (`either`), AS 1 (`first`), or both (`both`). 主経路は3と4、別需要の候補は5と6、7と8です。 |
| `plan`, `minimum`, `k`, `l` | `G` or `H` fills that group first. `GH` alternates starting with G. The first successful total is `k + l`. Gに1、Hに600が属し、到達時の追加数が順に `k` と `l` です。 |
| `before_num`, `at_num`, `den` | Divide each numerator by `den` for the one-loss placement guarantee immediately before and at the minimum. 分母は群間独立で n²、全結合で n です。配置の総数とは異なります。 |

If R is the probability of tolerating any single loss, the candidate survival probability is `0.99 + 0.0099 R` under independent rollout and outages. Its sharp lower bound under unrestricted dependence is `0.99 + max(0, R + 0.0099 − 1)`. Thus the CSV tests R against `25/33` or `1247/1250`, respectively. The two sizes, two group laws, two outage couplings, three requirements and three plans give 72 rows.

任意の1 ASの署名停止に耐える配置の確率を R とします。観測期間中に主経路を失って代替が役立つのは、AS 3だけが停止した場合です。したがって99.75%を達成するための R の下限は、追加順と停止が独立なら `25/33`、両者の関係を仮定しなければ `1247/1250` です。例えば1,000 ASで両方が必要な場合、両方の独立性を仮定するとGHで263 AS、群間だけ独立性を外すと266 ASが必要です。

**From counts to shares**　In the million-AS example, 59.8% of ASes initially sign. Assume independent group orders and independent outages, with the order independent of the outages. If either AS 1 or AS 600 suffices alongside AS 2, filling one group first reaches the target at 71.2394% signing and alternating at 75.1306%. If both are needed, alternating wins at 86.0858% versus 86.3394% for filling one group first. These shares count signers before outages. They describe availability on the specified routes and imply no universal threshold for quantum security.

**台数を署名率に換算する**　100万ASの例では、当初の署名率は59.8%です。群ごとの追加順と各ASの停止がすべて独立だとします。予備経路にAS 2と、AS 1か600のどちらかが必要なら、一方の群を先に満たすと署名率71.2394%で目標に届き、交互では75.1306%が必要です。AS 1と600の両方が必要なら順序の優劣が逆転し、交互で86.0858%、一方を先に満たすと86.3394%です。分子は停止前の署名AS数、分母は全AS数です。これらは指定した経路の可用性に関する値で、量子攻撃への安全性を一律に保証する導入率ではありません。

<a name="groups"></a>

## Use your own candidates · 自分の経路を使う

[Input / 入力例](groups.json) · [Results / 計算結果](groups-results.json) · [Lean reader](../CheckGroups.lean) · [Proof / 証明](../GroupSurvey.lean) · [Independent check / 照合](../scripts/groups_study.py)

Use the full checkout. Run from the repository root. The first command processes the two examples. The next two read a file relative to `paper/` or the same data from standard input. The first build may take time. Standard output is a JSON array.

リポジトリ全体を用意し、ルートで次のいずれかを実行します。`FILE` に絶対パスも指定できます。初回は依存先をビルドします。標準出力には結果のJSON配列が出ます。

```sh
make -s -C paper groups
make -s -C paper groups FILE=data/groups.json
make -s -C paper groups FILE=- < paper/data/groups.json
```

**Scope**　Supply one JSON object or a nonempty array of objects. Keep only paths that meet the policy and size checks for the receiver. The checker computes the placement probability R for independent uniform groups, allowing unequal or empty groups. It asks whether every loss of at most `losses` active signers leaves a complete candidate for each demand. No outage frequencies enter R.

**対象**　受信方針や長さの条件を満たす候補だけを入力します。1件のオブジェクト、または1件以上の配列を指定できます。群内の順序は一様で群間は独立です。群の大きさは異なっても、0でも構いません。計算するのは、指定数までのどの署名停止にも耐える配置の確率 R です。上の99.75%の可用性とは目標が違います。

| Field | Meaning · 指定方法 |
|---|---|
| `name` | String identifying the case. ケースの名前です。 |
| `demands` | Array of demands. Each demand lists alternatives. Each candidate is a nonempty array of required signer IDs. 需要は最低1件です。需要に候補がない場合は `[]` とし、その需要は成立しません。 |
| `confirmed`, `unavailable` | On-path IDs signing at baseline and those that cannot join, respectively. 経路に現れる署名済みのIDと、追加できないIDです。 |
| `groupG`, `groupH` | Each pool has `size` eligible IDs including those off paths, a current quota `take` and an array `onPaths` listing exactly its eligible on-path IDs. 群全体の追加可能数、現時点の追加数、経路に現れる追加候補のIDを指定します。後二者の数はそれぞれ `size` 以下です。 |
| `losses`, `goalBasisPoints` | Maximum losses and the R target, from 0 to 10,000 basis points. 停止上限と配置の目標です。95%は `9500` です。 |
| `patternBudget` | Optional positive limit on the number of placement patterns, default `65536`. 省略時は経路上の追加候補が合計16 IDまでです。 |

Counts and IDs are nonnegative integers. Classify each distinct ID appearing on a candidate exactly once across `confirmed`, `unavailable` and the two `onPaths` arrays. Reuse the same ID wherever several candidates require one signer. Omit off-path IDs. Unknown fields are rejected. For a total of p eligible on-path IDs the calculation considers at most 2^p patterns per evaluation. Each pattern still incurs the cost of the loss test.

数とIDは非負整数です。複数経路で同じ署名者を必要とする場合は同じIDを使います。経路に現れる各IDを上の4区分のどれか一つに入れます。経路外のIDは列挙せず、追加候補なら群の大きさに含めます。未知の項目は受け付けません。経路上の追加候補が p 個なら、評価1回で最大2^p通りの配置と各配置の停止耐性を調べます。

**Reading the result**　`numerator/denominator` is the exact R at the two supplied quotas. `reached` compares it with the target and `patterns` gives the pattern bound. `minimum` searches from zero for each plan, independently of `take`. Once a group runs out, all remaining additions go to the other. `"0"` means the baseline suffices. `null` means the target remains unreachable. The counts and fraction use decimal strings to avoid rounding.

**出力例**　`minimum` は現在の `take` に加える数ではなく、署名済みの状態から数えた各順序の最小追加数です。`"0"` なら追加不要、`null` なら到達不能です。2番目の例では追加可能な300万ASのうち5 ASが経路に現れ、`patterns` は32です。各群の半数を追加すると R は `3499999/7999996` です。95%への最小追加数はG優先と交互で2,552,787、H優先で2,776,393です。

<a name="services"></a>

## Service coverage · 同時に成立する件数

[Experiment / 計算画面](../services.html) · [services.csv](services.csv) · [Recompute / 再計算](../scripts/services_study.py) · [English](../report-en.md#sec-services) · [日本語](../report-ja.md#sec-services)

Each service has nine signers with its own distinct IDs. One demand can use either {1, 600, 2} or {3, 4}. The other can use either {5, 6} or {7, 8}. The nine singleton outages and the pairs {2, 3}, {1, 4}, {600, 3}, {5, 7}, {6, 8} each have probability 1/50,000. The remaining 49,986/50,000 has no loss. Exactly the five pairs prevent success, giving a per-service rate r of 99.99%. The law for each service is fixed while the dependence across services varies.

各サービスに固有の9 ASと2需要があります。全ASが署名済みです。9通りの単独停止と上記5通りの同時停止はそれぞれ確率1/50,000で起こり、残りの確率で停止なしです。5組の停止だけが不成立となり、各サービスが成立する確率 r は99.99%です。ここでは経路を増やし、すべての署名者が結果に影響します。サービス間で署名者を共有する構成を使う場合は、同一ASの停止状態が一致するように制約が必要です。[上流のASを共有する例](#shared)で扱います。

- `services`, `signers`, `demands` count services d, active signers 9d and demands 2d. All fields ending in `_pct_1e6` store percentages multiplied by one million, rounded to the nearest integer with ties up. これらの列は100万で割ると百分率に戻ります。例として `1494` は0.001494%です。
- `lower`, `product` and `upper` refer to **all** d services succeeding together. Their probabilities are `max(0, 1 − d(1 − r))`, `r^d` and `r`. The first and last allow arbitrary dependence. `product_reaches` and `all_reach` compare the independent probability and the guaranteed minimum with 99.75% before rounding. いずれも25件で目標を達成し、26件で下回ります。
- `allowed_failures_999` is the largest number j of failures still compatible with **at least 99.9%** of services succeeding. `coverage_min` and `coverage_max` give the sharp probability bounds `max(0, 1 − d(1 − r)/(j + 1))` and `min(1, dr/(d − j))`. 111,111件では111件まで不成立でも条件を満たします。達成確率は90.079375%から100%の範囲です。
- The **expected share** is always r. The bounds for different events may be attained by different joint laws. 成立割合の期待値は常に99.99%です。別々の事象の端点を同じ同時分布で実現できるとは限りません。

<a name="response"></a>

## Protocol checks · 5プロトコルの判定

[Experiment / 計算画面](../dependence.html) · [responses.csv](responses.csv) · [Recompute / 再計算](../scripts/response_study.py) · [English](../report-en.md#sec-response) · [日本語](../report-ja.md#sec-response)

Each row is a separate experiment. `v00` through `v11` record the verdict for (X, Y) in the order (0,0), (0,1), (1,0), (1,1). `x_pct` and `y_pct` give marginal percentages. The four cell weights in percent are `100 − x − y + u`, `y − u`, `x − u` and `u`. Sum only weights whose verdict is 1. The three result columns give the minimum, the value at independence and the maximum. Here x is 80, y is 75, and the overlap u ranges from 55 to 75 with independence at 60.

各行は別の実験です。二つの条件が成立する確率を80%と75%に固定し、両方が成立する確率だけを変えます。成否を表す4桁は左からどちらもなし、Yのみ、Xのみ、両方です。1の欄の確率を合計します。各行は異なる処理についての値なので、方式の安全性や実際の普及率の比較には使えません。

| `event` | X = 1 | Y = 1 | Pass condition · 成立条件 |
|---|---|---|---|
| DNSSEC | Two keys during rollover | TCP cap 8,192 B | DNSKEY response delivered after fallback · TCPで再送できる |
| TLS | Server uses SHA2 | Client lists SHA2 | The single SLH-DSA profiles agree and fit · 方式が一致し認証データが収まる |
| QUIC | Two client key shares | ML-DSA-44 response | Response fits the pre-validation limit · アドレス検証前に送信できる |
| IKEv2 | Both peers support fragmentation | ML-KEM-512 | Exchange fits the datagram budget · 必要なら分割して送信できる |
| SSH | INIT cap 1,221 B | REPLY cap 5,015 B | At least one eligible choice · 一つ以上の方式を選択できる |
| SSH-reserve | INIT cap 1,221 B | REPLY cap 5,015 B | A choice survives either family withdrawal · どちらか一系統を外しても選択肢が残る |

For **two probes that are always run**, the DNSSEC and TLS checks pass together with probability 26% under full independence. With independent inputs within each probe but unrestricted dependence between probes, the range is 5–40%. With both assumptions relaxed it is 0–45%. See [ServiceEvents.lean](../ServiceEvents.lean).

DNSSECとTLSの両方を毎回検査すると、すべて独立なら同時成立は26%です。各検査の内部だけ独立なら5〜40%、両方の独立性を外すと0〜45%です。名前解決の成功時だけTLSを試みる場合は、試行条件を含む別のモデルが必要です。

<a name="shared"></a>

## One shared input · 同じ設定や署名者を共有する

[Experiment / 計算画面](../shared.html) · [shared.csv](shared.csv) · [Recompute / 再計算](../scripts/shared_study.py) · [English](../report-en.md#sec-shared) · [日本語](../report-ja.md#sec-shared)

**What stays fixed?** Every pair consisting of the common input X and a local state has the same distribution across the three experiments. The first experiment draws a fresh pair for each check. The next two use a single X across all checks. They differ in whether the local inputs must be independent given X. The seven cases each use seven sizes, from 1 to 111,111.

**何を固定するか**　共通の入力 X と各相手の個別入力の組ごとに、その分布を保ちます。組を毎回選び直す場合、X を共有して相手側だけを条件付き独立に選ぶ場合、X を共有して相手間の依存を自由にする場合の3条件を比べます。各行で問うのは指定件数の全件が成立する確率です。

| Columns | Meaning · 意味 |
|---|---|
| `event`, `checks` | Test and number d of checks. 検査の種類と件数です。 |
| `x`, `p0`, `p1` | Chance r of X = 1, then the two single-check probabilities conditional on X = 0 or 1. 共通状態の確率と、その状態別の1件の成立率です。 |
| `single` | One check passes with probability `p = (1−r)p0 + r p1`. 3条件で同じです。 |
| `separate` | Independent draws of complete pairs give `p^d`. 相手ごとに設定を選び直します。 |
| `shared` | One X and conditionally independent local draws give `(1−r)p0^d + r p1^d`. 設定を共有し、個別入力を独立に選びます。 |
| `lower`, `upper` | Sharp endpoints with one X and arbitrary conditional dependence. The lower endpoint averages `max(0, 1−d(1−pᵢ))` over the two states. The upper endpoint is p because each state has equal rates across the checks in these rows. 各状態で求めた端点を状態の確率で重み付けします。 |

Rate columns carry the suffix `_pct_1e6`. Divide by one million to read percentages. Rounding can hide positive probabilities below half a millionth of one percent. The page distinguishes tiny positive results from zero. The proofs and comparisons use unrounded values.

確率の列は100万で割ると百分率になります。丸めて0になる正の値があるため、厳密な0と区別するには計算画面または元の式を使ってください。

**Protocol inputs.** Use the six [tests above](#response) with independent X and Y within each **individual** pair, r = 80% and Pr(Y = 1) = 75%. For DNSSEC, X is the zone's rollover state. With ten independent zone draws, the probability of delivering all replies is `0.4^10`. With one zone and independent resolver caps it is `0.2 + 0.8 × 0.25^10`. The [conflicting TLS clients](../report-en.md#sec-fanout) use different conditional rates and are a separate counterexample outside this CSV.

**5プロトコル**　上の[6判定](#response)で、各組の中の X と Y は独立です。DNSSECでは10件すべてに届く確率が、ゾーンの状態を毎回選ぶと約0.0105%、共有してTCP上限だけ独立に選ぶと約20%です。相手ごとに条件付き成立率が異なる[TLSの反例](../report-ja.md#sec-fanout)は、このCSVとは別に扱っています。

**BGPsec.** Start from [the nine-signer service](#services). Add the same signer to each primary path {3, 4}. The internal ID 0 denotes this signer across all lists. All other IDs are local to a single service. With probability 99% this signer is available. Each service retains the original 15-state outage law in either case. A failure of the shared signer makes three additional local outcomes fatal, namely the loss of 1, 600 or 2 alone. Thus `p0 = 49992/50000` and `p1 = 49995/50000`. The label 0 is local to the model and never occurs as an encoded ASN.

**上流ASの共有**　各サービス固有の9 ASに共通の上流を一つ加えます。111,111件なら100万AS、222,222需要です。上流の停止を全件で1回だけ判定します。上流の停止時には3種類の単独停止が新たに不成立となります。各サービスの主経路が変わるため、上流を追加する前の25件と後の24件の差には1件の成立率の低下も含まれます。共有だけの影響は同じ行の `separate` と `shared` を比べてください。

[SharedLaw.lean](../SharedLaw.lean) · [SharedBounds.lean](../SharedBounds.lean) · [Transit.lean](../Transit.lean) · [SharedChecks.lean](../SharedChecks.lean)
