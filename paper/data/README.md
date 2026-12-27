# Data and saved plans · 公開データと切替計画

[English paper](../report-en.md#sec-study) · [日本語の説明](../report-ja.md#sec-policy) · [Reproduction / 再現手順](../README.md#reproduce)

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
