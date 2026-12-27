# Data and saved plans · 公開データと切替計画

[English paper](../report-en.md#sec-study) · [日本語の説明](../report-ja.md#sec-policy) · [Reproduction / 再現手順](../README.md#reproduce)

All files here use synthetic inputs. The CSVs enumerate the same 4,096 directed graphs on four labeled sites with no self feeds. They are **three studies of one graph set**. Each includes the empty graph and graphs with both directions of a pair. The counts give no estimate of deployment frequency on the Internet.

3つのCSVは同じ4,096グラフを異なる条件で調べたものです。観測された経路でも、別々に抽出した標本でもありません。各拠点は1回ずつ変更し、接続のない拠点も作業枠に数えます。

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
| `feeds` | Ordered `source` and `receiver` from the site list and a nonnegative upper bound `delay`. At most one entry per ordered pair. The CLI accepts a self feed. The interactive grid omits self feeds. |

A switch at index `i` takes effect at tick `i+1`. Times and lengths are nonnegative integers. On an empty feed list the endpoint test is vacuously true. The site constraints still apply. In a nonempty file the reported lengths are for the common workload. Each independently prepared feed is assumed ready under the stated local rules.

The underlying [Lean CLI](../CheckPlan.lean) returns **0** when all plans pass, **1** when at least one well-formed plan fails, and **2** for a malformed request, such as an unknown endpoint. GNU Make itself may turn any nonzero recipe exit into status 2. Inspect `accepted` in the JSON array to identify schedule failures. The parser and browser are outside the proof. [`schedule_iff` and `optimal_iff`](../Windows.lean) apply to the compiled constraints.

For a feasible plan with up to four sites, `optimal` states whether any feasible plan could finish sooner. The checker tests all sites against the same local bounds capped at one index earlier than the submitted maximum. Index zero is already minimal. A valid but slower schedule returns `accepted=true` and `optimal=false`. Infeasible schedules and inputs with more than four sites return `optimal=null`. The four-site cutoff limits CLI runtime. The proof covers any finite list.

時刻・長さは非負整数です。時刻 `i` の変更は次の時点から有効です。保存時には各拠点の `latest` に共通期限と個別期限の小さい方を入れます。入力に接続がない場合は、広告長の成否は問わず拠点の作業条件だけを検査します。`accepted` は指定日程の可否、`lastSwitch` はその日程の最終時刻です。成立した4拠点以下の日程では、`optimal` も確認できます。上限を超える拠点数や不成立の日程では `null` になります。実際の鍵の配備状況やネットワークの状態は、入力の前提に含まれます。
