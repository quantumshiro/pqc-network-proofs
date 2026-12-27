# BGPsecで従来署名を外せる接続を求める

**PQCの実装率が100%、使用率が100%、必須率が2/3でも、IPv4の保護経路が残るかどうかは決まりません。** 署名したAS、検証したAS、PQC必須のASがすべて同じでも、相手とアドレス種別ごとの受信方針で結果が変わります。

[Leanの合成例](../NetworkPQC/BGP/Sessions/Main.lean)では、AS 64496から64497を経て64498へ広告するIPv4経路を使います。初めの区間はPQC署名だけでも受理します。最後の区間でIPv4とIPv6の受信方針を入れ替えます。

| AS 64497 → 64498 | IPv4の方針 | IPv6の方針 | 両署名でIPv4を広告 | PQC署名だけでIPv4を広告 | 先に変える受信設定 |
|---|---|---|---|---|---|
| `first` | 両方必須 | PQC必須 | 通る | 通らない | IPv4の1件 |
| `second` | PQC必須 | 両方必須 | 通る | 通る | なし |

両方必須の接続も、[必須率](adoption.md)の分子に含めます。両構成で署名者は64496と64497、検証者と必須の受信者は64497と64498です。受信ASと方針を組にして集計しても同じ内訳になります。`same_observations` と `placement_matters` がこの反例を証明します。`stale_links` は、候補に付属する古い接続情報をそのまま使うと、`first` で失う経路を誤って残す例です。

## 能力広告とローカル方針を区別する

[接続台帳](../NetworkPQC/BGP/Sessions/Registry.lean)の `Port` は送信AS、受信AS、アドレスファミリー識別子（AFI）の組です。TCPポート番号とは無関係です。各AS対のOPENはIPv4とIPv6で共有します。同じAS対の並列セッションやSAFIごとに異なる設定は区別しません。

- [RFC 8205 §2.1](https://www.rfc-editor.org/rfc/rfc8205.html#section-2.1) と [§2.2](https://www.rfc-editor.org/rfc/rfc8205.html#section-2.2) に従い、バージョン0の送信能力と相手の受信能力を同一AFIで照合します。双方の4オクテットAS番号対応と当該AFIのマルチプロトコル拡張も要求します。台帳外の組は無効です。`Book.enabled_iff` がこの判定の必要十分条件です。
- [RFC 8654 §§3–4](https://www.rfc-editor.org/rfc/rfc8654.html#section-3) に従い、UPDATEの上限には受信側が相手に広告した拡張メッセージ能力を使います。通常は4,096、拡張時は65,535オクテットです。`no_substitution` は逆方向や別AFIでの交渉成功、送信側の拡張対応だけでは補えない例です。
- [RFC 8205 §5.2](https://www.rfc-editor.org/rfc/rfc8205.html#section-5.2) の署名検証では少なくとも1つの署名ブロックが合格すれば有効です。[§6.1](https://www.rfc-editor.org/rfc/rfc8205.html#section-6.1) は署名方式をピア間で交渉する仕組みを定めていません。ここでの `legacy` は従来署名を、`dual` は両署名を、`pqOnly` はPQC署名を要求する**実験用のローカル方針**です。`pqOnly` も両署名入りの広告を受理できます。

BGPsecの交渉後にも通常の未署名UPDATEを送れます。[RFC 8207 §7](https://www.rfc-editor.org/rfc/rfc8207.html#section-7) で扱う部分導入や経路選択を考慮し、保証の対象をBGPsec広告を審査する保護表に限定します。別の表への迂回や一般のBGP経路の安全性は保証しません。

## 観測から再検査まで

1. `Book.measure` に固定母集団、実装済みAS、ローカル署名記録、受信記録を与えます。署名生成は配送に失敗しても使用実績です。検証は受信時のサイズ・構造とPQC署名列の検査に成功した場合に数え、診断目的での検証も含めます。`Book.verifier_on_record` は成功した検証を登録済みの組と受信上限に結び付けます。
2. `Book.survey` は母集団、実装済みAS、観測した活動を維持し、受信方針を台帳から再構成します。通信のなかった接続や交渉に失敗した接続も対象に含めます。`Book.mem_required` により、必須の受信ASには少なくとも1つの接続があり、そのすべてでPQCが必須です。
3. `Book.bind` は需要に付属する接続情報をすべて台帳から作り直します。`Book.traversed` により、通過した候補は各区間で登録・交渉が済み、その区間の受信上限、方針、鍵・起点情報を使った検査に合格しています。台帳の網羅性と入力記録の正しさは別途必要です。

[再検査](../NetworkPQC/BGP/Sessions/Service.lean)の `Book.recheck_iff` によれば、`b.recheck w ds t` が成功する条件は次の2つです。

- すべての需要の最終受信ASで対象の全接続がPQC必須です。
- 観測署名AS集合 $S$ から任意の高々 $t$ ASが同時にPQC署名を停止しても、各需要に1本以上の保護経路が残ります。需要ごとの常設署名者 `permanent` は停止対象から独立に利用できます。

`recheck` はこの2条件を判定します。母集団と実装・使用・方針の整合性は `(b.survey w).Valid` で別に確認します。観測済みの署名者を有効にした場合の予測であり、過去の経路選択や将来の稼働を証明するものではありません。AS全体の停止、通信断、収束、データ転送も対象外です。

## 受信設定を何件変えるか

`b.release X` は集合 $X$ の受信方針だけを `pqOnly` に変えます。変更先を従来からPQC必須の接続に限ると、同じ観測・送信条件で3割合は変わらず、変更前の再検査成功は維持されます（`Book.measure_release`、`Book.relax_rates`、`Book.relax_preserves`）。従来署名だけを要求していた接続には、この維持保証を適用できません。

`retire` は需要の全区間でPQC署名だけを使う新しい広告を生成する設定です。[RFC 8205 §4.2](https://www.rfc-editor.org/rfc/rfc8205.html#section-4.2) と [§8.2](https://www.rfc-editor.org/rfc/rfc8205.html#section-8.2) を踏まえ、中継時に受け取った署名を取り除く操作は扱いません。

[切り替え条件](../NetworkPQC/BGP/Sessions/Cutover.lean)を次のように分解します。

- `Book.release_protected_iff` によれば、変更後にPQC署名だけの経路が通るには、全受信方針を仮に `pqOnly` にした検査に通り、かつその経路上で従来署名を要求する全接続が $X$ に入ることが必要十分です。サイズ超過や交渉不成立は方針変更で解決しません。
- `Book.release_required_iff` によれば、最終受信ASは台帳に存在し、PQCを必須としない接続をすべて $X$ に入れる必要があります。候補に現れない接続も含みます。

[最小変更の探索](../NetworkPQC/BGP/Sessions/Planner.lean)では、変更可能な集合 $U$ を `b.pool w` の部分集合にします。プールは台帳に登録済みで、受信側が実装済み、かつ `pqOnly` へ未移行の接続です。全需要と全停止集合に共通の変更を一度選び、停止後に使う経路は状況ごとに選べます。共有する変更は1件です。

`b.options w ds t U` が返す変更案の族を $F$ とします。`Book.options_iff` は、$X ⊆ U$ が再検査に成功することと、$F$ のいずれかの変更案を $X$ が含むことの同値性を示します。$m ≤ |U|$ のとき、次の2つの境界が得られます。

| 問い | 必要十分条件 | 定理 |
|---|---|---|
| $m$ 件以内を選んで成功できるか | $F$ の最小件数が $m$ 以下 | `Book.planned_changes_iff` |
| どの $m$ 件以上を変えても成功するか | $\lvert U\rvert-m$ が全変更案に交わる集合の最小件数より小さい | `Book.arbitrary_changes_iff` |

最小値を取る対象がないときは $|U|+1$ を使います。`Book.suggest_spec` は返した案の件数が最小であることを示します。`Book.suggest_none` は `none` が許容範囲内での実現不能と同値であることを示します。これは小規模な台帳向けの厳密探索です。停止数の上限までの部分集合と各需要の選択肢の組み合わせが増えるため、大規模ネットワークでの実行時間は保証しません。

### 経路に現れない接続も変える例

AS 64498に向けて64496、64497の2つの起点からそれぞれ直接広告できます。この2接続は両署名必須です。もう1つの64499からの接続は通信がなく、従来署名だけを要求しています。

| 許容する署名停止AS数 | 最小変更件数 | 変更先 |
|---|---|---|
| 0 | 2 | 64499からの接続と、2起点のどちらか |
| 1 | 3 | 全接続 |
| 2 | 実現不能 | 両起点が同時に署名を停止できるため |

停止なしでも、変更する2件を両起点に使うと、64499からの例外が残ります。配置を選べば2/3、配置によらず保証するには3/3が必要です（`silent_exception`、`backups`、`two_changes`）。**ここでの分母は変更可能な接続数**です。ASの実装率・使用率・必須率と分けて扱います。

## 由来を保証する前提

`Book.protected_iff` と `Book.suggest_protected` は、[経路の由来](model.md)の前提を満たす生成器と台帳の下で、再検査と変更案を `ProtectedService` に結び付けます。PQC側の鍵と起点情報を各需要の登録済み最終接続で信頼し、生成器の署名が記録に対応し、誠実なASの署名が広告意思に対応すると仮定します。最初の合成例では `certified_change`、2起点の例では `certified_backups` がこの保証を示します。後者はどちらかの起点が署名を停止しても成立します。

これらの信頼条件と有効な台帳の下で、変更後の台帳の整合性と `ProtectedService` の両方を求めても、上表の件数の境界は変わりません。`Book.planned_protection_iff` と `Book.arbitrary_protection_iff` がこの必要十分条件です。

候補外を含む任意の受信広告には、誠実なASが署名していない入力がその鍵で検証に成功しないという追加の前提（`¬FreshAt`）が必要です。`Book.rechecked_inbound` と `Book.suggest_inbound` は、需要と同じ受信AS・AFIで、これらの前提の下で受理した広告の由来を保証します。従来署名からは由来を推論しません。

2起点の例の検証器は署名記録にある入力だけを認識します。`accepted_after_backup` はこの具体例で追加の前提を証明し、変更後に64498が受理する任意のIPv4広告に由来の保証を与えます。ここで示した値はすべて合成例で、暗号方式の強度や実運用での導入率を評価していません。

## 再現する

`lake build NetworkPQC.BGP.Sessions.Main` を実行後、以下をLeanで評価できます。

```lean
import NetworkPQC.BGP.Sessions.Main
open NetworkPQC.BGP.Sessions NetworkPQC.BGP.Sessions.Examples

#eval measured.rates
-- some (1, 1, 2 / 3)

#eval (first.recheck measured [retire request] 0, second.recheck measured [retire request] 0)
-- (false, true)

#eval [0,1,2].map fun t => (plan t).map Finset.card
-- [some 2, some 3, none]
```
