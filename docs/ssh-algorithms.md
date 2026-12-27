# SSHの鍵交換方式を変更したときの可用性

**両端がML-KEMの3方式をすべて提示しても、ML-KEM系を一括で停止するとハイブリッド鍵交換の候補は残りません。** 一方、`mlkem768x25519-sha256` と `sntrup761x25519-sha512` の2方式を両端が共通に提示していれば、片方の系列を停止しても他方を選べます。以下では複合ホスト署名も必須とし、両端が同じホスト署名方式を利用できることを条件にします。

この2方式のどちらかが使えればよい場合と、いずれか1系列を停止しても使いたい場合では、鍵交換メッセージに必要な最小のペイロード予算が変わります。

| 目標 | クライアントからのINIT | サーバーからのREPLY |
|---|---:|---:|
| 通常時に1方式を選べる | 1,195バイト | 4,966バイト |
| 任意の1系列を停止しても選べる | 1,221バイト | 5,015バイト |
| 後者に必要な追加分 | 26バイト | 49バイト |

これは[方式選択の必要十分条件](../NetworkPQC/SSH/Algorithms/Threshold.lean)です。各上限は運用者が設けた通信量の目標で、候補を提示する前に用います。[RFC 4253 §6.1](https://www.rfc-editor.org/rfc/rfc4253.html#section-6.1) が実装に要求する最低限の処理能力は、非圧縮ペイロード32,768バイト、パケット全体35,000バイトです。今回の全方式のペイロードはこの範囲に収まり、各方向でフレーム、パディング、認証タグなどの合計が2,232バイト以内なら全体も収まります。上表の数値をSSH実装の受信限界やネットワークのMTUと解釈することはできません。

## 1. 鍵交換とホスト認証の内訳

[長さのモデル](../NetworkPQC/SSH/Algorithms/Profiles.lean)では、サーバーを `ssh-mldsa44-ed25519` の通常の公開鍵で認証します。ホスト証明書は使用しません。単位はバイトです。左の2列は鍵交換フィールドの中身、右の2列はメッセージ番号と各フィールドの長さも含むペイロードです。方式を提示するKEXINIT、NEWKEYSや初期バージョン交換は集計に含めません。

| 鍵交換の正確な名前 | クライアントの値 | サーバーの値 | INIT | REPLY |
|---|---:|---:|---:|---:|
| `curve25519-sha256` | 32 | 32 | 37 | 3,927 |
| `mlkem768x25519-sha256` | 1,216 | 1,120 | 1,221 | 5,015 |
| `mlkem768nistp256-sha256` | 1,249 | 1,153 | 1,254 | 5,048 |
| `mlkem1024nistp384-sha384` | 1,665 | 1,665 | 1,670 | 5,560 |
| `sntrup761x25519-sha512` | 1,190 | 1,071 | 1,195 | 4,966 |
| `sntrup761x25519-sha512@openssh.com` | 1,190 | 1,071 | 1,195 | 4,966 |

- [RFC 10042 §§2.1–2.3](https://www.rfc-editor.org/rfc/rfc10042.html#section-2.1) のML-KEM系は、クライアントがカプセル化鍵、サーバーが暗号文を送り、それぞれに従来の鍵交換の公開値を連結します。[FIPS 203 表3](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.203.pdf#page=48) のML-KEM-768では1,184と1,088バイト、ML-KEM-1024では双方1,568バイトです。[X25519](https://www.rfc-editor.org/rfc/rfc8731.html#section-3) は32バイト、P-256とP-384は非圧縮点を選び、それぞれ65、97バイトとしました。RFC 10042が許す圧縮点は今回の対象外です。
- [RFC 9941 §3](https://www.rfc-editor.org/rfc/rfc9941.html#section-3) のsntrup761では、クライアントの公開鍵1,158バイトとサーバーの暗号文1,039バイトに、それぞれX25519の32バイトが加わります。メッセージの構造は[RFC 5656 §4](https://www.rfc-editor.org/rfc/rfc5656.html#section-4) に従います。従来のCurve25519単独の行は比較用で、ハイブリッド必須の判定では除外します。
- [SSHのstring](https://www.rfc-editor.org/rfc/rfc4251.html#section-5) はそれぞれ4バイトの長さを持ちます。複合ホスト鍵と署名は [draft-ietf-sshm-composite-sigs-04 §4](https://datatracker.ietf.org/doc/html/draft-ietf-sshm-composite-sigs-04#section-4) に固定しました。生の公開鍵は1,312＋32バイト、署名は2,420＋64バイトです。それぞれに19バイトの方式名と2個の長さ欄が入り、鍵は1,371バイト、署名は2,511バイトになります。REPLYにはこの2つと鍵交換の値がそれぞれstringとして入り、メッセージ番号が1バイト加わります。
- [Ed25519単独](https://www.rfc-editor.org/rfc/rfc8709.html#section-4) から複合ホスト署名に変更すると、鍵交換方式を固定した場合のREPLYは一律3,748バイト増えます。INITの長さは同じです。複合署名の確認では、同じホスト鍵と交換ハッシュに対する両成分の検証成功を要求します。

## 2. 提示順、別名、系列単位の停止

[RFC 4253 §7.1](https://www.rfc-editor.org/rfc/rfc4253.html#section-7.1) に沿って、相手も提示した名前のうちクライアントの先頭の候補を選びます。すべての鍵交換が署名用のホスト鍵を必要とし、他の通信条件が整っている範囲を扱います。RFC 9941は旧名 `@openssh.com` の併記を推奨しています。旧名だけを提示した端末と標準名だけを提示した端末では名前が一致しません。目的に応じて次の2種類の集計を使い分けます。

| 両端の共通名 | 共通名の数 | 停止単位となるKEM系列の数 |
|---|---:|---:|
| sntrup761の標準名と旧名 | 2 | 1 |
| ML-KEM系の3方式 | 3 | 1 |
| ML-KEM-768とX25519、sntrup761とX25519 | 2 | 2 |

[交渉の証明](../NetworkPQC/SSH/Algorithms/Coverage.lean)では、鍵交換の候補から従来方式、停止済みの系列、方向別予算を超えるものをクライアントが提示前に外します。ホスト署名も複合方式だけに絞ります。必要なリストが空になれば送信前に中止します。もともとの選択が要件を満たしていれば、リストを絞っても同じ候補が選ばれます。

たとえばクライアントがML-KEM-768とX25519を先に、sntrup761とX25519を次に提示し、相手も両方に対応しているとします。予算が1,221／5,014バイトなら、選択後の判定で先頭の方式は1バイト超過します。その場で次の方式を採用すると交渉結果と食い違います。事前に候補を絞れば後者を選択できます。実際に送信した双方のリストを含む交換記録を改めて検証します。

`Menu.survives_iff` は、追加で任意の高々 *f* 系列を停止しても選択できる条件が、複合ホスト署名の共通提示と、**双方の共通名のうち予算内で使えるものに含まれるKEM系列の数が *f* より多いこと**だと示します。先に名前の共通部分を取り、その後で系列を数えます。ML-KEM-768同士でも、相手と選んだ曲線が異なれば共通名になりません。

`service_iff` は、停止ごとに選ばれる方式について、実際の提示内容に対応した成功記録を用意できるという `Prepared` を加えます。必要な記録は鍵交換フィールドの正確な長さ、鍵交換成功、ホスト鍵への信頼、Ed25519とML-DSA両成分の検証成功です。これらが満たされると同じ系列数の境界が受理にも使えます。KEMの停止とホスト署名の停止は独立に扱います。たとえばML-DSA署名の検証も同時に止まれば、この前提は崩れます。X25519の共通依存、通信相手の停止、確率的な独立性はこの系列数では評価しません。

## 3. 利用中の接続で方式を切り替える

[再鍵交換の証明](../NetworkPQC/SSH/Algorithms/Rekey.lean)は、[既存モデル](ssh.md)が扱うCurve25519単独、ML-KEM-768とX25519、sntrup761とX25519の標準名を正確に対応付けます。`choose_base` は選択結果の一致、`Instrument.accept_iff_report` は受信記録の判定が既存の `accept` に長さ・方式・複合署名検査を適用した結果と一致することを証明します。P-256、P-384、sntrup761の旧名はサイズ、交渉、受理記録までが対象です。

ML-KEM系を停止する例では、既存の接続は既にハイブリッドで、複合ホスト署名も使っています。それでも新方針には合わなくなります。モデルは[RFC 4253 §7.3の方向別切替](https://www.rfc-editor.org/rfc/rfc4253.html#section-7.3)と[同§9の再鍵交換](https://www.rfc-editor.org/rfc/rfc4253.html#section-9)に従います。成功した操作列に対する `Instrument.cutover_iff` はセッション識別子が固定であることと、次の条件を示します。

- 送信方向が最後に新方針と安全性を満たす条件は、開始時に既に満たしたか、途中でNEWKEYSを送信したことです。
- 受信方向については、開始時に既に満たしたか、途中でNEWKEYSを受信したことです。

前提は、現在の検証器に対する `Sound` と、開始時の切替待ちを `Instrument.recheck` で再検査して成功することです。`Sound` はホスト鍵の帰属、複合署名による交換記録の承認、認証済みハイブリッド交換が与える鍵の機密性を外部の保証とします。既に一方向で有効化した結果を再検査で取り消すことはできません。`Examples.stale_pending` は、停止前に承認済みのML-KEM交換が切替待ちに残っていると、再検査を省いた場合に停止後でも有効化できてしまう例です。

## 4. 再現

```sh
lake build NetworkPQC.SSH.Algorithms.Main
lake env lean --stdin <<'LEAN'
import NetworkPQC.SSH.Algorithms.Main
open NetworkPQC.SSH.Algorithms
#eval Method.all.map fun m => (m.name, m.fields, m.payload .mldsa44Ed25519)
#eval Examples.choices
#eval [Examples.groups [Examples.ml, .mlkem768nistp256, .mlkem1024nistp384],
  Examples.groups [Examples.sn, .sntrupOpenSSH], Examples.groups [Examples.ml, Examples.sn]]
#check Menu.minimum_iff
#check Menu.reserve_iff
#check service_iff
#check Instrument.cutover_iff
#check Examples.direction_iff
#check Examples.stale_pending
LEAN
```

[合成例](../NetworkPQC/SSH/Algorithms/Main.lean)の提示順はML-KEM-1024とP-384、ML-KEM-768とP-256、ML-KEM-768とX25519、sntrup761の標準名・旧名、従来方式です。6組の予算に対して、選択不可、sntrup761、sntrup761、ML-KEM-768とX25519、ML-KEM-768とP-256、ML-KEM-1024とP-384の順になります。系列数は `[1, 1, 2]` です。

この検査で用いた署名結果やホスト鍵の識別子は合成した入力です。秘密鍵演算、実際のSSHパケットの復号、利用中の実装の脆弱性、暗号方式の強度比較、接続の遅延、再鍵交換の成功率は扱いません。
