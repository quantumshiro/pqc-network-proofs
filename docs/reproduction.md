# 再現手順と検査範囲

プロジェクトのルートで実行します。通常の検査では外部ルーターやRPKIリポジトリに接続しません。初回のツールチェーン、依存ソース、Mathlibのキャッシュの取得にはネットワーク接続が必要です。

## 1. ツールと依存

| 項目 | 検査に使用したバージョン |
|---|---|
| Lean | [4.37.0](../lean-toolchain) |
| Mathlib | [v4.37.0](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a) |
| VCVio | [72d5a068](https://github.com/Verified-zkEVM/VCVio/tree/72d5a06854a24492ca40b65f7c91b65c7023057a) |
| 検査スクリプト | Python 3.14.6。標準ライブラリだけを使用 |
| 任意の署名テスト | OpenSSL 4.1.0と3.6.3を使用。ML-DSA 3方式、SLH-DSA 12方式、コンテキスト指定、ECDSA P-256を使用 |

[公開鍵と署名の長さの証明](../NetworkPQC/BGP/Codec.lean)はVCVio内の非公開の補助定理も `import all` で読み込みます。依存先を更新する場合は全検査をやり直してください。

[Elan](https://github.com/leanprover/elan)、Git、Python 3を用意します。依存の指定は [lakefile.toml](../lakefile.toml)、具体的なリビジョンは [lake-manifest.json](../lake-manifest.json) にあります。検証時の依存ディレクトリはビルド成果物を含め約8 GiBでした。Lean本体、ダウンロード時の一時ファイル、キャッシュ領域は別途必要です。

```sh
lean --version
lake exe cache get
python3 scripts/check.py
```

固定した依存関係を使う通常の再現に `lake update` は不要です。キャッシュを利用できない場合は依存ソースからのビルドに時間がかかります。メモリ使用量を抑えたい場合は `LEAN_NUM_THREADS=2 python3 scripts/check.py` を使えます。

## 2. 何が検査されるか

[`scripts/check.py`](../scripts/check.py) は以下の処理を失敗時に停止する形で実行します。

1. `lake build` で [ルートモジュール](../NetworkPQC.lean) と依存先をビルドします。プロジェクトでは `autoImplicit = false` と `warningAsError = true` を指定しています。
2. [`Tests/Audit.lean`](../Tests/Audit.lean) がプロジェクトの公開・非公開・自動生成された宣言の公理依存をたどります。許容するのは `propext`、`Classical.choice`、`Quot.sound` だけです。未証明の穴やネイティブ評価を公理として使った宣言など、ほかの公理への依存があると失敗します。表示される宣言数には自動生成された補題も含まれます。
3. `NetworkPQC/` 以下のすべてのLeanファイルが監査対象になったかを照合します。新しいモジュールを作成しただけでインポートしていない場合も失敗します。
4. [配置計算](../Tools/Plan.lean)と[導入率集計](../Tools/Adoption.lean)の正常入力・エラー入力をテストします。導入率の検査には5 IDの266通りの台数の組と、[比較ページ](adoption-lab.html)内の288通りの判定の照合を含みます。[6プロトコルの合成例](../examples/Protocols.lean)も計算し、期待値を照合します。
5. [切替計算](../Tools/Waves.lean)では不正な入力と改変した証明書の拒否、[切替比較ページ](waves-lab.html)に埋め込んだ80通りの表と8通りのサイズ条件を確認します。[独立した列挙検査](../scripts/verify_waves.py)では25,643件について、最小台数、必要な集合、上限と保留、反映途中の条件、BGPsecのメッセージ長を照合します。
6. [方式比較](algorithms.md)の5入力 × 17方式を独立に検査し、10通りの導入条件を集合の列挙と照合します。[方式比較画面](algorithms-lab.html)のパラメータと各プロトコルのデータ、[署名方式の238行](../examples/algorithm-results.csv)、[IKEv2の24行](../examples/ikev2-results.csv)、[SSHの6行](../examples/ssh-results.csv)をLeanの出力と照合します。ブラウザー上での入力処理と表示は証明の対象外です。
7. `lake env leanchecker --verbose NetworkPQC` でプロジェクトのカーネル検査を再実行します。ビルド済みの依存ライブラリ全体の独立再証明や、Leanカーネル自体の検証までは行いません。

変更中は `python3 scripts/check.py --skip-replay` で最後の再検査だけ省けます。最終確認には通常のコマンドを使います。ビルドと監査が成功しても、外部ライブラリの前提が実ネットワークで満たされることや、[数理モデル](model.md)がすべての標準動作を含むことは別途確認が必要です。

### 比較画面も検査する場合

[任意のブラウザーテスト](../scripts/check_lab.cjs)は、オフラインで6画面を開き、5種類の表示幅、数値の境界、CSVの保存を確認します。BGPsecでは画面から10通りの設定を実際に保存し、`Tools/Waves.lean --compare-json` に渡して170行の判定と40個の集計値を照合します。例えば、1バイトの差でSSHの候補が変わる場合や、IKEv2で追加鍵交換が収まっても認証が収まらない場合も試せます。

通常のLean検査にはNode.jsやChromeは不要です。次はNode.js、npm、Google ChromeがあるmacOSでの実行例です。Chromiumの場所を明示する場合は `CHROME_BIN` に実行ファイルのパスを指定します。

```sh
npm install --prefix .lake/browser-test --no-save --no-package-lock --ignore-scripts playwright-core@1.66.1
NODE_PATH="$PWD/.lake/browser-test/node_modules" node scripts/check_lab.cjs
```

## 3. OpenSSLとの相互運用

```sh
openssl version
python3 scripts/check.py --interop
```

`--interop` はML-DSAとSLH-DSAの両方を実行します。片方だけを検査する場合は、ビルド後に `python3 scripts/interop.py` または `python3 scripts/interop_slh.py` を使います。

OpenSSLの実行ファイルを選ぶには環境変数 `OPENSSL` を指定します。macOSで別のOpenSSLを使った検査例を示します。

```sh
OPENSSL=/opt/homebrew/opt/openssl@3/bin/openssl python3 scripts/interop.py
```

[Python側](../scripts/interop.py)はローカルの一時ディレクトリ内で、ML-DSAの各試験について起点・中継用にそれぞれML-DSA鍵とECDSA鍵を生成します。起点AS 64496、中継AS 64497、受信AS 64498、宛先192.0.2.0/24、次ホップ192.0.2.1という合成例です。SKIは固定したテスト値です。署名対象とUPDATE全体をPythonで組み立て、[Lean側](../Tests/Interop.lean)で以下を確かめます。

- 署名対象の全バイト列とUPDATE全体が別々の実装で一致する。
- OpenSSLで生成した起点・中継のML-DSA署名をLeanで検証でき、PQC必須・拡張上限の条件で受理される。
- ECDSA P-256とML-DSAを併記した広告は `dual` で受理される。ML-DSA側だけ短くして各長さ欄を再計算した場合、従来署名の有効性は残る。標準のブロック判定と `legacy` は通り、`dual` と `pqOnly` は拒否する。逆にECDSA側の署名だけが無効でも、`pqOnly` は有効な耐量子署名を受理する。
- 従来方式から両方式、耐量子方式必須へ進んだ受信者が、入力バイト列から同じ経路を選ぶ。拡張上限を取り消してから元に戻しただけでは経路が復活しない。
- 受信上限不足、従来署名が必要なときの欠落、対象AS変更、pCount変更、署名切詰め、長さフィールド変更、属性フラグ変更、方式番号変更、宛先の変更、途中で切れた入力、末尾データを拒否する。
- Leanで生成した署名をバイト列にしてから復号すると、コミットメントのハッシュ値、応答、ヒントの3成分が元と一致し、Leanでも検証できる。
- 逆方向に、[Leanの参照送信者](../NetworkPQC/BGP/Sender.lean)が起点と中継で異なる鍵を使い1つのUPDATEを生成する。Pythonで双方の署名入力とUPDATEを独立に再構成して全バイトを照合し、各署名をOpenSSLで検証する。試行回数上限を0にした場合、署名列は生成されない。

[使用記録のテスト](../Tests/Interop.lean)では、Leanで生成した2区間の署名入力を同じ試験用の鍵と乱数で再評価します。署名した2 ASと検証した1 ASが重複せずに記録されること、同じ広告の検証を繰り返しても受信者は1 ASと数えること、PQC検証失敗を成功件数に含めないことを確認します。さらに各区間の入力と出力がすべて照合できること、署名イベントを1件除くと照合が成立しないことも確認します。

ECDSA側は[OpenSSLの署名・検証コマンド](https://docs.openssl.org/3.6/man1/openssl-dgst/)で検証済みの2件の組（公開鍵、署名入力、署名）をLeanへ渡し、完全に一致する場合に限って検証成功と扱います。任意のECDSA署名を検証する実装はLeanに含めていません。下表の長さはML-DSAのみを含む広告についての値です。併記した場合の長さはECDSAのDER表現により変わります。

Lean側の鍵生成には公開された固定のテスト用シードを使います。実運用の鍵生成には使えません。OpenSSL側の秘密鍵をLeanへ読み込むことはありません。生成物は一時ディレクトリから外に送信しません。

| 方式 | 2区間のUPDATE長 | OpenSSL署名をLeanで検証 | Lean署名をOpenSSLで検証 |
|---|---:|---|---|
| ML-DSA-44 | 4,948バイト | 成功 | 成功 |
| ML-DSA-65 | 6,726バイト | 成功 | 成功 |
| ML-DSA-87 | 9,362バイト | 成功 | 成功 |

[SLH-DSAの検査](interop-slh.md)では全12方式で、OpenSSLの50署名、受信上限以内の38広告と上限を超えた12件を検査します。最長の各広告をVCVioで検証し、同じ長さの別方式・改変署名などが拒否されることも確認します。送信側の正当性と経路上の条件は[SLH-DSA送信者の定理](slh-sender.md)を参照してください。

SLH-DSAの逆方向は次の追加テストで実行します。初回に `lake build emitSLH` でLeanの送信処理をコンパイルします。通常の `lake build` にはこの実行ファイルを含めていません。全12方式でLeanが1区間のUPDATEを生成し、Pythonでの再構成と全バイトを比較します。OpenSSLが正常な12署名を受け入れ、個別に変更した計48件を拒否することも検査します。

```sh
python3 scripts/emit_slh.py --native --all
```

これは暗号実装と実験用の符号化を照合する実行テストです。運用中のBGPsecルーターとの相互運用、証明書の相互運用、標準プロファイルへの準拠を示すものではありません。

## 4. 計算と定理の確認

方式を変更する場合は[入力形式と読み方](algorithms.md)を参照してください。最初の2コマンドは同じ経路の単独と併記を、続くコマンドは5つの配置例とプロトコル横断の結果を表示します。

```sh
lake env lean --run Tools/Plan.lean bgp SLH-DSA-SHA2-128s pq 4 24 8 2000
lake env lean --run Tools/Plan.lean bgp SLH-DSA-SHA2-128s dual 4 24 8 2000
lake env lean --run Tools/Waves.lean --compare examples/algorithms.json
lake env lean --run Tools/Algorithms.lean --csv
```

6つのプロトコルの違いは、ビルド後に以下の1コマンドで比較できます。各行の条件と成否は同じ順序です。計算結果が想定と違う場合はエラーになります。

```sh
lake env lean --run examples/Protocols.lean
```

| 合成例 | 変える条件 | 計算結果 |
|---|---|---|
| BGPsec | 5 ASで同じ実装・使用・必須率のまま役割を変更 | 受信方針と署名者が両方そろう、署名者が不足、受信方針に例外がある、の3通り |
| BGPsec | IPv4・IPv6の受信方針と署名停止数 | 同じ必須率で結果が変わる。署名停止を0、1、2か所許す場合は順に2件変更、3件変更、達成不能 |
| BGPsec | 先頭から0、1、2接続の上限を拡張 | 最小同時切替台数は3、2、1台。切替時刻10〜13、遅延1〜4では時刻6〜11の送信に併記または保留が必要 |
| DNSSEC | 中間の署名サイト、TCP再試行の可否 | 経路上の署名が欠けると失敗。拡大した応答に対し再試行が可能だと取得できる例も確認 |
| TLS | サーバー選好と発行者署名 | 局所でPQCを必須にした場合の失敗と、従来の発行者署名だけが残る場合を確認 |
| TLS再開 | 旧認証から新たなハイブリッド鍵交換。0-RTT記録を管理する独立ゾーン数 | 新しい交換だけでは起点の両保証はそろわない。同じ早期データの受理回数は1回または2回 |
| QUIC | 検証前に受信したバイト数 | 3,820バイトの合成応答は1,273バイト受信で不足、1,274バイトで上限内 |
| IKEv2 | 往復数、認証方式、追加交換の完了数 | 1つの追加交換を必須にした例では2往復で不足、3往復で成立。認証条件も別に必要 |
| SSH | 4クライアントと4サーバーが提示する方式、変更を巻き戻せる台数 | 最初は11/16組が対応。全組には3台の追加対応。指定3接続で巻き戻しを0、1、2台許すと最小1台、3台、達成不能 |

[導入率の計算](adoption-methods.md)、[接続別の検査](bgp-sessions.md)、[切替順序の計算](migration-waves.md)で入力と出力を説明します。大規模テストも合成した入力だけを使います。

```sh
lake env lean --run Tools/Waves.lean examples/waves.json
lake env lean --run Tools/Waves.lean --json examples/waves.json
lake env lean --run Tools/Waves.lean --guard 10 13 1 4 examples/waves.json
python3 scripts/verify_waves.py --stress 10000
lake env lean --run Tools/Plan.lean help
lake env lean --run Tools/Plan.lean quorum 100 67 5 80
lake env lean --run Tools/Plan.lean routes 4 1,2 3,4
lake env lean --run Tools/Plan.lean separate 100 10 3 2
lake env lean --run Tools/Plan.lean network 4 '1,2|3,4' '1,3|2,4'
lake env lean --run Tools/Plan.lean reserve 5 1 '1|2|3' '2|3|4'
lake env lean --run Tools/Plan.lean window 5 1 44 2 620 100 2 2 1 '1|2|3' '2|3|4'
lake env lean --run Tools/Plan.lean losses 4 1 1,2 1,3
lake env lean --run Tools/Plan.lean uniform 10 7 3
lake env lean --run Tools/Plan.lean bgp 44 dual 4 24 26 0
lake env lean --run Tools/Plan.lean queue 2000000 500000 0 796068
```

計算機はLeanで検証した関数と式を使います。引数の解釈、文字列への整形、手入力した候補の妥当性は数学的な保証に含みません。[必要台数](thresholds.md)の表と[実行可能な例](../NetworkPQC/Examples/Thresholds.lean)が期待値です。

主定理の型は、プロジェクト内で以下を含むLeanファイルを開いて確認できます。

```lean
import NetworkPQC
#check NetworkPQC.BGP.migration_from_packets
#check NetworkPQC.BGP.migration_from_roots
#check NetworkPQC.BGP.Packet.receive_iff
#check NetworkPQC.BGP.ML.Sender.transmit_iff
#check NetworkPQC.BGP.SLH.Sender.transmit_iff
#check NetworkPQC.BGP.Algorithms.receive_safe
#check NetworkPQC.BGP.Algorithms.Campaign.guaranteed_iff
#check NetworkPQC.BGP.Algorithms.Line.work_iff
#check NetworkPQC.PQC.Common.planned_groups_iff
#check NetworkPQC.PQC.family_quota
#check NetworkPQC.BGP.Placement.safe_simultaneous_iff
#check NetworkPQC.BGP.Placement.Demand.robust_safe_iff
#check NetworkPQC.BGP.Placement.Demand.reserve_spec
#check NetworkPQC.BGP.Placement.Demand.budget_window
#check NetworkPQC.BGP.TraceRisk.network_bound
#check NetworkPQC.BGP.TraceRisk.charged_network
#check NetworkPQC.Threshold.Ballots.protected_iff
#check NetworkPQC.Threshold.arbitrary_handover_iff
#check NetworkPQC.Adoption.secured_iff
#check NetworkPQC.Adoption.three_planned_iff
#check NetworkPQC.Adoption.three_arbitrary_iff
#check NetworkPQC.Adoption.Coverage.attainable_iff
#check NetworkPQC.Adoption.regression_iff
#check NetworkPQC.Adoption.Sampling.tally_eq
#check NetworkPQC.BGP.Rollout.inbound
#check NetworkPQC.BGP.Rollout.planned_iff
#check NetworkPQC.BGP.Rollout.arbitrary_iff
#check NetworkPQC.BGP.Rollout.with_verifiers_iff
#check NetworkPQC.BGP.Measurement.matched_safe
#check NetworkPQC.BGP.Measurement.witnessed_users
#check NetworkPQC.BGP.Transition.coordinated_iff
#check NetworkPQC.Threshold.Participation.both_iff
#check NetworkPQC.DNSSEC.migration
#check NetworkPQC.TLS.Deployment.guaranteed_iff
#check NetworkPQC.TLS.preserve_and_protect_iff
#check NetworkPQC.QUIC.minimum_input_iff
#check NetworkPQC.QUIC.offer_iff
#check NetworkPQC.IKEv2.strict_safe
#check NetworkPQC.IKEv2.within_budget_iff
#check NetworkPQC.SSH.Fleet.minimum_service_iff
#check NetworkPQC.SSH.Links.checked_budget_iff
#check NetworkPQC.BGP.Sessions.Book.suggest_protected
#check NetworkPQC.TLS.Resumption.migration_iff
#check NetworkPQC.TLS.Resumption.Cohort.guaranteed_iff
#check NetworkPQC.Migration.checkpoint_iff
#check NetworkPQC.Migration.Certificate.fits_interleaved_iff
#check NetworkPQC.BGP.Waves.checked_rollout_iff
#check NetworkPQC.BGP.Waves.Rollout.target_service
#check NetworkPQC.Examples.Certified.future
#check NetworkPQC.BGP.Waves.continuous_minimum
#check NetworkPQC.BGP.Waves.Feed.hold_budget_iff
```
