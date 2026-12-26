# 再現手順と検査範囲

プロジェクトのルートで実行します。通常の検査では外部ルーターやRPKIリポジトリに接続しません。初回のツールチェーン、依存ソース、Mathlibのキャッシュの取得にはネットワーク接続が必要です。

## 1. ツールと依存

| 項目 | 検査に使用したバージョン |
|---|---|
| Lean | [4.37.0](../lean-toolchain) |
| Mathlib | [v4.37.0](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a) |
| VCVio | [72d5a068](https://github.com/Verified-zkEVM/VCVio/tree/72d5a06854a24492ca40b65f7c91b65c7023057a) |
| 検査スクリプト | Python 3.14.6。標準ライブラリだけを使用 |
| 任意の署名テスト | OpenSSL 4.1.0と3.6.3を使用。3種のML-DSAとコンテキストの指定、ECDSA P-256を使用 |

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
4. [計算ツール](../Tools/Plan.lean)の正常入力とエラー入力をテストします。
5. `lake env leanchecker --verbose NetworkPQC` でプロジェクトのカーネル検査を再実行します。ビルド済みの依存ライブラリ全体の独立再証明や、Leanカーネル自体の検証までは行いません。

変更中は `python3 scripts/check.py --skip-replay` で最後の再検査だけ省けます。最終確認には通常のコマンドを使います。ビルドと監査が成功しても、外部ライブラリの前提が実ネットワークで満たされることや、[数理モデル](model.md)がすべての標準動作を含むことは別途確認が必要です。

## 3. OpenSSLとの相互運用

```sh
openssl version
python3 scripts/check.py --interop
```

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

ECDSA側は[OpenSSLの署名・検証コマンド](https://docs.openssl.org/3.6/man1/openssl-dgst/)で検証済みの2件の組（公開鍵、署名入力、署名）をLeanへ渡し、完全に一致する場合に限って検証成功と扱います。任意のECDSA署名を検証する実装はLeanに含めていません。下表の長さはML-DSAのみを含む広告についての値です。併記した場合の長さはECDSAのDER表現により変わります。

Lean側の鍵生成には公開された固定のテスト用シードを使います。実運用の鍵生成には使えません。OpenSSL側の秘密鍵をLeanへ読み込むことはありません。生成物は一時ディレクトリから外に送信しません。

| 方式 | 2区間のUPDATE長 | OpenSSL署名をLeanで検証 | Lean署名をOpenSSLで検証 |
|---|---:|---|---|
| ML-DSA-44 | 4,948バイト | 成功 | 成功 |
| ML-DSA-65 | 6,726バイト | 成功 | 成功 |
| ML-DSA-87 | 9,362バイト | 成功 | 成功 |

これは暗号実装と実験用の符号化を照合する実行テストです。運用中のBGPsecルーターとの相互運用、証明書の相互運用、標準プロファイルへの準拠を示すものではありません。

## 4. 計算と定理の確認

```sh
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
#check NetworkPQC.BGP.Placement.safe_simultaneous_iff
#check NetworkPQC.BGP.Placement.Demand.robust_safe_iff
#check NetworkPQC.BGP.Placement.Demand.reserve_spec
#check NetworkPQC.BGP.Placement.Demand.budget_window
#check NetworkPQC.BGP.TraceRisk.network_bound
#check NetworkPQC.BGP.TraceRisk.charged_network
#check NetworkPQC.Threshold.Ballots.protected_iff
#check NetworkPQC.Threshold.arbitrary_handover_iff
```
