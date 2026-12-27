# 耐量子署名への段階移行で経路広告を維持できる条件

**BGPsecの部分導入と方式選択の形式検証**

日本語の技術報告です。日英の要旨、TikZの図、形式証明と計算例、関連文献、再現手順を収録しています。

[組版済みPDF](../output/pdf/pqc-network-proofs-ja.pdf) · [主原稿](main.tex) · [本文](sections/) · [TikZ図](figures/) · [文献](references.bib) · [補足証明](Checks.lean)

## 読みどころ

- **第2〜3節**　受理した経路の由来を保証できる条件と、実装・使用・必須化の割合が同じでも保護範囲が異なる理由を示します。
- **第4〜5節**　片側だけの変更が許されない接続から依存グラフを作ります。図6では、8区間の広告で両署名の併記が難しくなる境界を示します。
- **第6〜7節**　移行先を選び直す条件を、方式ごとの停止、系統の停止、複数の方式に影響する停止に分けます。図7と図8は、同じ3拠点の例です。
- **第8〜9節**　DNSSEC、TLS 1.3、QUIC、IKEv2、SSHとの比較、Leanの証明検査、有限の照合、OpenSSLとの双方向試験を扱います。

本稿の数値は指定した入力に関する境界と合成例です。実際のインターネットに必要な導入率の推定、署名方式自体の耐量子安全性の証明、特定製品の検証は範囲外です。

## 原稿のビルド

リポジトリのルートまたはソースZIPを展開したディレクトリで実行します。通常の組版にLeanやネットワーク接続は不要です。ZIP版は `paper/` と `examples/` を同じ階層に置いてください。

```sh
make -C paper
make -C paper check
```

- TeX Live 2025のLuaLaTeX、LuaTeX-ja、latexmk、Biber、BibLaTeX、TikZを使って組版しました。フォントには原ノ味、Libertinus、Inconsolataを使用します。TeX Liveのフル構成で確認しています。
- `check` にはPython 3.9以降とPopplerの `pdftotext`、`pdffonts`、`pdfimages`、`pdfinfo` が必要です。文献、図、フォント、証明リンクを検査し、CSVと表の数値を照合します。リポジトリ全体がある場合はリンク先のLean宣言名と行番号も調べます。
- PDFは `output/pdf/pqc-network-proofs-ja.pdf`、補助ファイルは `paper/build/` に出力します。`make -C paper archive` は検査後に `zip` コマンドで `output/pqc-network-proofs-tex.zip` を作ります。
- 著者・所属は空欄です。[metadata.tex](metadata.tex) の `\AuthorName`、`\Affiliation`、`\AuthorDisclosure` は著者確認後に設定できます。原稿を改訂したら、参照する研究コードの版と付録のリンクも確認してください。

## 証明の再検査

基礎となる研究コードを [39f25af3c2aa](https://github.com/quantumshiro/pqc-network-proofs/tree/39f25af3c2aaab86f2883d990d6c40246568d181) に固定しました。補足証明は原稿に付属します。ZIP版から再検査する場合は、この版のリポジトリのルートに `paper/` を置きます。Lean 4.37.0と依存ライブラリを用意する手順は [再現ガイド](https://github.com/quantumshiro/pqc-network-proofs/blob/39f25af3c2aaab86f2883d990d6c40246568d181/docs/reproduction.md) にあります。

```sh
lake exe cache get
make -C paper proof
```

| 補足証明の宣言 | 対応する記述 |
|---|---|
| `Paper.atomic`、`Paper.partialVisibility` | 系4。両方のハッシュ関数と任意の正の接続数で、追加属性長と切替予算の必要十分条件を示します。 |
| `Paper.Survivors.coordinated` | 定理7。停止後の各候補集合と交わる最小の共通集合を事前に用意できる条件を示します。 |
| `Paper.Survivors.arbitrary` | 定理7。配置が未知なら、どの停止後も未対応の組の総数より多く候補が残ることが必要十分です。 |
| `Paper.Survivors.exampleCoordinated`、`Paper.Survivors.exampleArbitrary` | 図8。3拠点、15方式、8通りの停止に対する最低対応数をそれぞれ3と15と証明します。 |

付録の一覧は基礎となる研究コードの定理にリンクします。全モジュールの検査とOpenSSLによる実行試験は別に実行できます。これらの試験には、対象方式と署名コンテキストに対応するOpenSSLが必要です。

```sh
python3 scripts/check.py --interop
python3 scripts/emit_slh.py --native --all
lake env lean --run Tools/Waves.lean --compare examples/algorithms.json
```

SLH-DSAの逆方向試験では公開の試験入力を使います。実験用の方式番号は文書用で、実ネットワークへの広告や方式交渉は行いません。
