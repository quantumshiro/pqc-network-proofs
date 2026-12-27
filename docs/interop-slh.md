# SLH-DSAの署名をBGPsecの経路に載せる

今回のIPv4広告では、**全ASが同じSLH-DSA方式を使えても、通常の4,096バイトの上限では1区間も通りません**。最小の署名を使った1区間のUPDATEが7,936バイトになるためです。受信側が[拡張メッセージ対応を広告した場合](https://www.rfc-editor.org/rfc/rfc8654.html#section-4)も、65,535バイトに収まる経路は方式によって1〜8区間です。導入率に加えて、各受信側の上限と経路上の署名数を確認する必要があります。

## サイズと受理の境界

[FIPS 205 表2](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf#page=53)の12方式を対象に、SHA2とSHAKEの両方で各行を試します。公開鍵はDERのヘッダーを除いた生の長さです。公開鍵自体はUPDATEに含まれません。区間数以外の数値の単位はバイトです。

| 方式名の末尾 | 公開鍵 | 署名 | 1区間のUPDATE | 拡張時の最大区間数 | 最大区間でのUPDATE | さらに1区間の必要長 |
|---|---:|---:|---:|---:|---:|---:|
| 128s | 32 | 7,856 | 7,936 | 8 | 63,124 | 71,008 |
| 128f | 32 | 17,088 | 17,168 | 3 | 51,400 | 68,516 |
| 192s | 48 | 16,224 | 16,304 | 4 | 65,060 | 81,312 |
| 192f | 48 | 35,664 | 35,744 | 1 | 35,744 | 71,436 |
| 256s | 64 | 29,792 | 29,872 | 2 | 59,692 | 89,512 |
| 256f | 64 | 49,856 | 49,936 | 1 | 49,936 | 99,820 |

起点をAS 64496とし、次のAS番号へ順に転送します。経路は192.0.2.0/24、次ホップは192.0.2.1、各区間のpCountは1です。署名ブロックはSLH-DSAの1つだけです。経路属性の値の外に47バイト、Secure_Pathと署名ブロックの先頭に計5バイト、各区間に経路6バイト、鍵識別子20バイト、署名長2バイトと署名が必要です。[長さの式](../NetworkPQC/BGP/Capacity.lean)はこの条件で `52 + 区間数 × (28 + 署名長)` となります。追加属性や従来署名を併記すると使用できる区間数が減る場合があります。

## 実行方法

プロジェクトのルートで次のどちらかを実行します。[OpenSSL 3.5で追加されたSLH-DSA](https://docs.openssl.org/3.5/man7/EVP_PKEY-SLH-DSA/)の全12方式とコンテキスト指定が必要です。実行ファイルを変更する場合は環境変数 `OPENSSL` にパスを指定します。未対応の方式や検証エラーがあれば検査は失敗します。

```sh
python3 scripts/interop_slh.py
OPENSSL=/opt/homebrew/opt/openssl@3/bin/openssl python3 scripts/interop_slh.py
```

成功時の集計は `12 profiles, 50 OpenSSL signatures, 38 complete UPDATEs, 12 overflows OK` です。Leanの並列度は `LEAN_NUM_THREADS` で変更できます。未指定時は4です。鍵と署名は実行ごとに変わります。

## 何を照合するか

1. [Python側](../scripts/interop_slh.py)が各方式・各区間ごとに一時鍵を作り、[RFC 8205 図9](https://www.rfc-editor.org/rfc/rfc8205.html#section-5.2)に従って対象AS、過去の署名セグメント、経路、方式番号、宛先情報を組み立てます。[OpenSSLの署名・検証コマンド](https://docs.openssl.org/3.5/man1/openssl-pkeyutl/)にそのバイト列を渡し、[Pure SLH-DSAのコンテキスト](https://docs.openssl.org/3.5/man7/EVP_SIGNATURE-SLH-DSA/)に `networkPQC/BGPsec/SLH-DSA-SHA2-128s/v1` など、方式の正式名を含む文字列を指定します。秘密鍵は署名後に削除し、Leanには渡しません。
2. [Lean側](../Tests/InteropSLH.lean)では各区間の公開鍵と署名の実長を[方式別の計算値](../NetworkPQC/PQC/Signature.lean)と照合します。`Export.generate` は送信者と署名対象バイトがOpenSSLの記録に一致するときだけ、その署名を使います。1区間から上限まで38件のUPDATEをPythonとLeanで別々に構成し、全バイトの一致、受理、通常上限での拒否、従来署名も必要な方針での拒否を確認します。
3. 各方式で収まる最長のUPDATEを `Packet.receive` に渡し、[BGPsec用の検証器](../NetworkPQC/BGP/SLH.lean)が全区間を[VCVioのPure SLH-DSA検証](../NetworkPQC/PQC/SLH.lean)で確認します。さらに1区間の署名もVCVioで検証し、署名が有効でも全体が上限を超えて拒否されることを調べます。上限超過の12件は必要長を整数のまま比較し、16ビットに切り詰めたパケットは作りません。これでOpenSSLが作った50署名すべてをLeanでも検証します。短い経路などの反復判定では、公開鍵・署名対象・署名がすべて一致する場合だけ成功する照合表を併用します。
4. SHA2とSHAKEの同じ行は長さが一致します。OpenSSLでは生の公開鍵、署名対象、署名、コンテキストを固定し、公開鍵の[方式識別子](https://csrc.nist.gov/projects/computer-security-objects-register/algorithm-registration)だけを相手側に変更して、50件とも明示的な署名検証失敗になることを確認します。Leanでも各方式の起点署名でハッシュ系列だけを入れ替えて拒否を確認します。さらにOpenSSLでは宛先AS、コンテキスト、署名の1ビット、前の鍵識別子がある場合はその1ビットを個別に変更します。Leanでは各方式で短い鍵・短い署名の拒否と、1区間のUPDATEで同じ長さの改変署名の拒否を実際の検証器で確認します。

## 証明の範囲

これはOpenSSLからLeanへの相互運用テストです。実行結果を証明の前提には使いません。`BGP.SLH.needs_extended` は、このモデルのSLH-DSAを必須とする方針で受理した任意のUPDATEについて拡張上限が必要だと証明します。`BGP.SLH.safe_import` の経路の由来に関する保証には、信頼情報と署名記録に関する仮定があります。今回の検査だけで署名方式の偽造困難性や運用中のルーターとの互換性は保証できません。

方式番号 `0xFB` は[RFC 8608の文書用の値](https://www.rfc-editor.org/rfc/rfc8608.html)です。各試験で方式を1つに固定します。方式を交渉する処理や実ネットワークへの送信は行いません。

## 逆方向の任意テストでLeanからOpenSSLへ渡す

[別のスクリプト](../scripts/emit_slh.py)では、[Lean側](../Tests/EmitSLH.lean)の[送信者](slh-sender.md)がVCVioで鍵を生成し、AS 64496からAS 64497への1区間を署名します。`Export.generate` が生成したUPDATEを `Packet.receive` に渡して、拡張上限で受理し、通常上限で拒否することを確認します。

Python側では署名対象とUPDATE全体を独立に組み立ててLeanの出力と全バイトを比較し、生の公開鍵に方式識別子を付けてOpenSSLで署名を検証します。ハッシュ系列の識別子、コンテキスト、宛先AS、署名の1ビットを個別に変更した4通りでは、OpenSSLの明示的な署名検証失敗を要求します。

**鍵生成の3つのシードと署名用の乱数入力はすべて公開の固定値です。** それぞれ0、32、64、96から始まる連続した整数を、方式のパラメータ `n` バイトずつ使います。実運用には使えません。処理はローカルで完結し、公開鍵、署名対象、署名、UPDATEを一時ディレクトリに書き出して検査後に削除します。

```sh
python3 scripts/emit_slh.py --native --all
python3 scripts/emit_slh.py
OPENSSL=/opt/homebrew/opt/openssl@3/bin/openssl python3 scripts/emit_slh.py SLH-DSA-SHAKE-128f
```

`--native --all` ではLeanの送信処理を `lake build emitSLH` でコンパイルし、全12方式を順番に実行します。署名生成にはどちらの実行方法でも同じVCVioのLean実装を使います。OpenSSL 3.6.3と4.1.0の両方で、全12方式の正常な12件の検証と、計48件の変更に対する拒否を確認しました。macOS arm64とOpenSSL 4.1.0で、コンパイル後の各方式の実行時間を合計すると約233秒でした。計測には各方式の起動、鍵生成、広告の生成、受信検査、PythonとOpenSSLによる検査を含みます。実際のルーターの性能を示す値ではありません。

引数を省くと `lean --run` でSHA2-128fとSHAKE-128fを順番に実行します。どちらも公開鍵32バイト、署名17,088バイト、UPDATE 17,168バイトです。FIPS 205の正式名を指定して個別にも実行できます。

ビルド済みの環境での実行例です。macOS arm64、Lean 4.37.0で `lake env lean --run` の起動から終了までを測りました。送信処理では署名用の鍵を再計算するため、表のUPDATE生成時間にはその計算も含まれます。

| 方式 | 公開鍵生成 | UPDATE生成 | 受信検査 | Lean起動を含む合計 |
|---|---:|---:|---:|---:|
| SHA2-128f | 2.1秒 | 52.5秒 | 3.2秒 | 63.4秒 |
| SHAKE-128f | 0.9秒 | 22.7秒 | 1.5秒 | 31.2秒 |

表にはPythonとOpenSSLの処理を含めていません。別の実行で `python3 scripts/emit_slh.py` 全体を測ると、ビルド済み環境で2方式合わせて約103秒でした。逆方向のテストは `scripts/check.py --interop` に含めず、必要なときに単独で実行します。
