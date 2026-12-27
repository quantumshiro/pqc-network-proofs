# 文献と形式化の対応

調査基準日は2026年12月27日です。対象はBGPsecの経路広告、資源公開鍵基盤（RPKI）、PQCの部分導入、複数署名、ネットワーク上のサイズ制約、分散承認です。プロトコル上の事実はRFCとIANA、署名長と署名入力はNIST規格、実装の定理は固定した依存ソースで照合しました。論文の観測結果、移行案、本モデルの方針を以下で区別します。

[プロトコルの比較](architectures.md)には6プロトコルの主定理と適用範囲をまとめています。追加の文献と規格の該当節は、[DNSSEC](dnssec.md)、[TLS 1.3](tls.md)と[再開](tls-resumption.md)、[QUIC](quic.md)、[IKEv2](ikev2.md)、[SSH](ssh.md)の解説で、それぞれの証明と対応付けました。

## 1. 問題をどう選んだか

| 資料 | 読み取れること | 採用した検証課題 |
|---|---|---|
| Pioppini, Lin, Kwon & Perrig (2026), [Routing Security in the Post-Quantum Future](https://netsec.ethz.ch/publications/papers/2026_hotnets_routing.pdf), [HotNets ’26](https://doi.org/10.1145/3847290.3859936), 図1とBGPsecの節 | 2026年7月13日のRoute Views 2の約1,816万ASパスから試算。ML-DSA-44を使うとほぼすべてが4 KiBを超え、同標本では拡張サイズに収まった。移行時の署名併記と全経路での対応にも課題がある | 観測された分布を普遍的な上限に置き換えず、[任意の区間数での条件](../NetworkPQC/BGP/Capacity.lean)と[併記だけが失敗する例](../NetworkPQC/BGP/Profiles.lean)を証明 |
| Lychev, Goldberg & Schapira (2013), [BGP Security in Partial Deployment](https://www.cs.bu.edu/fac/goldbe/papers/partialSec.pdf), [SIGCOMM ’13](https://doi.org/10.1145/2486001.2486010), §3.2・結論 | 経路検証を部分導入したときの効果は、セキュリティを経路選択でどの程度優先するかにも依存する。PQC導入率を測った研究ではない | [受理と順位付けを分離](../NetworkPQC/BGP/Routing.lean)し、[同じ導入台数でも経路被覆が異なる場合](../NetworkPQC/Examples/Thresholds.lean)を構成 |
| Chen, Jia, Xu, Luo, Zhou & Loo, [A Program Logic for Verifying Secure Routing Protocols](https://arxiv.org/abs/1510.03531), [技術報告版の図15](https://arxiv.org/pdf/1510.03531#page=20) | SANDLog上で分散プログラムの不変条件を扱い、S-BGPの経路について再帰的な `goodPath` を定義 | [誠実なASに対する経路部分ごとの広告意思](../NetworkPQC/BGP/Provenance.lean)と[全操作列での不変条件](../NetworkPQC/Core/Network.lean)を分けた。S-BGPの定理をBGPsecにそのまま適用していない |
| Doesburg (2025), [Post-Quantum Cryptography for the RPKI](https://www.sidnlabs.nl/downloads/6mCHukPGqoY0ojSMqfIadD/3dd4a89b54d6eb38bf634076505eec8c/PQC_for_the_RPKI.pdf), 修士論文 | 証明書や署名付きオブジェクトのサイズと処理費用、関連プロトコル、混在ツリーへの移行案を扱う | [発行側の方式とルーターの主体鍵方式を別に管理](../NetworkPQC/BGP/RPKI.lean)。混在チェーンから同一方式の証明を導かない |
| Li, Li & Chung (2026), [pqRPKI](https://arxiv.org/abs/2603.06968), プレプリントの要旨 | マニフェストへ検証資料を移し、差分同期と一括検証を行う構成を提案 | リポジトリの配布・再検証コストと、1件のBGP UPDATEでの署名サイズを区別。マニフェストの変更は今回の証明外 |
| Yoshikawa & Velvindron (2026-12-16), [PQC for RPKI, draft-ietf-sidrops-pqc-rpki-00](https://datatracker.ietf.org/doc/html/draft-ietf-sidrops-pqc-rpki-00), §§3, 7 | 新旧の検証結果や混在ツリーの実験を報告。BGPsecルーター証明書への発行者署名を扱う一方、経路広告のPQC方式は規定しない | 方式別の[検証用データ](../NetworkPQC/BGP/RPKI.lean)と[経路署名プロファイル](../NetworkPQC/BGP/MLDSA.lean)を分離。作業中のInternet-Draftを運用許可の根拠にしていない |

上記HotNets論文の**標本で拡張上限に収まった**という結果は、任意の経路長や従来署名を併記する期間の保証にはなりません。Leanの26区間の例は選んだ形式の境界値であり、26区間の経路が何割存在するかは示しません。両者は異なる問いに答えています。

## 2. BGPとRPKIの仕様

| 参照した規格 | モデルとの関係 |
|---|---|
| [RFC 7132](https://www.rfc-editor.org/rfc/rfc7132.html), [RFC 7353 §4](https://www.rfc-editor.org/rfc/rfc7353.html#section-4), [RFC 8205 §9](https://www.rfc-editor.org/rfc/rfc8205.html#section-9) | 経路広告の保護対象と限界を確認。広告の意思と実際のパケット配送を区別し、[撤回後の再送例](../NetworkPQC/Examples/Scenarios.lean)を残す |
| [RFC 8205 §3](https://www.rfc-editor.org/rfc/rfc8205.html#section-3), [§4](https://www.rfc-editor.org/rfc/rfc8205.html#section-4), [§5.2](https://www.rfc-editor.org/rfc/rfc8205.html#section-5.2) | セグメント、署名ブロック、SKI、対象AS、図9のバイト順、ブロック内の全署名検査とブロック間のOR。[参照モデル](../NetworkPQC/BGP/Validation.lean)は扱う形式を限定 |
| [RFC 8205 §6.1](https://www.rfc-editor.org/rfc/rfc8205.html#section-6.1), [RFC 8207](https://www.rfc-editor.org/rfc/rfc8207.html) | 並行する署名方式と部分導入の運用を確認。受信者の `legacy → dual → pqOnly` は本プロジェクトの追加方針。局所方針の変更だけで全ASの切替が完了するとは仮定しない |
| [RFC 8205 §§4.2–4.3](https://www.rfc-editor.org/rfc/rfc8205.html#section-4.2), [RFC 8206](https://www.rfc-editor.org/rfc/rfc8206.html) | ルートサーバー、AS連合、AS番号移行でpCountを0にできる場合がある。この例外を除き通常ASと正のpCountに制限 |
| [RFC 4271 §4.3](https://www.rfc-editor.org/rfc/rfc4271.html#section-4.3), [RFC 4760 §3](https://www.rfc-editor.org/rfc/rfc4760.html#section-3), [RFC 2545 §3](https://www.rfc-editor.org/rfc/rfc2545.html#section-3), [BGP属性番号](https://www.iana.org/assignments/bgp-parameters/bgp-parameters.xhtml) | UPDATE全体の固定費、MP_REACH_NLRI、次ホップ長、BGPsec_PATHの属性番号33を[符号化](../NetworkPQC/BGP/Packet.lean)に反映 |
| [RFC 8654 §4](https://www.rfc-editor.org/rfc/rfc8654.html#section-4) | 受信方向の拡張機能とUPDATEの4,096／65,535バイト制約を[各リンク](../NetworkPQC/BGP/Deployment.lean)に適用 |
| [RFC 8608](https://www.rfc-editor.org/rfc/rfc8608.html), [RFC 3279 §2.2.3](https://www.rfc-editor.org/rfc/rfc3279.html#section-2.2.3), [IANA BGPsec Algorithm Suites](https://www.iana.org/assignments/rpki/rpki.xhtml) | 方式 `0x01` はECDSA P-256とSHA-256。DER署名は可変長。試算の72バイトは1シナリオ。文書用範囲 `0xFB–0xFE` の先頭値をテストに使用 |
| [RFC 6811 §2](https://www.rfc-editor.org/rfc/rfc6811.html#section-2), [RFC 8481](https://www.rfc-editor.org/rfc/rfc8481.html), [RFC 9582](https://www.rfc-editor.org/rfc/rfc9582.html) | [起点検証](../NetworkPQC/BGP/Origin.lean)で被覆、マッチ、該当なしを区別。VRPに基づく判定と経路採用方針を分離 |
| [RFC 6480](https://www.rfc-editor.org/rfc/rfc6480.html), [RFC 6487 §7](https://www.rfc-editor.org/rfc/rfc6487.html#section-7), [RFC 8209](https://www.rfc-editor.org/rfc/rfc8209.html) | 信頼点、資源の包含、ルーター鍵。実際の証明書検査のうち[抽象化した線形委任](../NetworkPQC/Core/Authority.lean)のみを証明 |
| [RFC 6916 §§5–7](https://www.rfc-editor.org/rfc/rfc6916.html#section-5), [RFC 7935](https://www.rfc-editor.org/rfc/rfc7935.html) | RPKIでの新旧方式の移行・署名プロファイルを参照。モデルのPQC発行経路は設計評価の対象 |

## 3. 署名方式とLeanの外部依存

- [NIST FIPS 204](https://nvlpubs.nist.gov/nistpubs/fips/nist.fips.204.pdf) の表2の3種類の署名長と、アルゴリズム2・3の入力構成を参照しました。署名長は [VCVioのパラメータ](https://github.com/Verified-zkEVM/VCVio/blob/72d5a06854a24492ca40b65f7c91b65c7023057a/LatticeCrypto/MLDSA/Params.lean) の値を読み、[数値との一致](../NetworkPQC/BGP/Profiles.lean)を確認しています。
- [RFC 9955](https://www.rfc-editor.org/rfc/rfc9955.html) はハイブリッド署名の設計目標として、組合せの証明、構成署名の分離、互換性などを区別します。本モデルの `dual` は受信者が2つの独立に表現されたブロックを両方検証する方針です。取り外せない複合署名や、双方を一緒に作成したことの証明は与えません。
- VCVioの [ML-DSA署名の正当性](https://github.com/Verified-zkEVM/VCVio/blob/72d5a06854a24492ca40b65f7c91b65c7023057a/LatticeCrypto/MLDSA/Signature.lean#L370) と [署名オラクル](https://github.com/Verified-zkEVM/VCVio/blob/72d5a06854a24492ca40b65f7c91b65c7023057a/VCVio/CryptoFoundations/SignatureAlg/SigningOracle.lean) を使用しています。前者に必要な[演算の性質](../NetworkPQC/BGP/PrimitiveLaws.lean)と[公開鍵の符号化・復号](../NetworkPQC/BGP/Codec.lean)を示し、[バイト列検証](../NetworkPQC/BGP/MLDSA.lean)では成功した署名の符号化・復号が元に戻ることを前提にします。後者で[単一鍵実験に帰着](../NetworkPQC/Core/OracleBound.lean)しています。量子攻撃者に対する実装全体の安全性は引用元の定理から導いていません。
- VCVioのQuang Dao、Oleksandr Vovkotrubによる[演算条件の整理](https://github.com/Verified-zkEVM/VCVio/blob/72d5a06854a24492ca40b65f7c91b65c7023057a/Extern/MLDSA/Laws.lean)を参考にしました。[具体的な演算の定義](https://github.com/Verified-zkEVM/VCVio/blob/72d5a06854a24492ca40b65f7c91b65c7023057a/LatticeCrypto/MLDSA/Concrete/Instance.lean)に純粋Lean版のSHAKEを渡し、公開された補題で正当性の条件を満たしています。依存先の[サンプリング処理](https://github.com/Verified-zkEVM/VCVio/blob/72d5a06854a24492ca40b65f7c91b65c7023057a/LatticeCrypto/MLDSA/Concrete/Sampling.lean)は反復に上限を置くため、定理はこの固定バージョンで定義した関数を対象とします。FIPS 204との全入力での同値性は主張しません。
- [OpenSSL ML-DSAのインターフェース](https://docs.openssl.org/3.6/man7/EVP_SIGNATURE-ML-DSA/)でコンテキスト指定を確認しました。[相互運用テスト](../scripts/interop.py)は異なる実装でテスト鍵の署名を検証します。数学的証明の前提として実行結果を取り込みません。

### 方式を替えた場合の比較

- [FIPS 205 表2](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf#page=53)の全12方式と、[draft-ietf-cose-falcon-07 表1](https://datatracker.ietf.org/doc/html/draft-ietf-cose-falcon-07#table-1)の2種類の固定長を加えました。[長さの照合](../NetworkPQC/PQC/Reference.lean)はVCVioの [SLH-DSA](https://github.com/Verified-zkEVM/VCVio/blob/72d5a06854a24492ca40b65f7c91b65c7023057a/HashSig/SLHDSA/Params.lean)と [Falcon](https://github.com/Verified-zkEVM/VCVio/blob/72d5a06854a24492ca40b65f7c91b65c7023057a/LatticeCrypto/Falcon/Params.lean)を参照します。FN-DSAとFalconで署名が相互運用できるという主張は含みません。
- SLH-DSAはVCVioの[バイト列検証](https://github.com/Verified-zkEVM/VCVio/blob/72d5a06854a24492ca40b65f7c91b65c7023057a/HashSig/SLHDSA/External/Wire.lean)と[符号化](https://github.com/Verified-zkEVM/VCVio/blob/72d5a06854a24492ca40b65f7c91b65c7023057a/HashSig/SLHDSA/Concrete/Codec.lean)を使います。[送信者の証明](slh-sender.md)と[OpenSSLの試験](interop-slh.md)は署名関数の機能と相互運用を扱います。
- [RFC 8205 §4.2](https://www.rfc-editor.org/rfc/rfc8205.html#section-4.2)の署名ブロックを中継する条件から、経路全体で使える方式の共通部分を調べました。[対応数と共通方式の関係](algorithms.md)は本リポジトリで証明した有限集合の性質です。停止させる系統の範囲や、全員で同じ方式を必要とする範囲は運用側の指定です。
- 他の方式の参照資料は[DNSSEC](dnssec-algorithms.md)、[TLS](tls-algorithms.md)、[QUIC](quic-algorithms.md)、[IKEv2](ikev2-algorithms.md)、[SSH](ssh-algorithms.md)の計算箇所に併記しました。HQCは[仕様 v5.1](https://pqc-hqc.org/doc/hqc_specifications_v5.1.pdf#page=44)の長さを使い、仮想の転送条件で試算しています。

## 4. 多数のノードと部分導入

| 資料 | 今回の使い方 |
|---|---|
| [RFC 8205 §2.2](https://www.rfc-editor.org/rfc/rfc8205.html#section-2.2) と [RFC 8207 §7](https://www.rfc-editor.org/rfc/rfc8207.html#section-7) | 送信と受信は別々に交渉する。接続でBGPsecを利用できても従来の広告を受け取り得るため、[実装、使用、必須の各集合](../NetworkPQC/Core/Adoption.lean)を区別した |
| [RFC 9955 §§1.3.5](https://www.rfc-editor.org/rfc/rfc9955.html#section-1.3.5)、[6.2](https://www.rfc-editor.org/rfc/rfc9955.html#section-6.2) | 送信側で署名を併記しても受信時の検証要件が異なり得る。受信側でPQCを要求するかを独立に記録する根拠とした。BGPsecの独立した2つの署名ブロックに、複合署名の暗号学的性質を仮定していない |
| Schneider et al. (2023), [Taming the Transient While Reconfiguring BGP](https://nsg.ethz.ch/publications/2023-01-01-taming-the-transient-while-reconfiguring-bgp-20-500-11850-612650/) | BGPの再設定中に観測される状態と操作の前後関係を扱う。[切替順序の証明](migration-waves.md)では、署名を併記できるかによって生じる端点の制約に限定 |
| Foerster, Mahajan & Wattenhofer (2016), [Consistent Updates in Software Defined Networks](https://www.microsoft.com/en-us/research/publication/consistent-updates-software-defined-networks-dependencies-loop-freedom-blackholes/) | 非同期な変更と整合性の制約を検討する背景。同じ回の任意の部分反映を観測できる場合と、一括反映を区別 |
| Reuter et al. (2018), [Towards a Rigorous Methodology for Measuring Adoption of RPKI Route Validation and Filtering](https://ccronline.sigcomm.org/2018/towards-a-rigorous-methodology-for-measuring-adoption-of-rpki-route-validation-and-filtering/), ACM CCR | 外部での経路観測はトラフィック制御と起点検証を混同し得る。ローカルの署名記録、検証記録、受信方針を別の証拠とした。対象は起点検証であり、PQCの普及率を測った研究ではない |
| Qin et al. (2024), [Understanding Route Origin Validation (ROV) Deployment in the Real World and Why MANRS Action 1 Is Not Followed](https://www.ndss-symposium.org/wp-content/uploads/2024-214-paper.pdf), NDSS | 同じASでも接続先や一部インターフェースに限って起点検証を適用し得る。対象の一部だけでPQCを必須にしたASを[混在として集計](adoption.md)する動機とした。PQC移行での頻度は推定しない |
| Malkhi & Reiter (1998), [Byzantine Quorum Systems](https://doi.org/10.1007/s004460050050), [対応するLean形式化の解説](https://www.cslib.io/cslib-frontier/CslibFrontier/Computability/Distributed/ByzantineQuorum/QuorumSystems.html) | 正しい共通メンバーによる整合性と可用性を分ける考え方を参照。[本プロジェクト](../NetworkPQC/Threshold/Quorum.lean)は既知のPQC必須集合とその内部の追加故障を明示し、任意の2個のしきい値に対して計算する |
| Malkhi, Reiter & Wool, [The Load and Availability of Byzantine Quorum Systems](https://arxiv.org/pdf/cs/9908011) | 不正動作と停止、負荷と可用性を別々に扱う背景。論文のマスキング条件と本モデルの署名付き承認の条件は異なる |
| Yin et al. (2019), [HotStuff](https://arxiv.org/pdf/1803.05069#page=6), Quorum certificates | 同一の種類、ビュー、対象を指定する票を束ねる構成を確認。[証明書の交差と切替](../NetworkPQC/Threshold/Handover.lean)は1件の決定を固定。リーダー交代や複数ラウンドの安全性を含むHotStuffの証明には拡張していない |
| Kniep, Sliwinski & Wattenhofer (2026), [Byzantine Fault-Tolerant Post-Quantum Distributed Quorum Signatures](https://arxiv.org/abs/2607.17700), プレプリントの要旨 | 署名付き証明書を1個のネットワークメッセージとして毎回運ぶ構成以外に、承認のブロードキャストを使ってローカルに事象を構成する案がある。検証の票数と配送量を区別する理由になる |
| Jalalzai, Klenze & Komatovic (2026), [Quantum Cadence](https://arxiv.org/abs/2610.32803), プレプリントの要旨 | 署名によらず安全性と進行性を構成する設計もある。PQC必須台数の式をすべての合意方式に一律適用できない |

[台数と配置の式](thresholds.md)は、このリポジトリで定義した集合と故障の仮定から導出しました。100台の例は境界を説明する合成例です。論文やRFCで定められた推奨導入率としては使えません。

## 5. 調査方法と限界

RFC Editor、IANA、NIST、IETF Datatracker、論文著者・研究機関の公開版、arXiv、固定したLeanの依存ソースを確認しました。主な検索語は `BGPsec post-quantum UPDATE size`、`PQC RPKI algorithm rollover`、`partial deployment secure routing`、`ROV measurement partial deployment`、`hybrid signature backwards compatibility`、`formal verification S-BGP`、`Byzantine quorum intersection post-quantum`、`ML-DSA Lean VCVio` です。署名サイズ、受理条件、検証失敗、移行の一時状態、部分導入の仮定に対応づけられる資料を優先しました。DNSSEC、TLS、QUIC、IKEv2の関連資料は[アーキテクチャ別の整理](architectures.md)にあります。

これは特定の設計判断のための文献調査です。全論文の網羅的なレビュー、Route Viewsの再集計、実ルーターのベンチマークは実施していません。作業中の仕様やプレプリントには日付または版を付け、将来の版と区別しています。
