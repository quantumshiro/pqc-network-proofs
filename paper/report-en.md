<a name="top"></a>

# When Can BGPsec Migrate One Site at a Time?

**Post-quantum signatures, routing policy, and the cost of overlap**

28 December 2026 · [日本語版](report-ja.md) · [PDF](../output/pdf/pqc-network-proofs-en.pdf) · [Explore the examples](README.md#try) · [Data](data/README.md) · [Reproduction](README.md#reproduce)

## Abstract

A BGPsec advertisement can fit a receiver's limit before and after migration to post-quantum (PQ) signatures yet exceed it when it carries both signature blocks. In Lean 4 we prove route provenance under PQ enforcement, trusted authorization data and signing records, allowing arbitrary classical verification outcomes. For availability we model all four endpoint states of each directed feed. Assume feasible steady states, immediate delivery, unrestricted timing and one change per site. The minimum atomic batch size equals the largest strongly connected component of the prerequisite graph. In a synthetic case with paired blocks 344 bytes over budget, accepting PQ early reduces this minimum on 2,396 of 4,096 four-site graphs. Old receivers still accept classical evidence. When pairs fit, our combined policy permits sequential migration with bounded delays exactly when each directed cycle contains a sender supplying both blocks, excluding self feeds. In a six-AS example, a 99.75% availability target takes one or two extra signers if rollout and outages are independent, and three for a guarantee over all couplings. For two independently ordered groups, the best allocation reverses when the backup needs both designated signers instead of either.

**Keywords**　BGPsec, post-quantum signatures, partial deployment, network updates, Lean 4

## Contents

- [1 Introduction](#sec-intro)
- [2 What an accepted route certifies](#sec-model)
- [3 Why deployment rates do not identify protected paths](#sec-placement)
- [4 From local compatibility to a global rollout](#sec-order)
- [5 The byte cost of a mixed state](#sec-wire)
- [6 Two cutover policies with identical endpoint sizes](#sec-policy)
- [7 Deadlines on an arbitrary finite network](#sec-windows)
- [8 An exhaustive comparison on four sites](#sec-study)
- [9 Certifying a finish time without enumerating orders](#sec-bound)
- [10 Counting sites across receivers](#sec-intervals)
- [11 When a single byte reverses the comparison](#sec-bridge)
- [12 Which senders need both blocks?](#sec-provision)
- [13 Choosing a common profile after a withdrawal](#sec-survivors)
- [14 Three sites, fifteen profiles and two families](#sec-case)
- [15 Evidence and its scope](#sec-evidence)
- [16 Two placement problems in reliability and graph theory](#sec-comparisons)
- [17 How rollout order and outages change availability](#sec-probability)
- [18 Which group should sign first?](#sec-scale)
- [19 What changes when every service matters?](#sec-services)
- [20 Which probabilities transfer across protocols?](#sec-response)
- [21 What if every check shares one input?](#sec-shared)
- [22 Interpretation and limits](#sec-discussion)
- [23 Conclusion](#sec-conclusion)
- [Appendix A What changes across five other protocols](#sec-protocols)
- [Appendix B Artifact and proof index](#sec-artifact)
- [References](#references)

<a name="sec-intro"></a>

## 1 Introduction

An eight-segment route advertisement in our running example occupies 2,852 bytes with classical signatures and 65,124 bytes with SLH-DSA-128s. The receiver accepts up to 65,535 bytes. Carrying both blocks takes 65,879 bytes. The final configuration has 411 bytes to spare, yet the transition falls short by 344. Whether this difference forces neighboring sites to switch together depends on which message each receiver can accept.

BGPsec authenticates a sequence of routing decisions by autonomous systems (ASes) [[1](#ref-1)]. An AS may report support for a post-quantum (PQ) signature. That observation alone leaves three questions open. Did the AS sign this route? Does the receiver require a PQ check on every relevant session? Can the receiver process the entire advertisement while neighboring sites run different configurations?

We separate two obligations. **Provenance** constrains every accepted route, including a route chosen by an arbitrary local ranking function. **Availability** asks whether each specified demand has an admissible candidate. Rejecting all updates meets the former obligation vacuously. Keeping a classical-only option can meet the latter while leaving the receiver outside the provenance guarantee.

Pioppini et al. [[2](#ref-2)] estimated BGPsec UPDATE sizes across 18.16 million AS paths from a Route Views 2 snapshot. We take a different quantity as input to planning. For each required feed we ask which of its four endpoint states can carry a complete advertisement. This makes a transient size violation visible even when either steady state would fit. Our examples use synthetic workloads throughout.

We connect acceptance of experimental BGPsec bytes to assumptions on keys, origins and signing records. We then derive constraints on simultaneous changes, deadlines and senders offering both blocks. With senders first, zero releases and delay two, an interval bound is tight on every four- to six-site acyclic graph. Repeated eight-site layers yield an unbounded gap. Finally, we derive provisioning thresholds for signers and signature families. Sections [17](#sec-probability) to [19](#sec-services) distinguish joint and average coverage on up to 111,111 services. Sections [20](#sec-response) and [21](#sec-shared) cover five other protocols and the effect of a shared input.

<a name="sec-model"></a>

## 2 What an accepted route certifies

<a name="sub-2-1"></a>

### 2.1 Adversary and receiver

Consider a receiver $a_0$ importing an UPDATE $u$ for prefix $P$ from peer $b$. An adversary may supply arbitrary bytes. We allow an arbitrary verification function on the classical lane, including one that always succeeds. This abstracts away any protection a classical signature might provide against a quantum adversary. The PQ lane fixes one signature profile per run. Trust in the Resource Public Key Infrastructure (RPKI) covers origin authorizations and router key bindings [[3](#ref-3), [4](#ref-4), [5](#ref-5)]. The algorithms that sign these objects may migrate on a different schedule from those used for path signatures [[6](#ref-6), [7](#ref-7)].

<a name="fig-provenance"></a>

![The origin signs for the transit AS. The transit AS signs the extended path for the receiver.](assets/en/provenance.png)

**Figure 1.** An origin and a transit AS each sign for the next AS. The diagram suppresses encoding fields and shows one signature suite. The verifier reads segments in reverse propagation order.

Write $H=[u_1,\ldots,u_h]$ for the secure path. Segment $u_i$ contains AS number $a_i$, a repetition count and flags. Set $H_i=[u_i,\ldots,u_h]$. A receiver selects required lanes $D_p\in\lbrace \lbrace c\rbrace ,\lbrace c,q\rbrace ,\lbrace q\rbrace \rbrace$ for classical $c$ and PQ $q$. For receiver limit $L$, the model admits $u$ precisely when

<a name="eq-admit"></a>

$$
\mathrm{Admit}_p(u)\iff \lvert u\rvert\le L \land \mathrm{WF}(u) \land \bigwedge_{\ell\in D_p}\mathrm{Check}_{\ell}(u).\tag{1}
$$

Here $\mathrm{WF}$ includes session enablement, structural checks, peer match and local loop exclusion. Each check requires a ready view, a matching origin authorization and verification of the entire aligned signature block. RFC 8205 permits validation from a single valid supported block [[1](#ref-1), §5.2]. Requiring a particular block or both is a local admission rule. Separate checks do not bind the blocks to each other [[8](#ref-8)]. For early acceptance we take the disjunction of the two single-lane admission predicates.

<a name="sub-2-2"></a>

### 2.2 A conditional safety theorem

Let $\mathrm{Sent}(a,b,P,H)$ mean that AS $a$ authorized exporting this specific suffix for $P$ to $b$. The following predicate refers to a world external to the verifier.

<a name="eq-safe"></a>

$$
\begin{aligned} \mathrm{Safe}(u)\iff{} & a_1=b\land a_0\notin\mathrm{expand}(H)\land\mathrm{Licensed}(P,a_h)\\
&{}\land\forall i\in\lbrace 1,\ldots,h\rbrace ,\ \bigl(\mathrm{Honest}(a_i)\Rightarrow\mathrm{Sent}(a_i,a_{i-1},P,H_i)\bigr). \end{aligned}\tag{2}
$$

The expansion uses the repetition counts. Each occurrence of a repeated AS has its own position.

<a name="thm-receive"></a>

**Theorem 1. Provenance**

Fix one of the three ML-DSA or twelve SLH-DSA profiles [[9](#ref-9), [10](#ref-10)]. Assume faithful PQ origin and key data, honest signers that authorize each requested export, and a canonical signing request under the same key for the exact bytes of each successful honest-key PQ verification in this update. If the packet receiver accepts and $q\in D_p$, then [(2)](#eq-safe) holds and re-encoding the accepted frame reproduces its input bytes.

**Proof sketch**

Split the path at an arbitrary position. Alignment identifies its verification input. Canonical encoding binds the recorded query to the same target, suffix and prefix. Key ownership and signing discipline then give the export authorization. The remaining clauses follow from layout and origin checks.

<a name="sec-placement"></a>

## 3 Why deployment rates do not identify protected paths

<a name="sub-3-1"></a>

### 3.1 Three observables on the same population

Fix a nonempty population $V$ of $N$ ASes and one observation window. Let $I$ denote installations, $S$ observed PQ signers and $J$ successful PQ verifiers. Let $E$ contain each AS that has at least one in-scope inbound session and requires a PQ check on all such sessions. Count each AS once per set, including ASes with multiple routers.

<a name="eq-rates"></a>

$$
\rho_{\mathrm{installed}}=\frac{\lvert I\rvert}{N},\qquad \rho_{\mathrm{used}}=\frac{\lvert S\cup J\rvert}{N},\qquad \rho_{\mathrm{required}}=\frac{\lvert E\rvert}{N}.\tag{3}
$$

A valid survey has $S\cup J\subseteq I$ and $E\subseteq I$. A verifier may log a successful check without enforcing it. An enforcing receiver may be idle. Neither use nor enforcement implies the other.

<a name="fig-placement"></a>

![Four of five ASes have PQ support. Moving the signer or the enforcing receiver off the demand changes coverage without changing any rate.](assets/en/adoption.png)

**Figure 2.** All three rows have 80% installed, 60% used and 20% required. Arrows identify the demand. An observation can concern a different advertisement, so the second row allows $R$ to log a verification even if $A$ is idle.

For nonempty targets $T\subseteq V$, coverage means $T\subseteq E$. A planner can cover the targets iff $\lvert E\rvert\ge\lvert T\rvert$. Guaranteeing this from the count alone requires $\lvert E\rvert=N$, since a missing AS could be a target.

<a name="sub-3-2"></a>

### 3.2 Outages among signers

For each demand $d$, precheck the candidate paths with all signers enabled. Keep the sets of required signing ASes on passing paths, subtracting any permanently provisioned signers. Call the resulting family $\mathcal F_d\subseteq 2^V$. This step fixes the route menu, keys, signing inputs and per-link size checks. Use $S$ as the pool for this planning exercise. After a loss $Z\subseteq S$, demand $d$ has a candidate iff some $W\in\mathcal F_d$ satisfies $W\subseteq S\setminus Z$. Treating previously observed signers as available is an explicit assumption.

<a name="thm-cut"></a>

**Theorem 2. Placement-independent resilience**

Fix jointly realizable counts, including $s=\lvert S\rvert$, and nonempty targets. Let $\kappa_d$ be the size of a smallest subset of $V$ meeting every member of $\mathcal F_d$, and $\kappa=\min_d\kappa_d$. Every placement covers $T$ and serves all demands after any loss of at most $t$ signers iff

<a name="eq-cut"></a>

$$
\lvert E\rvert=N\qquad\text{and}\qquad N-\max(s-t,0)\lt \kappa.\tag{4}
$$

An empty family gives $\kappa_d=0$. A family containing the empty set gives $\kappa_d=N+1$.

**Proof sketch**

At most $N-\max(s-t,0)$ ASes are unavailable after the loss. If this many can cover a minimum hitting set for some demand, place the missing and failed signers on that set and fill the remaining roles to their prescribed counts. Otherwise at least one candidate per demand survives.

If only the three rates in [(3)](#eq-rates) are known, every use might be verification. Then $s$ can be zero. A guarantee for every placement requires $\lvert E\rvert=N$ and a candidate with only permanently provisioned signers for each demand. Together these suffice.

For example, the choices $\lbrace 1,2\rbrace$ or $\lbrace 3,4\rbrace$ tolerate one loss from four live signers. Substituting $\lbrace 1,3\rbrace$ for $\lbrace 3,4\rbrace$ keeps both paths the same length but makes signer 1 indispensable. The cut falls from two to one.

<a name="sec-known"></a>

### 3.3 When only some signing identities are known

An aggregate count may record more distinct signers than the available log identifies. Fix a set $U$ of possible signers with $S\subseteq U\subseteq I$. Discard candidates that require a signer outside $U$. Suppose the count establishes at least $m$ additional signers in $U\setminus S$. A completion is a set $D$ with $S\subseteq D\subseteq U$ and $\lvert D\rvert\ge\lvert S\rvert+m$. Every such completion is possible. The receiver condition $T\subseteq E$ is checked separately.

<a name="thm-known"></a>

**Theorem 3. Partially known signers**

Assume $0\le m\le\lvert U\rvert-\lvert S\rvert$. Every completion retains a candidate for each demand after any loss of at most $t$ signers iff the following test holds. For each demand and each set $H\subseteq U$ meeting all its remaining candidates,

<a name="eq-known"></a>

$$
\lvert H\cap S\rvert\le t\quad\Longrightarrow\quad \lvert S\rvert+m+\lvert H\rvert\gt \lvert U\rvert+t .\tag{5}
$$

The test is unchanged if exactly $m$ extra signers are known to exist.

**Proof sketch**

If a demand fails, take $H$ to be the complement in $U$ of the surviving signers. It meets every candidate. At most $t$ members of $D$ lie in $H$, so $\lvert H\cap S\rvert\le t$ and $\lvert D\rvert+\lvert H\rvert\le\lvert U\rvert+t$. Conversely, for a violating $H$, form $D$ by adding $m$ signers to $S$, taking those outside $H$ first. Either $D\cap H=S\cap H$, or $D\cup H=U$ and $\lvert D\cap H\rvert=\lvert D\rvert+\lvert H\rvert-\lvert U\rvert$. In either case $\lvert D\cap H\rvert\le t$. Losing those signers eliminates every candidate.

Only hitting sets containing at most $t$ confirmed signers matter. Let $h$ be the smallest size of such a set over all demands. The minimum extra count is $\lvert U\rvert-\lvert S\rvert+t+1-h$. If there is no such set, zero suffices. A value above $\lvert U\rvert-\lvert S\rvert$ means even the full pool fails. Lean checks both budgets while branching on one signer of an uncovered candidate, then uses binary search on $m$. A separate search for a chosen addition needs only unconfirmed IDs occurring on candidates. Both searches can be exponential.

For an exact count, put $R=U\setminus S$ and let $K\subseteq R$ include every ID in $R$ on a retained candidate. Let $a_j$ count the $j$-element subsets of $K$ that, together with $S$, tolerate all allowed losses. The number of successful choices of $m$ extra signers is

$$
c_m=\sum_{j=0}^{\min(m,\lvert K\rvert)} a_j\binom{\lvert R\rvert-\lvert K\rvert}{m-j}.
$$

Each choice has a unique intersection with $K$. Its other members cannot change which candidates survive. A coordinator succeeds iff $c_m\gt 0$. Every placement works iff $c_m=\binom{\lvert R\rvert}{m}$. This counts each placement once even when several candidates survive.

<a name="fig-known"></a>

![For zero through four additions the totals are 1, 4, 6, 4 and 1. The counts surviving any one loss are 0, 2, 5, 4 and 1 with signers 1 and 4, and 0, 1, 3, 3 and 1 with 2 and 4.](assets/en/known.png)

**Figure 3.** Each dot represents one choice of $m$ additional signers out of four. Filled dots tolerate any single signing outage. The counts enumerate possibilities without assigning probabilities.

In [Figure 3](#fig-known), $U=\lbrace 1,\ldots,6\rbrace$, receiver 6 enforces PQ, and the candidate sets are $\lbrace 1,2\rbrace ,\lbrace 1,3\rbrace ,\lbrace 4\rbrace$. IDs 5 and 6 can sign other advertisements. The inclusion-minimal hitting sets are $\lbrace 1,4\rbrace$ and $\lbrace 2,3,4\rbrace$. With $S=\lbrace 1,4\rbrace$ the smaller one exceeds the loss budget, so $h=3$ and three additions suffice. With $S=\lbrace 2,4\rbrace$ that set meets the budget, so $h=2$ and all four additions are necessary. A coordinator can instead choose one signer in either case, ID 2 in the first row or ID 1 in the second.

<a name="sec-shares"></a>

### 3.4 How many additions meet a target share?

Put $r=\lvert R\rvert$. Among all ways to add $m$ signers, the fraction of placements that tolerate every allowed outage is $p_m=c_m/\binom{r}{m}$.

<a name="thm-shares"></a>

**Theorem 4. Share of passing placements**

Fix the eligible pool, confirmed signers, demands, candidates and loss budget. Then $p_m\le p_k$ whenever $0\le m\le k\le r$. For a target $a/b$ with $0\le a\le b$ and $b\gt 0$, binary search finds the least $m$ with $b c_m\ge a\binom{r}{m}$ or reports that none exists.

**Proof sketch**

Count pairs $X\subseteq Y$ of passing additions with sizes $m$ and $k$. Every extension of $X$ passes. Restrict a loss to the signers in $S\cup X$. A candidate that survives there still works in $S\cup Y$. Each $X$ therefore has $\binom{r-m}{k-m}$ extensions. Each $Y$ contains at most $\binom{k}{m}$ passing subsets. Counting all pairs without the passing condition gives

$$
\binom{r}{m}\binom{r-m}{k-m}=\binom{r}{k}\binom{k}{m}.
$$

Substitution gives the inequality. The search checks the upper endpoint first, then uses monotonicity to discard half the remaining interval at each step.

In the first row of [Figure 3](#fig-known), the passing count falls from five to four as $m$ increases from two to three, yet the share rises from $5/6$ to $4/4$. A target of 75% first holds at two additions in that row and at three in the second. Monotonicity holds within each row. [Section 16.1](#sec-tail) relates the shares to system signatures.

<a name="sec-thousand"></a>

### 3.5 How candidate paths change the threshold in 1,000 ASes

Of 1,000 ASes, 900 have installed PQ support and can sign. Of these, 598 have signed and two others have verified a signature. Only those two receivers enforce PQ. The three rates are 90%, 60% and 0.2%. One receiver has two disjoint active candidates. The other has only $\lbrace 3,4\rbrace$. To tolerate one loss it needs a disjoint alternative. Each alternative requires AS 2, a confirmed signer. In addition, the three cases require at least one of AS 1 and AS 600, AS 1 specifically, or both.

<a name="fig-shares"></a>

![Out of 302 possible new signers, the 95% target requires 235 additions if either AS 1 or 600 suffices, 287 if AS 1 is required, and 295 if both are required. Universal coverage requires 301, 302 and 302.](assets/en/shares.png)

**Figure 4.** Three requirements on the same 302 eligible but unconfirmed ASes. Dots mark 151 additions. The right panel gives the first integer count reaching each target.

For $r=302$ the shares in [Figure 4](#fig-shares) are $1-(r-m)(r-m-1)/(r(r-1))$, $m/r$ and $m(m-1)/(r(r-1))$, respectively. The first excludes choices missing both IDs. The last requires both to appear. The middle case reaches 95% at 287 additions. Even 301 still admits one failing placement, whereas a coordinator can choose AS 1 alone. The counts in [`shares.csv`](data/shares.csv) yield probabilities under uniform sampling. [Section 17](#sec-probability) varies the order and outage probabilities.

<a name="sec-order"></a>

## 4 From local compatibility to a global rollout

<a name="sub-4-1"></a>

### 4.1 One change per site

Fix a target profile. Every site in a finite set $M$ changes once, at a nonnegative integer index $\tau(x)$. At tick $s$ the new state is visible when $s\gt \tau(x)$. For each directed feed $(x,y)$, let $P_{ij}$ indicate whether the required advertisement can pass with sender state $i$ and receiver state $j$. State 0 denotes old and 1 denotes new. We require $P_{00}=P_{11}=1$ for every feed. All feed constraints are fixed, pairwise and conjunctive. Several feeds may share endpoints.

Draw a prerequisite arc $x\to y$ if $P_{10}=0$, and $y\to x$ if $P_{01}=0$. These arcs point to prerequisites. For an atomic batch, only complete batches are observed. For partial visibility, any subset of the batch may become visible first. A prerequisite $x\to y$ with $x\ne y$ imposes

<a name="eq-order"></a>

$$
\tau(y)\le\tau(x)\quad\text{under atomic visibility},\qquad \tau(y)\lt \tau(x)\quad\text{under partial visibility}.\tag{6}
$$

Each inequality is sufficient because the forbidden state cannot occur. It is necessary because the violating order, or exposing $x$ alone during a tie, would exhibit that state.

<a name="thm-scc"></a>

**Theorem 5. Minimum batch capacity**

Let $w$ be the maximum cardinality of a strongly connected component (SCC) in the prerequisite graph, including isolated vertices. Set $w=0$ on an empty vertex set. A schedule changing at most $k$ sites at any index exists iff $w\le k$ for atomic visibility, and iff $w\le\min(1,k)$ for partial visibility.

**Proof sketch**

Chain the inequalities along paths. Mutual reachability forces equality of switch indices in an atomic schedule and contradicts strict precedence between distinct vertices in a partially visible schedule. Contract the SCCs and process one component at a time, prerequisites first. The condensation graph is acyclic [[11](#ref-11)]. The Lean construction orders reachability sets by size and then lexicographically to break ties.

<a name="fig-components"></a>

![A, B and C change together, followed by D and then E. The largest strongly connected component has three sites.](assets/en/components.png)

**Figure 5.** A batch of three is necessary and sufficient for atomic changes. No batch size accommodates arbitrary partial visibility in this graph.

<a name="sub-4-2"></a>

### 4.2 Messages that span a cutover

A message emitted at tick $s$ can be checked at any tick $s+\delta$ with $0\le\delta\le D_{xy}$. We assume continuous sending, no buffering and nonnegative integer delays. If $P_{01}=0$, the last old send must arrive before the receiver starts using the new rule. Thus

<a name="eq-delay"></a>

$$
\tau(x)+D_{xy}\le\tau(y).\tag{7}
$$

Together with atomic precedence and the endpoint tests, this condition on each affected feed is necessary and sufficient. A new send cannot arrive earlier than its send tick. An old send can arrive no later than the bound in [(7)](#eq-delay). A positive gap inside an SCC makes a plan impossible, even with atomic changes. Otherwise spacing consecutive components by more than the largest delay preserves the optimal batch capacity when the completion time is unconstrained.

<a name="sec-wire"></a>

## 5 The byte cost of a mixed state

<a name="sub-5-1"></a>

### 5.1 What the length model counts

Fix one IPv4 /24 prefix per UPDATE. Let $h\ge1$ count signed segments, including repeated occurrences of an AS, and let $e\ge0$ count additional bytes outside the path value. The fixed part outside this value occupies 47 bytes in the chosen encoding. Secure_Path contributes $2+6h$ bytes. Each signature block adds three header bytes and, per segment, a 20-byte key identifier, two length bytes and the signature [[1](#ref-1), §3]. The public key is external. For a constant signature length per block, the single and paired lengths are

<a name="eq-wire"></a>

$$
\begin{aligned} L_1(s)&=52+e+h(28+s),\\
L_2(s_0,s_1)&=55+e+h(50+s_0+s_1). \end{aligned}\tag{8}
$$

Use $L=4{,}096$ bytes, or $65{,}535$ when the receiver has advertised the extended-message capability in the relevant direction [[12](#ref-12), §4]. An identical profile needs only one block. Two different profiles may have the same length. With five segments and $e=0$, a change between the SHA2 and SHAKE variants of SLH-DSA-128s needs 39,472 bytes on either side and 78,865 bytes if both are carried.

<a name="tab-sizes"></a>

**Table 1.** Maximum number of signed segments with no extra bytes. Each pair gives single / paired capacity. The classical block uses 72 bytes per signature for comparison. Real ECDSA signature lengths vary.

| Target profile | Public key (B) | Signature (B) | 4,096 B | 65,535 B |
| --- | ---: | ---: | ---: | ---: |
| ML-DSA-44 | 1,312 | 2,420 | 1 / 1 | 26 / 25 |
| ML-DSA-65 | 1,952 | 3,309 | 1 / 1 | 19 / 19 |
| ML-DSA-87 | 2,592 | 4,627 | 0 / 0 | 14 / 13 |
| SLH-DSA-128s | 32 | 7,856 | 0 / 0 | 8 / 8 |
| SLH-DSA-128f | 32 | 17,088 | 0 / 0 | 3 / 3 |
| SLH-DSA-192s | 48 | 16,224 | 0 / 0 | 4 / 4 |
| SLH-DSA-192f | 48 | 35,664 | 0 / 0 | 1 / 1 |
| SLH-DSA-256s | 64 | 29,792 | 0 / 0 | 2 / 2 |
| SLH-DSA-256f | 64 | 49,856 | 0 / 0 | 1 / 1 |
| FN-DSA-512 (draft) | 897 | 666 | 5 / 5 | 94 / 83 |
| FN-DSA-1024 (draft) | 1,793 | 1,280 | 3 / 2 | 50 / 46 |

Each SLH-DSA row covers both hash variants. Sizes follow FIPS 204 and 205 [[9](#ref-9), [10](#ref-10)] and the padded draft profiles [[13](#ref-13)]. The FN-DSA rows are length calculations only. Zero means that no positive segment count fits.

<a name="sub-5-2"></a>

### 5.2 When is a length test a delivery test?

The size test predicts admission only for a ready feed. Its sender must be able to supply aligned signatures for all segments. The session, origin data, keys, prefix and path must pass the corresponding non-size checks. With these premises and fixed widths, Lean relates the four cells computed from lengths to the receiver's decisions on generated messages. A byte budget alone cannot establish key readiness or origin validity.

RFC 8205 recommends using both suites during transition [[1](#ref-1), §6.1]. A propagating speaker that supports both suites and receives both blocks must retain both [[1](#ref-1), §4.2]. We model independent, pre-provisioned feeds. Our policy comparison does not give a transit AS permission to drop a block, reconstruct missing upstream signatures or renegotiate the standard.

<a name="sec-policy"></a>

## 6 Two cutover policies with identical endpoint sizes

Consider $n+1$ sites on a directed line with $n\ge1$ feeds. Each feed carries a separate eight-segment advertisement. The sites are policy endpoints. They need not be the eight signers on any path. All receivers support extended messages, every classical signature occupies 72 bytes and the target is either hash variant of SLH-DSA-128s. The old, new and paired advertisements occupy $852+e$, $63{,}124+e$ and $63{,}879+e$ bytes, respectively.

<a name="sub-6-1"></a>

### 6.1 Paired blocks across a mismatch

The old receiver requires classical evidence and the new one requires PQ evidence. A complete dual message, allowed and verifiable under both rules, can bridge a mismatch in either direction. If no bridge is available, the sender emits the single block for its local state. Thus $P_{10}=P_{01}$, and both cells pass precisely when the dual message fits under the stated readiness assumptions.

<a name="thm-phase"></a>

**Corollary 6. Paired policy**

For a per-batch limit $k$, the two static feasibility conditions are

<a name="eq-phase"></a>

$$
\begin{aligned} \text{Atomic:}\quad & e\le2{,}411\quad\land\quad k\ge\begin{cases}1 & (e\le1{,}656),\\
n+1 &(e\gt 1{,}656),\end{cases}\\
\text{Partial:}\quad & e\le1{,}656\quad\land\quad k\ge1. \end{aligned}\tag{9}
$$

**Proof sketch**

Subtract the single and paired fixed costs from 65,535. Where only the single messages fit, every link induces both prerequisites, so all sites share an SCC. Apply [Theorem 5](#thm-scc). Any positive allowed delay on a blocked link then defeats uninterrupted delivery by [(7)](#eq-delay).

<a name="fig-phase"></a>

![One at a time through 1,656 extra bytes, all three together through 2,411, then the new advertisement exceeds the limit.](assets/en/capacity.png)

**Figure 6.** Paired policy for three sites. Solid markers include the boundary. For the 755 integer overheads from 1,657 to 2,411, both endpoints fit but sequential migration fails. At $e=2{,}000$, removing 344 bytes restores overlap.

<a name="sub-6-2"></a>

### 6.2 A receiver that can accept the new block early

As a controlled alternative, the sender always emits its own single block. The receiver accepts either complete check before switching and requires the PQ check afterwards. With feasible endpoints, $(P_{10},P_{01})=(1,0)$. The receiver still accepts classical-only evidence until its own cutover.

<a name="thm-deadline"></a>

**Theorem 7. Earliest final switch index**

Require partial visibility and acceptance of every send at delays $0,\ldots,D$ under this policy. A plan with batch limit $k$ and last switch index at most $H$ exists iff

<a name="eq-deadline"></a>

$$
e\le2{,}411\quad\land\quad k\ge1\quad\land\quad n\max(1,D)\le H.\tag{10}
$$

**Proof sketch**

Each receiver must follow its sender by at least one index under partial visibility and by at least $D$ to drain old messages. Starting at index zero, $\tau_i=i\max(1,D)$ attains both bounds. The last site starts using its new policy on the next tick.

<a name="sec-windows"></a>

## 7 Deadlines on an arbitrary finite network

A limit of $k$ changes per tick and a latest switch index are different constraints. Even if the critical path fits and the available ticks have enough slots in total, too many senders may need the same early slot. We give an exact test for their joint effect. The test uses temporal difference constraints [[14](#ref-14)] and the idea of separating activities in a forbidden set [[15](#ref-15), §1.6]. Our specialization connects these constraints to visibility and in-flight messages and certifies both directions of the test in Lean.

<a name="sub-7-1"></a>

### 7.1 Constructing a certificate

For partial visibility we check two obligations. Every subset visible during a batch must work, and every message sent and delivered at integer ticks must pass. Intermediate views do not persist across ticks.

Give each site $v\in M$ an inclusive window $[r_v,h_v]$ of nonnegative switch indices. Write $(x,y,w)$ for a constraint $\tau(x)+w\le\tau(y)$. These arcs point from earlier to later, reversing the prerequisite convention. For each failed mixed cell, reverse its prerequisite and give it weight zero under atomic visibility, or one for distinct sites under partial visibility. Also add $(x,y,D_{xy})$ whenever the feed from $x$ to $y$ fails $P_{01}$. Parallel lower bounds combine by maximum.

<a name="tab-arcs"></a>

**Table 2.** Translation for a feed $x$ to $y$ with $x\ne y$. Include every applicable row. A self feed contributes only the delay when $P_{01}=0$.

| Failure | Prerequisite | Atomic lower bound | Partial lower bound |
| --- | --- | --- | --- |
| $P_{10}=0$ | $x\to y$ | $\tau(x)\ge\tau(y)$ | $\tau(x)\ge\tau(y)+1$ |
| $P_{01}=0$ | $y\to x$ | $\tau(y)\ge\tau(x)+D_{xy}$ | $\tau(y)\ge\tau(x)+\max(1,D_{xy})$ |

Choose a relation $Q\subseteq M\times M$. Require that every $X\subseteq M$ with $\lvert X\rvert\gt k$ contains two distinct sites with $(x,y)\in Q$. Add $(x,y,1)$ for each such comparison. Let $A$ be the resulting collection of arcs and $m=\lvert M\rvert$. Update the lower bounds in parallel at each round.

<a name="eq-rounds"></a>

$$
u_0(v)=r_v,\qquad u_{i+1}(v)=\max\bigl(\lbrace u_i(v)\rbrace \cup\lbrace u_i(x)+w:(x,v,w)\in A\rbrace \bigr).\tag{11}
$$

<a name="thm-windows"></a>

**Theorem 8. Windows and capacity**

A plan respecting all windows, capacity, visibility and delays exists iff the endpoint tests pass and some such $Q$ makes $u_m$ respect all arcs and upper bounds. For that $Q$, $u_m$ is the componentwise earliest schedule. It suffices to try the strict comparisons induced by ordered partitions of the sites.

**Proof sketch**

In a feasible plan $t$, take $Q=\lbrace (x,y):t(x)\lt t(y)\rbrace$. It separates every oversized set, since equal times would exceed capacity. Ranking each site by the number of strictly earlier sites preserves every comparison. Conversely, a schedule respecting $Q$ cannot put more than $k$ sites in one batch. The other arcs encode [(6)](#eq-order) and [(7)](#eq-delay).

For fixed arcs, every feasible $t$ dominates $u_i$ by induction. To see why $m$ rounds suffice, define slack $s_i(v)=t(v)-u_i(v)$. At a strict increase in round $i+1$, some incoming arc attains the new value. Its source $x$ has $s_i(x)\le s_{i+1}(v)$ and must itself have increased in round $i$ unless $i=0$. Otherwise that arc would already have supplied the value. Slacks never increase. The sites with slack at most $s_i(x)$ in round $i$ therefore remain within the new bound, and $v$ joins them. By induction a strict increase in round $j$ requires at least $j+1$ sites. An unsatisfied arc after $m$ rounds would force another increase, a contradiction.

The test covers isolated sites, zero-weight cycles and self feeds. Given one index per site, the checker counts switches at each index. Its list of violations contains exactly the failed constraints and is empty precisely for feasible schedules (`mem_faults`, `faults_iff`). A feasible finish at $H\gt 0$ is optimal if and only if all $m^m$ rank assignments fail with deadlines capped at $H-1$. Index zero is minimal. We enumerate ranks for up to four sites and use [Section 9](#sec-bound) for larger inputs.

<a name="sec-study"></a>

## 8 An exhaustive comparison on four sites

<a name="sub-8-1"></a>

### 8.1 Design and independent oracle

Does the benefit on a line persist when a receiver is also a sender on another feed? Fix $e=2{,}000$ and the same eight-segment workload for every directed feed. Compare the two policies at zero delay. We include each possible ordered pair of distinct sites independently as present or absent in the design, allowing reciprocal feeds. The design covers all $2^{4(4-1)}=4{,}096$ labeled graphs, including the empty graph. Even an isolated site must switch. No checkpoint, freeze or deadline limits the rollout.

For each graph and policy, an independent Python implementation enumerates the 75 ordered partitions of four sites. It encodes the assignment of switch indices by consecutive integers starting at zero, so orders differing only by idle ticks count once. For each order it tests the endpoint states after each batch and every subset of the current batch. It minimizes the largest batch over valid atomic orders and records whether any order permits partial visibility. This calculation uses the four cells directly. The Lean program compiles prerequisites and computes a schedule. It takes the paired cells from the length inputs and the sender-first cells from the proved single-block admission rule. The minimum and the partial-visibility decision agreed on all 8,192 policy and graph combinations.

<a name="fig-policy"></a>

![Bidirectional dependencies become one-way dependencies on a three-site line. Adding a return feed closes the cycle.](assets/en/policy.png)

**Figure 7.** Arrows point to prerequisites. The first two panels use feeds from $A$ to $B$ and $B$ to $C$. The last adds a feed from $C$ to $A$. The resulting cycle forces a tie under atomic visibility.

<a name="tab-joint"></a>

**Table 3.** Joint counts by optimal atomic batch capacity. Rows use the paired policy. Columns use the sender-first policy. Each graph contributes to one cell.

| Paired / sender first | 1 | 2 | 3 | 4 | Total |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1 | 1 | 0 | 0 | 0 | 1 |
| 2 | 24 | 21 | 0 | 0 | 45 |
| 3 | 72 | 72 | 72 | 0 | 216 |
| 4 | 446 | 774 | 1,008 | 1,606 | 3,834 |
| Total | 543 | 867 | 1,080 | 1,606 | 4,096 |

<a name="sub-8-2"></a>

### 8.2 What changes, and what remains exposed

Removing a prerequisite cannot make an existing order invalid. This explains the zeros above the diagonal of [Table 3](#tab-joint). The minimum falls on 2,396 graphs and remains unchanged on 1,700. On 446 graphs the required batch drops from all four sites to one. Under the paired policy only the empty graph permits partial visibility. Under the sender-first policy the 543 acyclic graphs permit it, since reversing all feed directions preserves cycles.

A smaller batch solves a delivery problem. The old receiver in the alternative policy still admits classical evidence. Until its cutover an arbitrary accepted route need not satisfy [Theorem 1](#thm-receive). A directed cycle can also prevent any serial solution, as [Figure 7](#fig-policy) illustrates. The counts characterize this finite design. Traffic volumes, path frequencies, policy dependencies outside the feed and the distribution of deployment graphs could all change an operational assessment.

<a name="sec-timed"></a>

### 8.3 The same graphs with messages in flight

Keep the sender-first policy and require partial visibility. Set all release indices to zero and all delay bounds to two. For each graph and capacity $k\in\lbrace 1,2,3,4\rbrace$, minimize the last switch index $H$. Every directed cycle is infeasible because each feed requires a gap of at least two. A topological order at indices $0,2,4,6$ suffices for any acyclic graph even with $k=1$. Thus seven tick values suffice to find every finite optimum in this design.

<a name="fig-deadlines"></a>

![A, B and C send to D. With a delay bound of two, capacities three, two and one give last switch indices two, three and four.](assets/en/deadlines.png)

**Figure 8.** Three senders supply a single receiver. The left arrows indicate sends. The right arrows show the two-tick gap from the last sender to D. A site switching at index $i$ uses its new state at tick $i+1$.

The graph in [Figure 8](#fig-deadlines) has a one-edge critical path of weight two. With $k=2$ and $H=2$ there are six slots for four changes. Yet all three senders would have to change at index zero for D to switch by index two. At most two can do so. Delaying D to index three suffices. This is one reason to retain capacity in [Theorem 8](#thm-windows) even when every SCC is a singleton.

<a name="tab-deadlines"></a>

**Table 4.** Number of labeled graphs by minimum last switch index and batch limit. Each row sums to 4,096. The final column counts graphs infeasible at every deadline.

| Limit | $H=0$ | 1 | 2 | 3 | 4 | 5 | 6 | Infeasible |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $k=1$ | 0 | 0 | 0 | 73 | 158 | 120 | 192 | 3,553 |
| $k=2$ | 0 | 1 | 78 | 8 | 264 | 0 | 192 | 3,553 |
| $k=3$ | 0 | 1 | 86 | 0 | 264 | 0 | 192 | 3,553 |
| $k=4$ | 1 | 0 | 86 | 0 | 264 | 0 | 192 | 3,553 |

Among the 543 acyclic graphs, exactly eight require more time at capacity two than at three. They consist of a choice of one of four centers with all three edges pointing in or all three pointing out. In the empty graph all four sites can change at index zero if $k=4$.

<a name="sub-8-4"></a>

### 8.4 Two independent checks of the time calculation

The Python oracle enumerated $7^4=2{,}401$ assignments and recorded each assignment on every subgraph it serves. The Lean harness instead examined the 75 orders per graph. It discarded orders violating a sender prerequisite and checked the remaining 2,849 graph and order combinations with the certificate verifier. All 16,384 optima or infeasibility decisions agreed.

A second test exercised release windows and self feeds. It used two sites, one feed, all 16 Boolean tables, all four directed endpoint pairs, six windows per site, three delay bounds, three capacities and two visibility modes. A direct simulation of visible subsets and packet delivery agreed with the Lean search in all 41,472 cases. The tests cover small instances only. The equivalence in [Theorem 8](#thm-windows) is independent of these sizes.

<a name="sec-bound"></a>

## 9 Certifying a finish time without enumerating orders

A planner may already have a timetable for thousands of sites. Testing its feasibility takes the local checks in [Section 7](#sec-windows). Proving that no plan finishes earlier is harder. We use a necessary condition from cumulative scheduling, where the total work in a time interval cannot exceed its capacity [[16](#ref-16)]. We apply it to senders identified by the failed mixed cells.

<a name="sub-9-1"></a>

### 9.1 Counting senders that share a lower bound

Initialize $b(x)=r_x$ and assume $k\ge 1$. For each receiver $y$, keep the feeds with $P_{01}=0$. Let $d$ be their required gap from [Table 2](#tab-arcs). The input lists each ordered pair once, with its largest gap. At a visit to $y$, group its distinct senders by the pair $(a,d)$ of current bound $a=b(x)$ and gap. For every nonempty group $X$, raise $b(y)$ to at least

<a name="eq-pack"></a>

$$
a+\left\lfloor\frac{\lvert X\rvert-1}{k}\right\rfloor+d .\tag{12}
$$

Also apply [(12)](#eq-pack) to all the retained senders together with $a=d=0$. After visiting the sites, treat completion as a common destination with gap zero from every site, including isolated ones. Take the maximum of the resulting group bounds and the all-site count with $a=d=0$. Call this value $B$.

<a name="thm-bound"></a>

**Theorem 9. Completion bound**

For any visit order, every feasible plan finishes at or after $B$. A feasible schedule finishing at $B$ is optimal.

**Proof sketch**

Inductively, every feasible schedule switches each member of $X$ at or after $a$. The first $j$ indices from $a$ hold at most $jk$ switches. Thus some sender switches no earlier than $a+\lfloor(\lvert X\rvert-1)/k\rfloor$. Its receiver must wait another $d$ indices. The same argument applies to the final groups.

The checker visits sites once in the order of their submitted indices. This order affects the strength of the bound, never its validity. The Lean proofs are `completion_le` and `tight` in [`paper/Bounds.lean`](Bounds.lean). If a feasible plan finishes later than $B$, the comparison alone leaves optimality open.

<a name="sub-9-2"></a>

### 9.2 The shortfall can grow without bound

Take $q\ge2$ disjoint groups of $q$ senders, each group feeding its own receiver. Use the sender-first rule, partial visibility, zero releases, $k=1$ and delay $q^2$. The last of the $q^2$ senders cannot switch before $q^2-1$. Its receiver therefore forces $H\ge2q^2-1$. Number the groups from one. Giving group $i$ the consecutive indices $(i-1)q$ through $iq-1$ and its receiver index $q^2+iq-1$ attains equality.

<a name="fig-forest"></a>

![Three sender groups change at indices zero through eight. The receivers follow at 11, 14 and 17. The bound of 13 falls four ticks short.](assets/en/forest.png)

**Figure 9.** An optimal plan for three groups of three senders. Each arrow spans nine indices from the last sender in $X_i$ to receiver $R_i$. The grouped bound is 13. Completion requires 17.

Each receiver sees only $q$ senders and gets a bound of at most $q^2+q-1$. At most $q$ receivers can share a positive bound, so $B\le q^2+2q-2$. The optimum exceeds $B$ by at least $(q-1)^2$. Lean proves the exact deadline and this gap in `Forest.finish_iff` and `Forest.shortfall`.

<a name="sec-census"></a>

### 9.3 How often does the bound certify an optimum?

We designed the bound using the four-site examples. To examine it on larger graphs we kept the conditions of [Section 8.3](#sec-timed) and varied the site count $m$ from four to six. All feeds require a gap of two, all release indices are zero and $k$ ranges from one to $m$. Only acyclic graphs have finite optima. In a topological visit order, each bound depends only on finalized predecessor bounds. Induction along the graph therefore gives the same $B$ for every such order.

<a name="tab-bounds"></a>

**Table 5.** Labeled acyclic graphs paired with a batch limit. Columns three through five count cases where the indicated lower bound equals the optimum. The final column counts cases missed by [(12)](#eq-pack).

| Sites | Cases | Longest path | Path and slots | Grouped | Missed |
| --- | ---: | ---: | ---: | ---: | ---: |
| 4 | 2,172 | 1,955 | 2,030 | 2,172 | 0 |
| 5 | 146,405 | 133,361 | 134,175 | 146,045 | 360 |
| 6 | 22,689,018 | 20,793,675 | 20,976,500 | 22,627,218 | 61,800 |

The first baseline is the weight of the longest path. The second takes its maximum with $\lfloor(m-1)/k\rfloor$. For six sites the grouped calculation certifies 1,650,718 additional cases. Every miss in the table is by one index. The family in [Figure 9](#fig-forest) shows why this error cannot be extrapolated to larger systems or different delays. The counts weight graphs equally within each size and do not estimate operational frequencies.

<a name="sub-9-4"></a>

### 9.4 Counting labeled graphs exactly

Number vertices in a topological order and enumerate all $2^{m(m-1)/2}$ subsets of forward edges. For each subset $G$, count its topological orders $L(G)$ by testing permutations. Give the subset weight $m!/L(G)$ in the table. Indeed, each numbered graph has $m!$ assignments of distinct labels. A particular labeled graph occurs once for each of its topological orders. The weight cancels this multiplicity, including for graphs with symmetries. We use exact fractions and check the totals independently by inclusion and exclusion over nonempty source sets [[17](#ref-17)].

For each size, the reference calculation enumerates switch times from 0 to $2(m-1)$. Spacing sites by two in a topological order proves this range sufficient. For each assignment record the largest set of forward edges it supports. Taking minima over supersets yields the exact optimum on every subgraph. Python and Lean agree on $B$ for all 201,984 numbered graph and capacity pairs. The counts and the optimum enumeration are computational checks. The general lower bound is a Lean theorem. See [`lower-bounds.csv`](data/lower-bounds.csv) for results by $k$.

<a name="fig-contention"></a>

![A feeds B. C and D feed E. An optimal schedule changes A and C at zero, D at one, B at two and E at three.](assets/en/contention.png)

**Figure 10.** The grouped bound misses a conflict. Finishing by index two forces three senders into just two slots at index zero. The lower row attains the true optimum of three.

In [Figure 10](#fig-contention), B and E each get bound two. With $k=2$ they can switch together. Their senders A, C and D compete for the same two places at index zero. Grouping separately at each receiver misses that conflict. The next section shows how to recover the missing index.

<a name="sec-intervals"></a>

## 10 Counting sites across receivers

To finish by $H$, all three senders in [Figure 10](#fig-contention) must switch by $H-2$. Two places per index force at least one sender to wait until index one. Hence $H\ge3$. This argument uses a common interval for all three sites, even though they serve different receivers.

<a name="sub-10-1"></a>

### 10.1 A second pass in reverse order

Each site uses one slot. We draw on scheduling with release dates, tails and a shared resource [[18](#ref-18), [19](#ref-19)]. The network supplies the bounds on both sides. Keep the forward values $b(x)$ from [Section 9](#sec-bound). Reverse each retained timing edge without changing its gap. Start with zero releases and run the same calculation in reverse visit order, obtaining $g(x)$. Only timing inequalities enter the reverse pass. Each advertisement keeps its original direction.

<a name="thm-interval"></a>

**Theorem 10. Interval certificate**

For any nonnegative integers $a,d$, take $X=\lbrace x\in M:b(x)\ge a,\ g(x)\ge d\rbrace$. If $X$ is nonempty, every feasible finish $H$ satisfies

<a name="eq-interval"></a>

$$
H\ge a+\left\lfloor\frac{\lvert X\rvert-1}{k}\right\rfloor+d .\tag{13}
$$

**Proof sketch**

Fix a feasible schedule $\tau$. Reflection to $H-\tau(x)$ preserves the batch limit. An edge requiring $\tau(x)+w\le\tau(y)$ now requires $(H-\tau(y))+w\le H-\tau(x)$. The two passes give $b(x)\le\tau(x)\le H-g(x)$. Thus every site in $X$ must use a slot in $[a,H-d]$. Counting slots gives [(13)](#eq-interval).

The checker takes the maximum $C$ of $B$ and the interval value. To propose a pair, it tries zero and the 32 largest distinct positive tails, scanning sites by decreasing $b$ for each tail. It then recounts $X$ from the selected thresholds. This last step makes the proof independent of how the pair was found. The cutoff limits work on large plans. It can weaken the certificate.

After sorting, each scan needs at most one visit per site. For fixed $d$, the sites that qualify enter the count as $a$ decreases. Thresholds between consecutive observed bounds cannot improve the result. Thus small instances with at most 32 distinct positive tails test every relevant pair. In [Figure 9](#fig-forest), $a=0$ and $d=9$ identify nine senders. They raise the bound from 13 to 17. See `bracket`, `recount_le` and `tight` in [`paper/Intervals.lean`](Intervals.lean).

<a name="sec-mixed"></a>

### 10.2 Testing the interval bound

We developed $C$ after examining the cases missed by $B$ in [Table 5](#tab-bounds). It recovers every miss in that table. We then varied the gap on each feed independently between one and two. At four sites each release is independently zero or one. At five sites all releases are zero. We again use every capacity from one to the site count.

<a name="tab-mixed"></a>

**Table 6.** Variable gaps. Each labeled case fixes the graph, gaps, releases and capacity. The last two columns count exact matches with the minimum finish.

| Sites | Numbered cases | Labeled cases | Grouped $B$ | Interval $C$ |
| --- | ---: | ---: | ---: | ---: |
| 4 | 46,656 | 604,736 | 600,824 | 604,736 |
| 5 | 295,245 | 15,341,405 | 15,237,485 | 15,341,405 |

For each forward pair a ternary digit denotes absence, gap one or gap two. We extend the enumeration in [Section 9.3](#sec-census) to these digits, adding the latest release to the time horizon. Python directly counts every threshold pair from the observed values. Its bounds agree with Lean on all 341,901 numbered cases. The two studies overlap and give no guarantee at seven or more sites. The data are in [`mixed-delays.csv`](data/mixed-delays.csv).

<a name="sec-barriers"></a>

### 10.3 A growing gap at fixed capacity and delay

The interval test loses information about which receivers need which senders. The following family keeps capacity and delay fixed at two, with zero releases, partial visibility and the sender-first rule. Each layer has eight sites. Receivers U, V and W require the pairs AB, AC and BC respectively. X requires D alone. Every receiver in one layer feeds all four senders in the next.

<a name="fig-barriers"></a>

![Three distinct pairs of A, B and C feed U, V and W. D feeds X. The upper row violates the gap from C to V. The lower row finishes optimally at four.](assets/en/barriers.png)

**Figure 11.** One layer. Each arrow requires a gap of two. The upper row fits the individual intervals and the batch limit but violates a feed. The lower row realizes the earliest feasible finish.

<a name="thm-barriers"></a>

**Theorem 11. Fixed-delay shortfall**

For $n\ge1$ layers with a common deadline, the minimum final index is $6n-2$. For every visit order, even allowing all threshold pairs, the bound is at most $5n-2$.

**Proof sketch**

Suppose no sender in a layer can switch before $s$. If all four receivers finish by $s+3$, at least two must finish by $s+2$. Any two require at least three distinct senders by $s$. Only two fit. The last receiver therefore switches no earlier than $s+4$, and every sender in the next layer waits until at least $s+6$. For layers numbered from zero, repeat the lower row of [Figure 11](#fig-barriers) with offset $6i$ in layer $i$. This attains $6n-2$.

To bound the calculation, the forward values for the senders in layer $i$ never exceed $5i$, and those for its receivers never exceed $5i+2$. Within a layer each receiver has at most two senders. Entering the next layer, four receivers add one slot increment plus two ticks of delay. These bounds hold initially and survive each visit in any order. The reverse values obey the same inequalities with $i$ replaced by $n-1-i$ and the roles exchanged.

Repeat the upper row of [Figure 11](#fig-barriers) with offset $5i$. This assignment respects capacity and all the computed intervals for a finish at $5n-2$. Hence neither the last grouping step nor any threshold pair can force a later finish. The assignment need not respect the actual feeds.

Lean proves the optimum, the limit for arbitrary thresholds and the shortfall of at least $n$ in [`paper/Barriers.lean`](Barriers.lean) (`finish_iff`, `any_thresholds`, `shortfall`). For a single layer the checker reports a feasible finish of four, a bound of three and unresolved optimality. Treating a gap as evidence of a shorter schedule would discard an optimal plan.

For example, concatenate 100 layers. The checker gives 498, while the first feasible finish is 598. The same feed type, batch limit and delay that gave exact results on the small acyclic graphs now leave 100 indices unaccounted for. The source of the gap is the joint choice of senders needed by two early receivers.

<a name="sec-bridge"></a>

## 11 When a single byte reverses the comparison

The comparison in [Section 8](#sec-study) changes two decisions at once. The sender stops using pairs and the old receiver starts accepting a new block on its own. At $e=2{,}000$ a pair exceeds the limit, so the sender transmits the same single block under either policy. Only the change in admission matters. Reducing $e$ to 1,656 makes the choice of transmission consequential.

<a name="tab-bridge"></a>

**Table 7.** A change at the boundary. Each cell shows $(P_{10},P_{01})$ followed by the number of four-site graphs admitting partial visibility at zero delay. The endpoint cells pass throughout.

| Extra bytes | Paired policy | Sender first | Pair when possible, accept early |
| --- | --- | --- | --- |
| 1,656 | $(1,1)$, 4,096 | $(1,0)$, 543 | $(1,1)$, 4,096 |
| 1,657 | $(0,0)$, 1 | $(1,0)$, 543 | $(1,0)$, 543 |

At 1,656 extra bytes a pair fills the 65,535-byte message exactly. Both directions of a mismatch work, so any order works. Sending singles alone reintroduces a prerequisite. At 1,657 extra bytes the paired message would take 65,536 bytes. The two baselines then give exactly the cells studied at 2,000 bytes. The counts in [Table 7](#tab-bridge) follow from those same tables.

<a name="sub-11-1"></a>

### 11.1 Combining the two rules per feed

Consider a third policy. Send both blocks throughout the transition on a feed with a working, permitted pair. Otherwise send the current single block. Accept either check before cutover and require PQ afterwards. Call this the **bridge-first policy**. The decision to send a pair is fixed per feed and does not depend on the receiver's instantaneous state.

<a name="thm-bridge"></a>

**Theorem 12. Delivery under the combined policy**

Keep the feeds, working endpoints, pair availability, windows, capacity, visibility and delivery bounds fixed. Any plan feasible under either baseline, even if the baseline differs by feed, works at the same times under the bridge-first policy.

**Proof sketch**

If a pair is available, it passes at both receivers. Otherwise the rule reduces to sender first. Thus each resulting cell equals the disjunction of the two baseline cells. Every visible subset and every send and arrival pair accepted under the chosen baseline remains admissible. The other constraints depend only on the switch times.

<a name="sub-11-2"></a>

### 11.2 An exact deadline on the line

With the assumptions of [Theorem 7](#thm-deadline), the combined policy can switch all $n+1$ sites by $H$ iff

<a name="eq-bridge"></a>

$$
\begin{cases} n+1\le (H+1)k & e\le1{,}656,\\
k\ge1\ \land\ n\max(1,D)\le H & 1{,}657\le e\le2{,}411,\\
\text{false} & e\gt 2{,}411. \end{cases}\tag{14}
$$

With a pair, counting slots gives the lower bound. Assigning $\tau_i=\lfloor i/k\rfloor$ attains it. Without a pair the sender-first bound applies. For three sites, $D=2$ and $k=3$, the earliest last index jumps from zero to four.

The cost of retaining both signing capabilities can change throughput and delay. [Theorem 12](#thm-bridge) holds the delay bound fixed. Early acceptance still permits classical-only evidence, and each interface must independently support the chosen emission rule.

<a name="sec-provision"></a>

## 12 Which senders need both blocks?

Suppose each single block fits. All sites can process PQ evidence and accept either check before cutover. Let $B$ be the senders able to supply a working pair on every outgoing feed. Other senders use only their current block. We count this extra capability separately from PQ installation. Assume no self feeds, partial visibility, $k\ge1$, bounded delays and no calendar constraints.

<a name="thm-provision"></a>

**Theorem 13. Placement of paired senders**

Allow up to $z$ senders to lose pairing before the schedule is chosen. A plan exists after every such loss iff every directed cycle $C$ contains more than $z$ members of $B$. If only $\lvert B\rvert\ge b$ is known on $m$ sites, with $0\le b\le m$, the guarantee for all placements is equivalent to

<a name="eq-shortest"></a>

$$
m-\max(b-z,0)\lt \lvert C\rvert \qquad\text{for every directed cycle }C.\tag{15}
$$

If the times must be fixed before the loss and $z\ge1$, the original graph must be acyclic, and that suffices.

**Proof sketch**

Each unpaired sender must precede its receivers. A residual cycle makes this impossible. Otherwise take a topological order and space successive changes by more than the largest delay. Every cycle must therefore keep a paired sender. For arbitrary placements the complement of the surviving set can cover a cycle exactly when its size reaches the cycle length. A fixed plan must respect every feed, since any particular sender may lose pairing.

<a name="fig-provision"></a>

![A shares a two-way feed with B and another with C. Pairing at A suffices, pairing at B alone fails, and pairing at A, B and C tolerates one loss.](assets/en/provision.png)

**Figure 12.** An arrow in each direction joins A to B and A to C. Filled circles supply pairs. D is isolated. In the last panel an order can be chosen after any one loss, although no single order works for every loss.

In [Figure 12](#fig-provision), choosing A suffices with no loss. A count alone must reach three. After one possible loss, the two thresholds rise to three and four. If A loses pairing, A must precede B. If B loses pairing, the order reverses.

At $z=0$ the minimum is the directed feedback vertex set number [[20](#ref-20)]. Lean uses nonempty sets in which every member has a feed to another member. Each such set contains a cycle by finiteness, and the vertices of every cycle form such a set. The proof schedules a site with no outgoing precedence last and recurses. [Section 16.2](#sec-ftfvs) relates the test to fault-tolerant feedback vertex sets.

<a name="tab-provision"></a>

**Table 8.** Number of four-site graphs by minimum number of paired senders, with all pairs fitting. Targeted placement chooses the identities. Arbitrary placement guarantees the result from the count alone.

| Placement and losses | 0 sites | 1 | 2 | 3 | 4 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Targeted, $z=0$ | 543 | 2,632 | 920 | 1 | 0 |
| Arbitrary, $z=0$ | 543 | 6 | 180 | 3,367 | 0 |
| Targeted, $z=1$ | 543 | 0 | 1,440 | 1,284 | 829 |
| Arbitrary, $z=1$ | 543 | 0 | 6 | 180 | 3,367 |

We enumerated 24 serial orders for each surviving set. The results matched the Lean test on all $4{,}096\times16\times2=131{,}072$ graph, placement and loss-budget combinations. Targeting reduced the required count on 3,546 graphs at $z=0$ and 2,718 at $z=1$.

<a name="sec-survivors"></a>

## 13 Choosing a common profile after a withdrawal

Three sites offering $\lbrace a,b\rbrace$, $\lbrace b,c\rbrace$ and $\lbrace a,c\rbrace$ can agree in pairs. They cannot all migrate to the same profile. We now ask how much information about the offers a planner needs to guarantee agreement, including after some profiles become unavailable.

<a name="sub-13-1"></a>

### 13.1 Which common sets can the counts realize?

Let $U$ be a catalog of $m$ named profiles. Filter it to $B\subseteq U$ by the workload, admission and rollout tests. Let $R$ be a set of $r\gt 0$ participants. Participant $v$ offers $A_v\subseteq U$ with prescribed size $0\le n_v\le m$. Write $C$ for the eligible common profiles and $g$ for the total number of missing participant–profile pairs,

<a name="eq-inter"></a>

$$
C=B\cap\bigcap_{v\in R} A_v,\qquad g=\sum_{v\in R}(m-n_v).\tag{16}
$$

<a name="thm-common"></a>

**Theorem 14. Exact realization**

For any specified $K\subseteq B$, some offers with the prescribed counts realize $C=K$ iff

<a name="eq-realize"></a>

$$
\max(0,\lvert B\rvert-g)\le\lvert K\rvert\le\min\bigl(\lvert B\rvert,\min_{v\in R} n_v\bigr).\tag{17}
$$

**Proof sketch**

Each member of $B\setminus K$ must be missing somewhere. All offers must contain $K$. Conversely, let each participant omit up to $m-n_v$ previously uncovered members of $B\setminus K$. Fill any remaining omissions outside $K$, possible since $\lvert K\rvert\le n_v$. The lower bound ensures enough omissions to cover $B\setminus K$.

<a name="sub-13-2"></a>

### 13.2 A family of possible survivor sets

Specify each event by the set $D\subseteq B$ left after it. Let $\mathcal D$ collect the sets for all events under consideration, including combinations if relevant. The operator chooses the target after observing the event. With fixed offers the requirement is $\forall D\in\mathcal D,\ \exists a\in C\cap D$. A single target need not survive every event. Define the minimum hitting set size

<a name="eq-cover"></a>

$$
\lambda=\min\lbrace \lvert K\rvert:K\subseteq B,\ \forall D\in\mathcal D,\ K\cap D\ne\varnothing\rbrace ,\tag{18}
$$

with $\lambda=\lvert B\rvert+1$ when no such set exists.

<a name="thm-mixed"></a>

**Theorem 15. Overlapping withdrawals**

Coordinated offers can meet the requirement iff $\lambda\le\lvert B\rvert$ and $\lambda\le n_v$ for all $v$. Every assignment with the given counts meets it iff $g\lt \lvert D\rvert$ for each $D\in\mathcal D$.

**Proof sketch**

A successful common set is a hitting set. Conversely, install a minimum hitting set everywhere and fill each offer to size. For the universal claim apply [Theorem 14](#thm-common) to each $D$ in place of $B$. At $g=\lvert D\rvert$ the common set in $D$ can already be empty.

If $\mathcal D$ is nonempty and $b=\min_{D\in\mathcal D}\lvert D\rvert\gt 0$, the least uniform offer size guaranteeing agreement for all assignments follows from $r(m-d)\lt b$,

<a name="eq-minimum"></a>

$$
d_{\mathrm{min}}=m-\left\lfloor\frac{b-1}{r}\right\rfloor.\tag{19}
$$

If $b=0$ even complete coverage fails. The same hitting set operation has two roles in this paper. In [Theorem 2](#thm-cut) it identifies a small set of signers whose loss blocks a demand. Here it identifies a small set of profiles to provision in common.

<a name="sec-case"></a>

## 14 Three sites, fifteen profiles and two families

Let $\gamma$ assign each profile to one withdrawal family. An event removes up to $f$ families. For known offers we need $\lvert \gamma(C)\rvert\gt f$. Intersect profile names before counting families, since two variants in the same family need not interoperate. With coordination, $\lvert \gamma(B)\rvert\gt f$ and $n_v\gt f$ for all $v$ suffice and are necessary. Provision one common profile from each of $f+1$ families. If each name is its own family, the all-assignments condition reduces to $g+f\lt \lvert B\rvert$.

<a name="sub-14-1"></a>

### 14.1 A worked instance

Return to the three-site line with $e=2{,}000$, the paired policy, zero delay and atomic capacity three. Each feed has its own eight-segment workload with signing material available. The three planning sites are the participants here. Of the fifteen FIPS profiles, only the three ML-DSA and two SLH-DSA-128s variants fit after migration. All five can migrate in one atomic batch.

<a name="tab-quota"></a>

**Table 9.** Minimum profiles per site out of fifteen. The last row allows either type of event on its own. A cross-family pair consists of one eligible profile from each family.

| Withdrawals | Least left $b$ | Coordinated | All assignments |
| --- | ---: | ---: | ---: |
| None | 5 | 1 | 14 |
| Any one name | 4 | 2 | 14 |
| Either family | 2 | 2 | 15 |
| Either family or any cross-family pair | 2 | 3 | 15 |

Suppose each site offers fourteen profiles and omits a different ML-DSA profile. They lose all common options when SLH-DSA is withdrawn. Two coordinated names suffice for family withdrawals. Once pairs are also at risk, two names from the same family fail together and so does every pair from distinct families. Any three eligible names spanning both families suffice.

<a name="fig-overlap"></a>

![Three ML-DSA profiles and two SLH-DSA profiles form six pairs. Provisioning 44, 65 and SHA2-128s leaves a survivor in all eight events.](assets/en/overlap.png)

**Figure 13.** Six synthetic pair events supplement the two family events. The highlighted profiles form one minimum hitting set for the eight survivor sets. The edges specify assumed common losses.

Under partial visibility the paired policy retains only ML-DSA by [Corollary 6](#thm-phase). No offer size then covers loss of ML-DSA. Switching to the bridge-first policy restores both SLH-DSA options on this line, provided receivers permit early acceptance.

<a name="sub-14-2"></a>

### 14.2 Applying the test to a specific path

For a path campaign let $R$ include every distinct signer and the final receiver. Filter $B$ by a feasible plan and a successful PQ-only path test with all signers enabled, fixing the keys, databases, signing inputs and links per profile. Under plan validity, signer discipline, signing records and faithful origin data, membership in $C$ is equivalent to a feasible plan and a safely generated route supported by these offers. The plan may depend on the observed loss. Any old signing material required during migration must remain available. The result gives no bound on recovery time.

<a name="sec-evidence"></a>

## 15 Evidence and its scope

<a name="sub-15-1"></a>

### 15.1 From one packet to a selected route

For ML-DSA, start with an empty protected routing table and replay a finite sequence of packets and control events. Suppose the receiver requires PQ verification at a prefix of this sequence. The modeled transitions preserve that requirement and revalidate stored candidates on changes to the table's configuration. The receiver can retain a dual-signed route learned before cutover if it passes again.

For any subsequent selection, assume sound trust anchors and issuance rules, an issuance record, a current database matching the repository view, honest signing discipline and the signing records in [Theorem 1](#thm-receive). The selected route then satisfies [(2)](#eq-safe). Its exact packet occurred in the ingress history and passed admission at reception. It also passes under the current policy and database. The choice of ranking function is arbitrary within the admitted candidates.

<a name="sub-15-2"></a>

### 15.2 Probability of an unsafe selection

For finitely many observations indexed by $i$, let $B_i$ denote an unsafe selection after cutover. Let $F_i$ denote a failure of database fidelity, signing discipline, coverage of honest keys or reconciliation of logged queries with canonical signing requests. Suppose that for every observation and key the corresponding marginal distribution is realized by a client in the specified ML-DSA signing experiment. Then

<a name="eq-risk"></a>

$$
\Pr\left[\bigcup_i B_i\right]\le \Pr\left[\bigcup_i F_i\right]+\sum_{i,k,j}\mathrm{Adv}_{i,k,j}.\tag{20}
$$

Outside the failure event an unsafe selection exposes a successful verification on an unqueried input. A union bound sums the success probabilities of the corresponding experiments over observations $i$, keys $k$ and bounded path positions $j$. The observations may be correlated. The experiment uses classical signing queries. We give neither a numerical estimate of these terms nor a reduction for a quantum signing oracle. An arbitrary classical-lane verifier in [Theorem 1](#thm-receive) does not remove the assumptions on the PQ lane or the RPKI.

<a name="sub-15-3"></a>

### 15.3 Proof checking, finite checks and interoperability

We checked the 167 research modules in Lean 4.37.0 [[21](#ref-21)] with kernel replay. The audit covered 9,455 declarations. Of these, 4,681 were theorem declarations, including generated lemmas. Their only axiom dependencies were `propext`, `Classical.choice` and `Quot.sound`. The separate audit of 37 supplementary modules covered 2,430 declarations, including 1,749 theorem declarations, under the same restriction. We replayed these proofs as well. Independently of [Section 8](#sec-study), enumeration checked 25,643 cases, comprising 4,096 prerequisite graphs, 512 graph and checkpoint pairs, 291 boundary cases and 20,744 size cases. All agreed with the implementation.

We tested the VCVio implementations [[22](#ref-22)] against OpenSSL 4.1.0 on macOS arm64. We fixed a single PQ profile per run, bound its name in the context and used documentation identifier `0xFB` [[23](#ref-23)]. For all three ML-DSA profiles, two-segment messages agreed in both directions. The inbound tests also covered a second ECDSA P-256 block.

Across twelve SLH-DSA profiles, Lean verified 50 OpenSSL signatures. The 38 complete in-budget UPDATEs matched byte for byte. Twelve one-segment extensions exceeded the length limit, so the harness never serialized a truncated length. In reverse, OpenSSL accepted all twelve one-segment signatures produced by Lean and rejected all 48 trials changing the hash identifier, context, target AS or a signature bit. Comparisons between two PQ profiles use the length and planning models only.

<a name="sec-comparisons"></a>

## 16 Two placement problems in reliability and graph theory

If an AS stops signing, paths that require its signature become unavailable. If a sender can still sign but loses the ability to send both blocks, its receivers may have to switch later. These two kinds of loss lead to different placement problems.

<a name="sec-tail"></a>

### 16.1 Signer placements and the system signature

Fix the confirmed signers $S$, the pool $R=U\setminus S$ of $r$ possible additions, the candidates and the outage budget $t$ of [Theorem 4](#thm-shares). For $X\subseteq R$, set $\phi(X)=1$ if every demand retains a candidate after any loss of at most $t$ signers from $S\cup X$, and zero otherwise. Each component represents one possible addition. The outages, which may also affect $S$, are already part of the test.

Adding a signer preserves success. When $\phi(\varnothing)=0$ and $\phi(R)=1$, this makes $\phi$ a semicoherent structure function. Marichal and Mathonet [[24](#ref-24), arXiv Eq. (5)] index its tail signature $\overline{S}_i=\sum _{j=i+1}^r s_j$ by the number $i$ of unavailable components. We count additions, so the indices run in opposite directions. For $0\le m\le r$,

<a name="eq-tail"></a>

$$
p_m=\frac{c_m}{\binom{r}{m}} =\frac{1}{\binom{r}{m}}\sum_{X\subseteq R, \lvert X\rvert=m}\phi(X) =\overline{S}_{r-m}.\tag{21}
$$

The signature has entries $s_i=\overline{S}_{i-1}-\overline{S}_i$ for $1\le i\le r$. In the upper row of [Figure 3](#fig-known), a placement passes exactly when it includes AS 2 or AS 3. The shares for zero through four additions are $(0,1/2,5/6,1,1)$. Reversing them gives the tail $(1,1,5/6,1/2,0)$ and taking differences gives $s=(0,1/6,1/3,1/2)$. To check this, withdraw the four additions one at a time in all 24 orders. Counting the orders by the step at which $\phi$ first falls to zero gives $(0,4,8,12)$. If the confirmed signers alone suffice, every share is one. If the full pool fails, every share is zero. Both constant cases fall outside the endpoint assumptions.

With independent, identically distributed continuous lifetimes, $s_i$ is the probability that the system fails on component failure number $i$ [[24](#ref-24)]. Here we count sets to find the first $m$ meeting a target share. We use no lifetime data. Under uniform sampling of $m$ additions, $p_m$ is the probability of selecting a passing placement.

<a name="sec-ftfvs"></a>

### 16.2 Paired senders and fault-tolerant feedback vertex sets

Misra [[25](#ref-25), Definition 2 and Observation 2.1] defines a fault-tolerant feedback vertex set (FT-FVS) on an undirected graph. After any $z$ or fewer faults, deleting the selected vertices that escaped the faults must leave a forest. Equivalently, each cycle must contain at least $z+1$ selected vertices. The algorithmic results concern one fault.

In [Theorem 13](#thm-provision), let $G$ be the directed graph of feeds, $B$ the senders provisioned for both blocks and $F$ the fault set. Only members of $B\cap F$ lose pairing. A sender in $B\setminus F$ still receives advertisements, but none of its outgoing feeds imposes precedence. No directed cycle of precedence can pass through it. Writing $\operatorname{Acyclic}$ for absence of directed cycles, the condition for scheduling after each loss is

<a name="eq-ftfvs"></a>

$$
\forall F\subseteq V(G),\quad \lvert F\rvert\le z \quad\Longrightarrow\quad \operatorname{Acyclic}\bigl(G-(B\setminus F)\bigr).\tag{22}
$$

Deletion applies only to the cycle test. All sites still switch. For example, $u\to v$, $v\to w$ and $u\to w$ form a triangle if directions are ignored. The order $u,v,w$ works without any pairs. The undirected algorithms therefore do not apply directly.

Let $P(F,\tau)$ mean that schedule $\tau$ works after the allowed fault set $F$. The test decides $\forall F \exists\tau P(F,\tau)$. A fixed plan requires $\exists\tau \forall F P(F,\tau)$. Consider $u\leftrightarrow v$ with both senders provisioned and $z=1$. If $u$ alone loses pairing, it must switch first. A loss at $v$ reverses the order. Each loss permits a schedule, yet no single schedule covers both. For $z\ge1$, a fixed plan exists exactly when $G$ itself is acyclic.

For $z=1$, we tested all 65,536 combinations of 4,096 four-site graphs and 16 placements. A fixed order works in 8,688 cases. Another 10,051 require choosing the order after the loss. Testing for cycles after deletion and enumerating all 24 orders gave the same decisions.

[`paper/Comparisons.lean`](Comparisons.lean) proves the finite identity [(21)](#eq-tail), the equivalence of adaptive scheduling and [(22)](#eq-ftfvs), and the two-site example.

<a name="sec-probability"></a>

## 17 How rollout order and outages change availability

Return to the upper row of [Figure 3](#fig-known). ASes 1 and 4 sign, receiver 6 requires PQ verification, and the candidate signer sets are $\lbrace 1,2\rbrace ,\lbrace 1,3\rbrace ,\lbrace 4\rbrace$. Two of the four possible next signers give a second path. Suppose ASes 2, 3, 5 and 6 are next with probabilities 45%, 35%, 10% and 10%. The share of placements tolerating any one loss is 50%. The chance of choosing one is 80%. How often would a candidate actually remain?

<a name="sec-law"></a>

### 17.1 Two events on the same outcomes

Fix the demands, eligible signers, candidate checks, receiver coverage and loss budget $t$ of [Section 16.1](#sec-tail). Give each outcome a nonnegative rational mass summing to one over a finite space. An outcome specifies the $m$ additions $X_m\subseteq R$ and a set $Z$ of ASes unable to sign in one observation window. Put $D_m=S\cup X_m$. Write $L(D)=1$ if every demand has a candidate whose signers all lie in $D$. With $\mu_m(X)=\Pr[X_m=X]$, define

<a name="eq-prob"></a>

$$
R_m=\Pr[\phi(X_m)=1]=\sum_{X\subseteq R, \lvert X\rvert=m}\mu_m(X)\phi(X), \qquad A_m=\Pr[L(D_m\setminus Z)=1].\tag{23}
$$

$R_m$ tests the placement against every allowed loss. $A_m$ tests the realized loss once. Both refer to candidate availability. The risk of accepting an unauthorized route has separate premises in [(20)](#eq-risk).

<a name="thm-law"></a>

**Theorem 16. From a placement test to a window probability**

Uniform sampling gives $R_m=p_m$. If every placement of size $m$ has positive mass, $R_m=1$ exactly when all such placements pass. For any joint law of additions and outages,

<a name="eq-lowerprob"></a>

$$
A_m\ge\max\lbrace 0,R_m-\Pr[\lvert D_m\cap Z\rvert\gt t]\rbrace .\tag{24}
$$

If the additions are nested in every outcome and the same potential outage $Z$ applies at every stage, both $R_m$ and $A_m$ are nondecreasing.

**Proof sketch**

Under uniform sampling each summand has weight $1/\binom{r}{m}$. A failing placement with positive mass prevents probability one. A passing placement preserves a candidate whenever at most $t$ active signers stop. Subtracting the mass of all larger outages gives [(24)](#eq-lowerprob). For nested additions, extending the placement preserves $\phi$, and removing the same $Z$ preserves inclusion of the remaining signer sets. Average both implications over the outcomes.

These qualifications matter. Always choosing AS 2 gives $R_1=1$ even though AS 5 alone fails. A separate experiment always choosing $\lbrace 5,6\rbrace$ gives $R_2=0$. Taking prefixes of one random order enforces nesting. Marichal and Mathonet [[26](#ref-26), arXiv Theorem 2] derive weights from the ranks of dependent component lifetimes. We specify probabilities directly on the orders in which ASes start signing.

<a name="sec-outages"></a>

### 17.2 When an extra signer helps

After the weighted first choice above, permute the three remaining ASes uniformly. Compare this with a uniform order of all four. In either case the first $m$ additions pass the one-loss test exactly on the event $B_m$ that AS 2 or AS 3 has joined. Suppose only ASes 1 and 4 can stop signing in the window, each with probability $p=0.01$. Let $q$ be the probability that both stop. The event $H$ that only AS 4 stops has probability $h=p-q$.

AS 4 alone supplies a candidate while it is up. Otherwise AS 1 must be up and $B_m$ must hold. Thus

<a name="eq-live"></a>

$$
A_m=1-p+\Pr[B_m\cap H].\tag{25}
$$

If the order is independent of the outage, $A_m=1-p+R_m h$. Independence of the two AS outages is a separate assumption. It gives $q=p^2$. With both assumptions and one weighted addition, $A_1=0.99+0.8\times0.0099=0.99792$.

<a name="sec-dependence"></a>

### 17.3 How much does independence matter?

A coupling assigns probabilities to order and outage pairs, preserving the probability of each of the 24 orders and each of the four outage states.

<a name="thm-coupling"></a>

**Theorem 17. Sharp availability range in the six-AS example**

Fix these two distributions and a prefix length $m$. A rational value of $A_m$ is attainable by a coupling exactly when

<a name="eq-sharp"></a>

$$
1-p+\max\lbrace 0,R_m+h-1\rbrace \le A_m\le 1-p+\min\lbrace R_m,h\rbrace .\tag{26}
$$

A target holds for every coupling exactly when it is at most the lower endpoint.

**Proof sketch**

Write $u=\Pr[B_m\cap H]$. The four cells for occurrence or absence of $B_m$ and $H$ have masses $u,R_m-u,h-u,1-R_m-h+u$. Nonnegativity gives the Fréchet–Hoeffding bounds [[27](#ref-27), Eq. (2.2.5)]. Conversely, split each positive cell among its orders and outages in proportion to their conditional masses within the row and column, multiplying the two proportions. Skip zero cells. Summing by order or by outage recovers every original probability. Apply [(25)](#eq-live).

<a name="tab-probability"></a>

**Table 10.** ASes 1 and 4 fail independently. The two $A_m$ columns assume order and outage are independent. Dropping this assumption gives the same range for either order distribution.

| $m$ | Uniform $R_m$ | Weighted $R_m$ | Uniform $A_m$ | Weighted $A_m$ | Range of $A_m$ |
| --- | --- | --- | --- | --- | --- |
| 0 | 0 | 0 | 99.000% | 99.000% | 99.00% |
| 1 | $1/2$ | $4/5$ | 99.495% | 99.792% | 99.00–99.99% |
| 2 | $5/6$ | $14/15$ | 99.825% | 99.924% | 99.00–99.99% |
| 3 | 1 | 1 | 99.990% | 99.990% | 99.99% |
| 4 | 1 | 1 | 99.990% | 99.990% | 99.99% |

<a name="fig-probability"></a>

![With independent AS losses and order independent of losses, 99.75% takes one weighted or two uniform additions. Guaranteeing that target under any coupling takes three. With simultaneous losses the target is infeasible.](assets/en/probability.png)

**Figure 14.** Both curves assume independent AS losses and an independent order. The horizontal dashed line marks the illustrative 99.75% target.

With one weighted addition, all the mass of $H$ fits within the 20% of orders without a backup or within the other 80%. For either order law in [Table 10](#tab-probability), one coupling attains all lower endpoints and another all upper endpoints. By monotonicity, a minimum at $m=2$ also minimizes $A_1$, and a maximum at $m=1$ also maximizes $A_2$. All other rows have a single value.

For a target $1-p\lt g\le 1-q$, independent rollout calls for $R_m\ge(g+p-1)/(p-q)$, and a guarantee for all couplings calls for $R_m\ge g+q$. Both tests are exact. At $g=0.9975$ and $q=0.0001$ the thresholds are $25/33$ and 99.76%. The first takes one weighted or two uniform additions, the second three ([Figure 14](#fig-probability)). A joint outage probability above 0.25% rules out this target.

[`paper/Probability.lean`](Probability.lean) proves [Theorem 16](#thm-law). [Theorem 17](#thm-coupling) combines [`paper/Coupling.lean`](Coupling.lean) with the candidate test in [`paper/Availability.lean`](Availability.lean). All 20 synthetic rows in [`probability.csv`](data/probability.csv) agree with [`paper/ProbabilityExample.lean`](ProbabilityExample.lean). Estimating frequencies would require data linking order to outages.

<a name="sec-scale"></a>

## 18 Which group should sign first?

Suppose an operator can set a quota for each of two groups but cannot choose the signers within a group. For the candidates in [Figure 4](#fig-shares), alternating between groups can help or hurt. The direction depends on whether the backup needs either of two signers or both. We first allow arbitrary candidates, then derive the exact policy comparison for these three cases.

<a name="sec-compact"></a>

### 18.1 An exact calculation from the signers on paths

Partition the eligible additions into disjoint groups $G,H$. Each has a uniform random permutation, drawn once. Take the first $k$ and $\ell$ elements respectively. Each particular subset of size $k$ in a group of size $n$ occurs in $k!(n-k)!$ permutations. With independent orders, the mean of the placement test $\phi$ at fixed counts is the two-type survival signature of Coolen and Coolen-Maturi [[28](#ref-28)] for a nonconstant semicoherent test. We use signer counts in place of surviving component counts. Constant tests also admit the same average. Mixing over splits with their subset multiplicities recovers the one-group average of [Section 16.1](#sec-tail).

<a name="thm-compact"></a>

**Theorem 18. Projection and search**

Only $a$ eligible identities of a group of size $n$ appear on the candidate paths. The probability of a specified pattern with $i$ of these present in a quota of $k$ is

<a name="eq-pattern"></a>

$$
w(n,k,a,i)=\frac{\binom{n-a}{k-i}}{\binom{n}{k}} =\frac{(k)_i(n-k)_{a-i}}{(n)_a}, \qquad (b)_j=\prod_{h=0}^{j-1}(b-h).\tag{27}
$$

An infeasible pattern has weight zero. With independent orders multiply the two weights and sum over passing pattern pairs. Along any nested quota schedule the pass rate is nondecreasing.

**Proof sketch**

Choose the remaining $k-i$ identities off the paths. Cancelling factorials gives the second expression. All completions have the same covered candidates and the same verdict against every loss of at most $t$ signers. Removing off-path signers from a loss can only decrease its size. Extending either prefix preserves every passing placement.

With $b$ eligible identities on paths in the other group, at most $2^{a+b}$ patterns enter each evaluation. Each still requires a candidate test. The falling factorials have at most $a$ or $b$ factors. The integer lengths grow with population size. A binary search for a target placement rate takes logarithmically many evaluations in the total group size, with separate answers for zero additions and an unreachable target.

In the second input of [`paper/data/groups.json`](data/groups.json), two demands share a prospective signer. The groups contain one and two million eligible ASes. Only five appear on paths, giving 32 patterns. After half of each group joins the one-loss pass rate is $3499999/7999996$. For a 95% placement target the minimum is 2,552,787 additions with the smaller group first and 2,776,393 with the larger first. [`paper/GroupSurvey.lean`](GroupSurvey.lean) connects the calculation to the full draws and proves minimality. The JSON reader is outside that proof.

<a name="sec-one-law"></a>

### 18.2 One law for an entire rollout

The preceding monotonicity also closes a quantifier gap in [(26)](#eq-sharp). An endpoint for each $m$ might otherwise require changing the outage law between stages. Sort complete rollout outcomes by the first stage at which the backup works, placing those that never pass last. To maximize overlap at every stage, allocate the rescuable outage event of mass $h$ to the earliest outcomes. Split the last mass if necessary. To minimize overlap, start at the other end. Within each outage category restore the original conditional distribution. These two laws attain the two endpoint curves for all stages at once. [`paper/NestedCoupling.lean`](NestedCoupling.lean) proves this for any finite nested event sequence.

<a name="sec-balance"></a>

### 18.3 When the best allocation reverses

Return to the 302 eligible ASes in [Figure 4](#fig-shares). Split them equally, with AS 1 in $G$ and 600 in $H$. Let each group have size $n$, put $m=k+\ell$, $x=k/n$, $y=\ell/n$ and let $u$ be the probability of including both marked ASes. ASes 2 through 8 already sign. The primary needs $\lbrace 3,4\rbrace$. Its alternatives need AS 2 and either marked AS, specifically AS 1, or both. The other demand has disjoint active paths $\lbrace 5,6\rbrace$ and $\lbrace 7,8\rbrace$.

<a name="thm-balance"></a>

**Theorem 19. Optimal split at each total**

The probabilities of tolerating any one loss in these three cases are $x+y-u$, $x$ and $u$. Under independence $u=xy$. Filling one group first maximizes the first probability and minimizes the third. Alternating maximizes the third and minimizes the first. With unrestricted dependence the respective minima over couplings are $\max(x,y)$, $x$ and $\max(0,m/n-1)$. Thus balancing loses its advantage for the third case.

**Proof sketch**

Loss of AS 3 proves necessity. A disjoint alternative suffices. At fixed $m$, moving one slot from $k$ to $\ell$ increases $k\ell$ by $k-\ell-1$ when $k\gt \ell+1$. This covers every feasible integer split. Equal and reversed ranks for the two marked ASes attain $u=\min(x,y)$ and $u=\max(0,x+y-1)$ at all quotas. Fill the remaining ranks uniformly in each group.

<a name="fig-scale"></a>

![With 151 ASes per group and outages independent of rollout, alternation needs 154 additions if either signer suffices, or 229 with unknown group dependence. Requiring both gives 263 and 266.](assets/en/scale.png)

**Figure 15.** Fewest additions for $n=151$. G or H fills that group first. GH alternates from G. The squares require a guarantee under every coupling of group orders. Outages are independent of rollout.

Only ASes 2 and 3 may stop in the sampled window, independently at 1% each. A ready backup helps exactly when only 3 stops. The 99.75% target again requires $R_m\ge25/33$ for independent rollout and outages or $R_m\ge0.9976$ for all their couplings. In the latter case, the alternating counts in [Figure 15](#fig-scale) rise to 288, 301 and 302 for independent group orders, and to 301, 301 and 302 otherwise.

<a name="tab-scale"></a>

**Table 11.** One million ASes, 598,000 fixed signers and $n=151{,}000$. Rollout and outages are independent. Only the last column allows dependent group orders.

| Requirement | G | GH | H | GH, all group laws |
| --- | ---: | ---: | ---: | ---: |
| Either | 114,394 | 153,306 | 114,394 | 228,787 |
| AS 1 | 114,394 | 228,787 | 265,394 | 228,787 |
| Both | 265,394 | 262,858 | 265,394 | 265,394 |

[Table 11](#tab-scale) scales the sampling frame while keeping the paths fixed. [`paper/JointSchedule.lean`](JointSchedule.lean) certifies all 72 minima in [`scale.csv`](data/scale.csv). For each case, one law on full orders and outages witnesses every earlier failure to reach the target.

<a name="sec-services"></a>

## 19 What changes when every service matters?

Increasing the number of eligible signers need not change the number that can affect a candidate. We now grow both the signer set and the demand list. A service succeeds when each of its demands has a candidate in one observation window. There are three different questions. Do all services succeed together? What fraction succeeds on average? How often does this fraction meet a target?

<a name="sec-conjunction"></a>

### 19.1 All demands at once

Give the $d\ge1$ services separate AS identifiers by prefixing each local identifier with the service index. The route check on the combined demand list then equals the conjunction of the $d$ local checks. The service outcomes may still be dependent. For example, all services may use the same maintenance window.

<a name="thm-services"></a>

**Theorem 20. Simultaneous coverage**

Fix each complete local distribution, with pass probabilities $r_i$. Under independence the probability of simultaneous success is $\prod_i r_i$. Over all joint laws with these marginals its attainable rational values are exactly

<a name="eq-services"></a>

$$
\max\left(0,1-\sum_{i=1}^d(1-r_i)\right)\le A\le\min_{1\le i\le d}r_i.\tag{28}
$$

**Proof sketch**

The bounds follow by considering the union of failures and each individual success. To add a service, couple the conjunction so far to the new success event as in [Theorem 17](#thm-coupling). At each end one may choose the corresponding endpoint for the earlier conjunction. For an intermediate value $a$, an earlier rate between $a$ and $a+1-r_d$ suffices. This interval intersects the earlier attainable interval by [(28)](#eq-services). The construction keeps every earlier outcome probability. Under independence distribute the product over the finite sums.

<a name="fig-services"></a>

![Each service has availability 99.99%. With independence, the chance that all work falls from 90.483289% at 1,000 to 36.786105% at 10,000. With unspecified dependence the lower bounds are 90% and zero.](assets/en/services.png)

**Figure 16.** Each service has a 99.99% chance of success. The dotted line is the upper endpoint under unrestricted dependence. The dashed line is the lower endpoint. The table extends to 999,999 signers and 222,222 demands.

For [Figure 16](#fig-services), give each service the two demands of [Section 18.3](#sec-balance) requiring both marked ASes for the backup. All nine signers are active initially. The new outage law gives mass $1/50000$ to each singleton and each of $\lbrace 2,3\rbrace$, $\lbrace 1,4\rbrace$, $\lbrace 600,3\rbrace$, $\lbrace 5,7\rbrace$ and $\lbrace 6,8\rbrace$. The remaining $49986/50000$ goes to no loss. Precisely the five pairs block service. Each of the $9d$ signers changes a passing outcome to a failing one in a supported pair of states.

<a name="sec-service-share"></a>

### 19.2 Average coverage and a target share

At $d=25$, the independent probability of all services working is 99.750300% to six decimal places. At $d=26$ it drops to 99.740325%. For this particular law, the 99.75% target holds exactly through 25 services both under independence and when requiring a guarantee for every coupling. The two curves differ. They happen to cross the target between the same consecutive integers.

At $d=111{,}111$, simultaneous success under independence is about 0.001494%. Yet a service selected uniformly, independently of the outcomes, succeeds with probability 99.99%. A decision about the user experience therefore requires a choice of unit and weights. These services carry equal weight, regardless of traffic.

<a name="thm-service-share"></a>

**Theorem 21. Fraction of services that work**

Let $F$ count failed services and $C=1-F/d$. For any dependence, the expected fraction $\mathbb{E}[C]$ is $\sum _i r_i/d$. If all $r_i=r$, the greatest attainable probability of at least $k$ failures, for $1\le k\le d$, is

<a name="eq-tail-service"></a>

$$
\max_{\pi}\Pr_{\pi}[F\ge k]=\min\left(1,\frac{d(1-r)}{k}\right).\tag{29}
$$

**Proof sketch**

Sum the failure indicators to obtain $\mathbb{E}[F]=d(1-r)$ in the equal-rate case. Apply Markov's inequality. When the mean is at most $k$, choose a uniform set of $k$ failures with probability $d(1-r)/k$, and no failures otherwise. When the mean exceeds $k$, mix a uniform set of size $k$ with the full set to give the desired mean. Every service fails with probability $1-r$. Within each status, sample from the original conditional distribution, omitting zero-mass cases. This preserves the entire local laws. The witness may depend on $k$.

The equal-rate bound is the corresponding case of the classical extremal Bernoulli sum bound reviewed by Padmanabhan and Natarajan [[29](#ref-29), Eq. (7)]. Our formalization carries the construction through the local outage laws and the combined route test.

<a name="sec-service-example"></a>

### 19.3 One local rate, three different answers

More generally, let $0\lt q\le1$ and $b=\lfloor d(1-q)\rfloor$. Then $C\ge q$ means at most $b$ failures. Using [(29)](#eq-tail-service) for $b+1$ failures and for $d-b$ successes gives the exact interval

<a name="eq-share-range"></a>

$$
1-\min\left(1,\frac{d(1-r)}{b+1}\right)\le\Pr[C\ge q]\le \min\left(1,\frac{dr}{d-b}\right).\tag{30}
$$

A rational mixture of the two endpoint laws preserves every marginal and attains any intermediate rational value. The endpoints for different questions may require different joint laws.

In the largest example, 99.9% coverage allows at most 111 failures. With $k=112$, the sharp guarantee is $1-111111/1120000$, or 90.079375%. Another joint law picks 11 or 12 failures uniformly, with probability 0.1111 of picking 12. The expected failure count is 11.1111. Every service retains its local law. At least 99.9% work in every window, yet there is no window in which all work.

<a name="tab-coverage"></a>

**Table 12.** The same local outage laws on 111,111 services. All three rows allow arbitrary dependence.

| Quantity | Minimum | Maximum |
| --- | --- | --- |
| Probability that all services work | 0% | 99.99% |
| Probability that at least 99.9% work | 90.079375% | 100% |
| Expected fraction that work | 99.99% | 99.99% |

The two steps in [Table 12](#tab-coverage) use [`paper/ParallelServices.lean`](ParallelServices.lean) for the combined route test and [`paper/ServiceShare.lean`](ServiceShare.lean) for the coverage bounds. The 23 sizes in [`services.csv`](data/services.csv) use integer arithmetic for comparisons before rounding. [Section 21](#sec-shared) adds a common signer to the primary paths.

<a name="sec-response"></a>

## 20 Which probabilities transfer across protocols?

A DNSSEC response may fail when two conditions coincide. A QUIC flight may need both of its conditions to coincide. In TLS, either of two exact matches can work. The same input frequencies can therefore imply opposite responses to dependence. We use the protocol checks of [Section A](#sec-protocols), with a separate sample space for each experiment.

<a name="sec-binary"></a>

### 20.1 One calculation for any two binary inputs

Let $X,Y$ be binary features of two outcomes with known marginal laws. Write $r=\Pr[X=1]$, $s=\Pr[Y=1]$, $u=\Pr[X=Y=1]$ and let $v_{ij}$ be the pass bit for inputs $i,j$. The following calculation applies when these two features determine the verdict.

<a name="thm-response"></a>

**Theorem 22. Pass rate and dependence**

For any of the 16 truth tables the pass probability equals

<a name="eq-response"></a>

$$
v_{00}+(v_{10}-v_{00})r+(v_{01}-v_{00})s+ (v_{11}-v_{10}-v_{01}+v_{00})u .\tag{31}
$$

Independence gives $u=rs$. The endpoints of the attainable interval are the smaller and larger values at $u=\max(0,r+s-1)$ and $u=\min(r,s)$. Every intermediate rational value is attainable, preserving both original laws.

**Proof sketch**

Weight the four bits in order $00,01,10,11$ by $1-r-s+u,s-u,r-u,u$. Apply the cell construction of [Theorem 17](#thm-coupling) and take the image of the resulting interval under the affine function [(31)](#eq-response). Its slope can be negative or zero.

<a name="tab-response"></a>

**Table 13.** Inputs set to one. Each verdict tests only the indicated operation. Bits are ordered $00,01,10,11$.

| Check | $X=1$ | $Y=1$ | Bits | Pass rate |
| --- | --- | --- | ---: | --- |
| DNSSEC delivery | Key overlap | Low TCP cap | 1110 | $1-u$ |
| TLS 1.3 agreement | Server SHA2 | Client SHA2 | 1001 | $1-r-s+2u$ |
| QUIC flight | Two shares | ML-DSA-44 | 0001 | $u$ |
| IKEv2 layout | Both can fragment | ML-KEM-512 | 0111 | $r+s-u$ |
| SSH selection | Larger INIT | Larger REPLY | 1111 | $1$ |
| SSH reserve | Larger INIT | Larger REPLY | 0001 | $u$ |

<a name="fig-response"></a>

![At input rates of 80% and 75%, the six ranges are 25–45% for DNSSEC, 55–95% for TLS, 55–75% for QUIC, 80–100% for IKEv2, 100% for SSH selection and 55–75% for SSH reserve.](assets/en/response.png)

**Figure 17.** Synthetic inputs with $r=0.80$, $s=0.75$. The dot marks independence at $u=0.60$. The lines allow $u$ from 0.55 to 0.75. The rows have different success conditions and cannot rank protocols.

<a name="sec-bits"></a>

### 20.2 How the checks produce the pass bits

**DNSSEC.** The child DNSKEY response occupies 10,746 bytes during ML-DSA-44 to ML-DSA-65 overlap and 7,595 afterwards. Both exceed 1,232 bytes over UDP. A complete retry fits a 12,288-byte TCP payload cap. At 8,192 bytes only the later response fits. This tests delivery of the full reply.

**TLS 1.3.** The server uses SLH-DSA-SHA2-128s or SLH-DSA-SHAKE-128s. The client lists one of them with no separate certificate list. There is no intermediate. In both cases the two authentication messages require $8214+7864=16078$ bytes within a 16,384-byte reservation. A larger reservation cannot repair a scheme mismatch [[30](#ref-30)].

**QUIC.** The server selects X25519MLKEM768. An extra SecP256r1MLKEM768 share increases the ClientHello from 1,506 to 2,759 bytes [[31](#ref-31)]. Crediting all client Initial datagrams gives a pre-validation limit of 7,650 or 11,700 bytes [[32](#ref-32), §8.1]. The response needs 8,476 bytes with ML-DSA-44 or 14,426 with ML-DSA-87. No other client flight intervenes. The test excludes the cost of the extra client traffic.

**IKEv2.** After Curve25519, one additional ML-KEM-512 exchange fits six datagrams across the three exchanges, including 256-byte authentication bodies. With ML-KEM-768 the intermediate request needs 1,249 bytes against 1,232 available. It splits only with bilateral fragmentation, giving seven datagrams [[33](#ref-33), [34](#ref-34)].

**SSH.** INIT and REPLY payload limits are 1,195 or 1,221 and 4,966 or 5,015 bytes respectively. The sntrup hybrid fits even the smaller limits. To retain a method after removal of either KEM family the ML-KEM hybrid must also fit. Both larger limits are necessary.

<a name="sec-compose"></a>

### 20.3 Combining separate probes

Suppose check $i$ has an attainable interval $[L_i,U_i]$. If local laws can be chosen separately and their joint dependence is unrestricted, the exact interval for all checks is

<a name="eq-compose"></a>

$$
\left[\max\left(0,1-\sum_i(1-L_i)\right), \min_i U_i\right].\tag{32}
$$

For any proposed $a$ inside it, choose local rates $\max(L_i,a)$. If any rate increases, that check alone has failure probability $1-a$. Otherwise the original lower bound applies. In either case [Theorem 20](#thm-services) yields $a$.

For separate DNSSEC and TLS probes, full independence gives $0.40\times0.65=0.26$. Keeping independence only within each probe gives 5–40%. Dropping both assumptions gives 0–45%. Both probes run even if one fails. A TLS connection attempted only after DNS succeeds would need a different law.

[`paper/ProtocolLaws.lean`](ProtocolLaws.lean) links the verdicts to [`paper/Response.lean`](Response.lean). [`paper/ServiceEvents.lean`](ServiceEvents.lean) proves the composition. [`responses.csv`](data/responses.csv) reports feasibility under the stated profiles. Neither attack probabilities nor end-to-end security follow from these rates.

<a name="sec-shared"></a>

## 21 What if every check shares one input?

A zone publishes one DNSKEY set for many resolvers. A transit AS signs routes for many customers. Sampling the zone or the signer afresh for each check preserves every single-check probability but can change the chance that all checks pass. We compare the two experiments while preserving the full input law of each check.

<a name="sec-conditional"></a>

### 21.1 Conditioning on the shared state

Let $d\ge1$ checks see a common state $X$ with finite law $\rho$. For every $i$ fix the joint law of $(X,Y_i)$, with the same marginal $\rho$ on $X$. Write $p_i(x)$ for the probability that $T_i(x,Y_i)$ passes given $X=x$. Values at zero-mass states do not affect the result. Conditioning on the state of a component is standard in network reliability [[35](#ref-35), Eq. (2)]. We apply that decomposition to fixed path lists and protocol checks.

<a name="thm-shared"></a>

**Theorem 23. All checks with fixed pair laws**

Allow arbitrary dependence among the local states given $X$. The attainable rational probabilities of all checks passing form the interval

<a name="eq-shared"></a>

$$
\left[ \sum_x\rho(x)\max\left(0,1-\sum_i(1-p_i(x))\right), \ \sum_x\rho(x)\min_i p_i(x) \right].\tag{33}
$$

If the $Y_i$ are conditionally independent given $X$, the probability is $\sum _x\rho(x)\prod_i p_i(x)$. Drawing all pairs independently would give $\prod_i\sum _x\rho(x)p_i(x)$.

**Proof sketch**

Condition any admissible joint law on each positive-mass state. The pair constraints fix every conditional marginal. Apply [Theorem 20](#thm-services) at that state and average. Conversely, choose conditional endpoint laws and weight them by $\rho(x)$. Every pair retains its full distribution. Interpolating with the same rational weight in every state attains any intermediate rational value.

If $p_i(x)=p(x)$ for all $i$, the same averaging argument applies to both endpoints of [(30)](#eq-share-range). Under conditional independence, convexity gives $\mathbb{E}[p(X)^d]\ge(\mathbb{E}[p(X)])^d$. In Lean we prove this power inequality by induction using the nonnegative covariance of $p$ and $p^k$.

<a name="fig-shared"></a>

![Each DNSKEY reply fits with probability 40%. All ten fit with probability about 0.0105% for separate zone draws or about 20% with a common state and independent TCP caps.](assets/en/shared.png)

**Figure 18.** Three checks with separate or shared inputs. The DNSSEC curves vary the resolver count. Each resolver receives a complete response with probability 40%. The solid curve shares the rollover state and draws the TCP caps independently.

<a name="sec-fanout"></a>

### 21.2 A common zone and a common server

In [Figure 18](#fig-shared) the zone uses both keys with probability 0.80. Each resolver has the smaller TCP cap with probability 0.75, independently of the zone state. After rollover all responses fit. During overlap only one quarter fit. With independent caps, ten resolvers all succeed with probability $0.2+0.8(0.25)^{10}$, about 20%. Independent zone draws would give $0.4^{10}$, about 0.0105%. Even with arbitrary dependence between caps given the zone state, the probability stays between 20% and 40% for every $d\ge2$.

<a name="tab-shared"></a>

**Table 14.** All ten checks passing, in percent. Each row uses the inputs in [Table 13](#tab-response). Within each pair, $X$ and $Y_i$ are independent with rates 80% and 75%. The first column of numbers redraws each pair. The last three share $X$ and use conditional independence or the bounds in [(33)](#eq-shared).

| Check | Separate | Conditional | Minimum | Maximum |
| --- | --- | --- | ---: | ---: |
| DNSSEC | 0.010486 | 20.000076 | 20 | 40 |
| TLS 1.3 | 1.346274 | 4.505100 | 0 | 65 |
| QUIC | 0.604662 | 4.505081 | 0 | 60 |
| IKEv2 | 59.873694 | 81.126270 | 80 | 95 |
| SSH selection | 100 | 100 | 100 | 100 |
| SSH reserve | 0.604662 | 4.505081 | 0 | 60 |

The equality of conditional rates matters. Give one TLS client only the SHAKE profile and another only the SHA2 profile from [Section 20.2](#sec-bits). Each server draw selects SHA2 with probability 0.80. Independent draws let both clients agree with probability $0.2\times0.8=0.16$. A server fixed to a single shared draw cannot agree with both. Each client's own agreement probability is unchanged.

<a name="sec-transit"></a>

### 21.3 A million ASes with one transit signer in common

Add the same transit signer to the primary path $\lbrace 3,4\rbrace$ in each service of [Section 19](#sec-services). The internal label 0 identifies this signer across path lists. It never enters a BGP message as AS number 0 [[36](#ref-36)]. Keep the other three paths and every local outage law. The shared signer is active with probability 0.99, independently of each individual service's local outages. When it is down, the first demand requires $\lbrace 1,600,2\rbrace$. Loss of any one of these three now prevents service. The local rates are $49992/50000$ when down and $49995/50000$ when up.

With 111,111 services this gives 1,000,000 signers and 222,222 demands. Every signer can change the global verdict. The largest service count meeting 99.75% falls from 25 to 24, both under conditional independence and for a guarantee over all admissible laws. At 25, the respective probabilities are about 99.748804% and exactly 99.7485%. Adding a required signer changes the local test itself. The convexity comparison keeps that test fixed.

At 111,111 services, conditional independence gives an all-service probability of about 0.001479%. For a 99.9% share, the same allowance of 111 failures as before gives a sharp lower bound of $72015881/80000000$, or 90.01985125%. The upper bound is 100%. Both bounds preserve every service's joint distribution with the common signer.

[`paper/Transit.lean`](Transit.lean) identifies the common signer across the path lists. [`paper/SharedLaw.lean`](SharedLaw.lean) and [`paper/SharedBounds.lean`](SharedBounds.lean) prove the decomposition and bounds. [`paper/SharedChecks.lean`](SharedChecks.lean) instantiates them for the checks in [`shared.csv`](data/shared.csv).

<a name="sec-discussion"></a>

## 22 Interpretation and limits

<a name="sub-22-1"></a>

### 22.1 Relation to secure routing and consistent updates

Lychev et al. [[37](#ref-37)] showed how the ranking of security relative to other route preferences affects partial deployment. Our guarantee concerns a receiver that filters before it ranks. This makes the identity of the enforcing receivers central. A receiver outside the protected set can prefer a classical route even when every sender has installed a PQ implementation. Chen et al. [[38](#ref-38)] used a logic for distributed programs to verify properties of Secure BGP. Our proof obligation starts at an experimental BGPsec byte representation and separates current admission from historical authorization.

Reitblatt et al. [[39](#ref-39)] formalized per-packet and per-flow consistency. Chameleon [[40](#ref-40)] addresses transient routing states during BGP reconfiguration. We fix the route menu and allow only one change at each site. This restriction reduces delivery to pairwise inequalities. SCC contraction and minimum hitting sets are standard mathematical tools. The substantive modeling step is to derive the constraints from the admissible messages and to distinguish which choices an operator controls. An extra 344 bytes makes neighboring changes inseparable under one contract. Under another, the same excess imposes a direction and a waiting time.

<a name="sub-22-2"></a>

### 22.2 When a short pause is acceptable

A separate variant allows the sender to choose a format or to defer a scheduled send. Let the receiver start using its new rule at some tick $T\in[l,u]$ and the delay range over $[a,b]$, with all integer combinations possible. A send at $s$ can reach the old state if $s+a\lt u$, and the new state if $s+b\ge l$. The ambiguous ticks are therefore

<a name="eq-band"></a>

$$
J_0=[\max(0,l-b), \max(0,u-a))\cap\mathbb N.\tag{34}
$$

Assume the two single messages each work only on their own side and no dual message fits. For scheduled ticks $S_0$ with one send each, exactly $\lvert S_0\cap J_0\rvert$ deferrals are necessary and sufficient. With $T\in[10,13]$ and delays in $[1,4]$, this means ticks 6 through 11. This quantity counts deferred sends. Service interruption depends on buffering, replay and route selection.

<a name="sub-22-3"></a>

### 22.3 Threats to validity

An authorized export can be stale. Provenance says nothing about the actual forwarding path, policy compliance by other ASes or global convergence. A candidate on each fixed demand need not remain available if choices on one feed change another. Temporary configurations, reversals and adaptive routing require additional states. Synthetic graph counts assign no likelihood to any topology. The two families in [Section 14](#sec-case) and the pair losses are planning assumptions. Within a rollout group, uniform order is an assumption. Prioritizing particular high-traffic ASes within the group would require different pattern weights. Byte budgets omit signing throughput, verification cost and queueing. Measurements of mixed PQ authentication chains in TLS illustrate the importance of these effects [[41](#ref-41)].

<a name="sec-conclusion"></a>

## 23 Conclusion

For the same eight-segment feed, changing the extra overhead from 1,656 to 1,657 bytes removes the option to carry both signature blocks. With immediate delivery and atomic batches, requiring the classical block before cutover then forces the whole line to change together. Accepting PQ early permits a serial plan, with a gap for old messages in flight. In a network with cycles, knowing which senders can supply both blocks can determine whether any serial plan exists.

A rollout assessment therefore needs the identities of enforcing receivers, the signers on each candidate and the two mixed-state outcomes on each required feed. A probability target also needs a model of how signers join and fail. Priority can outperform alternation for substitutes and lose to it for complements. A target on every service can also fail even when the mean coverage stays high. Provenance applies where receivers require PQ and the trust and signing premises hold.

<a name="sec-protocols"></a>

## Appendix A What changes across five other protocols

The following examples isolate protocol-specific conditions for delivery or agreement. Each uses a separate synthetic input. The BGPsec provenance theorem applies only to the routing model.

<a name="sub-a-1"></a>

### A.1 DNSSEC key rollover

For an uncached lookup from a trust anchor through two delegations, the example checks two DS and two DNSKEY responses before the final A response [[42](#ref-42), [43](#ref-43)]. During rollover, the child adds a new key-signing key to its existing key set. Both the old and new keys sign that set. Keeping the classical material, the resulting sizes are as follows.

<a name="tab-dns"></a>

**Table 15.** Child DNSKEY response lengths in bytes, before, during and after key rollover.

| Change | Before | Overlap | After | Limit |
| --- | ---: | ---: | ---: | --- |
| ML-DSA-44 to ML-DSA-65 | 5,426 | 10,746 | 7,595 | 8,192 (local) |
| SLH-DSA-192f to a new key | 36,142 | 71,913 | 36,142 | 65,535 (framing) |

Raising the local cap can help the first row. In the second, two signatures alone occupy 71,328 bytes, exceeding the two-byte length field for a DNS message over TCP [[44](#ref-44), §4.2.2]. We assume a single response, excluding extensions such as on-demand splitting [[45](#ref-45)]. The calculation omits DS rollover timing and cache lifetimes.

<a name="sub-a-2"></a>

### A.2 TLS 1.3 authentication and resumption

Use ML-DSA-44 for the trust anchor, 65 for the intermediate and 87 for the server. With 256 other bytes per signed certificate body and empty per-certificate TLS extensions, `Certificate` and `CertificateVerify` require 10,925 and 4,635 bytes. With no separate certificate algorithm list, allowing only the server scheme excludes both issuer signatures [[30](#ref-30), §4.3.3].

For $N$ linked original and resumption attempts including failures, count original hybrid exchanges $m$, original PQ authentication of the chain and server $n$, and fresh hybrid exchanges on resumption $r$ [[30](#ref-30), §2.2]. The number $z$ of pairs meeting all three conditions attains every integer in the interval

<a name="eq-tls"></a>

$$
\max(0,m+n+r-2N)\le z\le\min(m,n,r).\tag{35}
$$

With $(N,m,n,r)=(100,80,75,90)$ the joint count can range from 45 to 75.

<a name="sub-a-3"></a>

### A.3 QUIC before address validation

For a server flight of $Y$ bytes and $R$ bytes received on that path, the triple amplification limit gives a further receive requirement $\Delta_R=\max(0,\lceil Y/3\rceil-R)$ in UDP payload bytes [[32](#ref-32), §8.1]. Take X25519MLKEM768 [[31](#ref-31), [46](#ref-46)], ML-DSA-44 authentication without an intermediate, and $Y=8{,}476$. Fill client datagrams in order, with 64 bytes of overhead each and sizes between 1,200 and 1,350 bytes.

<a name="fig-quic"></a>

![ClientHello sizes of 1,506, 2,422, 2,572 and 2,573 bytes yield received totals of 2,550, 2,550, 2,700 and 3,900 bytes.](assets/en/quic.png)

**Figure 19.** At 1,506 bytes the deficit is 276 received bytes. Padding absorbs the first 916 additional ClientHello bytes. Only the third datagram, at an increase of 1,067 bytes, reaches the required total.

The gap in [Figure 19](#fig-quic) depends on framing. Two full datagrams carry only 2,700 bytes. The first byte beyond $2(1{,}350-64)$ of TLS data adds a padded third datagram. The test answers whether the server has enough credit to send the specified response. For deployment measurements and latency experiments see Nawrocki et al. [[47](#ref-47)] and the preprint by Tolokoum et al. [[48](#ref-48)].

<a name="sub-a-4"></a>

### A.4 IKEv2 intermediate exchange and authentication

After Curve25519 in the initial exchange, add ML-KEM-768 in an encrypted intermediate exchange [[33](#ref-33), [34](#ref-34)]. From an IPv6 budget of 1,280 bytes subtract 40 and 8 bytes for IPv6 and UDP, assuming no other overhead. The request needs 1,249 bytes and the response 1,153. With a 1,232-byte limit, only the request needs fragmentation. Both sides must advertise the capability [[49](#ref-49)]. If only one does and the alternatives are that extra exchange or none, requiring the extra PQ exchange leaves no admissible option. The initial unencrypted exchange cannot use this mechanism.

Let $L$ be the directional IKE budget, $M$ the reassembly bound and $p$ the permitted fragment count, zero without bilateral support. Our encrypted format uses 57 bytes of overhead unfragmented or 61 per fragment. A positive body of length $x$ fits iff, writing $[y]_+=\max(0,y)$,

<a name="eq-ike"></a>

$$
x\le\min\lbrace M,\max([L-57]_+,p[L-61]_+)\rbrace .\tag{36}
$$

When fragmentation is necessary and possible, the minimum count is $\lceil x/(L-61)\rceil$. For $L=1{,}232$, $M=32{,}768$ and $p=16$, the largest count per message and the overall total impose separate constraints.

<a name="tab-ike"></a>

**Table 16.** Datagrams across three exchanges with ML-KEM-768 fixed. Both authentication bodies contain 256 base bytes plus the indicated signature. The maximum includes the intermediate exchange.

| Added signature | Body (B) | Each authentication | Maximum | Total |
| --- | ---: | ---: | ---: | ---: |
| None | 256 | 1 | 2 | 7 |
| ML-DSA-44 | 2,676 | 3 | 3 | 11 |
| ML-DSA-65 | 3,565 | 4 | 4 | 13 |
| ML-DSA-87 | 4,883 | 5 | 5 | 15 |

With the base body, replacing the extra exchange gives totals of 6, 7 and 8 for ML-KEM-512, 768 and 1024. Draft sizes for HQC-1, 3 and 5 give hypothetical totals of 10, 16 and 24 [[50](#ref-50)].

<a name="sub-a-5"></a>

### A.5 SSH reserves in two directions

SSH selects from mutually supported algorithms in client preference order [[51](#ref-51), §7.1]. Consider the sntrup761 and ML-KEM-768 hybrids with X25519 [[52](#ref-52), [53](#ref-53)], the draft `ssh-mldsa44-ed25519` host signature [[54](#ref-54)] and no host certificate. Count payloads including field lengths but excluding packet headers, padding and tags.

<a name="tab-ssh"></a>

**Table 17.** Minimum directional payload budgets in bytes for the two SSH alternatives.

| Requirement | Client INIT | Server REPLY |
| --- | ---: | ---: |
| Choose one available exchange | 1,195 | 4,966 |
| Retain a choice after either family is withdrawn | 1,221 | 5,015 |
| Additional reserve | 26 | 49 |

Apply local budgets before advertising the lists. After negotiation, a one-byte excess gives no authority to substitute another exchange. These budgets are distinct from the SSH receive limits [[51](#ref-51), §6.1].

<a name="sec-artifact"></a>

## Appendix B Artifact and proof index

<a name="sub-b-1"></a>

### B.1 What to inspect

[Table 18](#tab-proofs) links to research code at revision [`e24878883f8525975f63c243c325f64f5c23b2d4`](https://github.com/quantumshiro/pqc-network-proofs/tree/e24878883f8525975f63c243c325f64f5c23b2d4) of [PQC Network Proofs](https://github.com/quantumshiro/pqc-network-proofs). In [`paper/Checks.lean`](Checks.lean), `atomic` and `partialVisibility` specialize [Corollary 6](#thm-phase), and `coordinated` and `arbitrary` establish [Theorem 15](#thm-mixed). In [`paper/Policy.lean`](Policy.lean), `delivery_eq` gives the alternative feed semantics and `eight_iff` proves [Theorem 7](#thm-deadline). In [`paper/Windows.lean`](Windows.lean), see `order_iff` for [Theorem 8](#thm-windows), `schedule_iff` for feasibility and `optimal_iff` for earliest completion. See [`paper/Bridge.lean`](Bridge.lean) for [Theorem 12](#thm-bridge) and [(14)](#eq-bridge), and [`paper/Provision.lean`](Provision.lean) for [Theorem 13](#thm-provision). In [`paper/Comparisons.lean`](Comparisons.lean), `share_eq_tail` and `flexible_iff_directedFT` establish the two correspondences in [Section 16](#sec-comparisons).

<a name="tab-proofs"></a>

**Table 18.** Selected declarations in Lean. Each link points to the source line. We omit namespace prefixes.

| Claim or application | Declarations |
| --- | --- |
| [Theorem 1](#thm-receive) and traces | [`receive_safe`](https://github.com/quantumshiro/pqc-network-proofs/blob/e24878883f8525975f63c243c325f64f5c23b2d4/NetworkPQC/BGP/Algorithms/Verifier.lean#L81), [`migration_from_packets`](https://github.com/quantumshiro/pqc-network-proofs/blob/e24878883f8525975f63c243c325f64f5c23b2d4/NetworkPQC/BGP/MainResult.lean#L71) |
| Risk bound [(20)](#eq-risk) | [`network_bound`](https://github.com/quantumshiro/pqc-network-proofs/blob/e24878883f8525975f63c243c325f64f5c23b2d4/NetworkPQC/BGP/TraceRisk.lean#L102) |
| Target coverage | [`targeted_security_iff`](https://github.com/quantumshiro/pqc-network-proofs/blob/e24878883f8525975f63c243c325f64f5c23b2d4/NetworkPQC/Threshold/Adoption.lean#L147), [`arbitrary_security_iff`](https://github.com/quantumshiro/pqc-network-proofs/blob/e24878883f8525975f63c243c325f64f5c23b2d4/NetworkPQC/Threshold/Adoption.lean#L158) |
| [Theorem 2](#thm-cut) and missing counts | [`arbitrary_iff`](https://github.com/quantumshiro/pqc-network-proofs/blob/e24878883f8525975f63c243c325f64f5c23b2d4/NetworkPQC/BGP/Adoption.lean#L97), [`three_arbitrary_iff`](https://github.com/quantumshiro/pqc-network-proofs/blob/e24878883f8525975f63c243c325f64f5c23b2d4/NetworkPQC/Threshold/Marginals.lean#L47) |
| [Theorem 3](#thm-known) and chosen additions | [`guaranteed_iff`](https://github.com/quantumshiro/pqc-network-proofs/blob/e24878883f8525975f63c243c325f64f5c23b2d4/NetworkPQC/Threshold/KnownSigners.lean#L90), [`minimumExtra_spec`](https://github.com/quantumshiro/pqc-network-proofs/blob/e24878883f8525975f63c243c325f64f5c23b2d4/NetworkPQC/Threshold/KnownSigners.lean#L332), [`minimumChosen_iff`](https://github.com/quantumshiro/pqc-network-proofs/blob/e24878883f8525975f63c243c325f64f5c23b2d4/NetworkPQC/Threshold/KnownSigners.lean#L409) |
| Counts in [Figure 3](#fig-known) | [`countPassing_eq`](https://github.com/quantumshiro/pqc-network-proofs/blob/e24878883f8525975f63c243c325f64f5c23b2d4/NetworkPQC/Threshold/Completions.lean#L181), [`full_iff`](https://github.com/quantumshiro/pqc-network-proofs/blob/e24878883f8525975f63c243c325f64f5c23b2d4/NetworkPQC/Threshold/Completions.lean#L216), [`figure_counts`](https://github.com/quantumshiro/pqc-network-proofs/blob/e24878883f8525975f63c243c325f64f5c23b2d4/NetworkPQC/Threshold/Completions.lean#L239) |
| [Theorem 4](#thm-shares) and target shares | [`share_mono`](https://github.com/quantumshiro/pqc-network-proofs/blob/e24878883f8525975f63c243c325f64f5c23b2d4/NetworkPQC/Threshold/Completions.lean#L278), [`minimumForShare_spec`](https://github.com/quantumshiro/pqc-network-proofs/blob/e24878883f8525975f63c243c325f64f5c23b2d4/NetworkPQC/Threshold/Completions.lean#L337), [`whole_share_iff`](https://github.com/quantumshiro/pqc-network-proofs/blob/e24878883f8525975f63c243c325f64f5c23b2d4/NetworkPQC/Threshold/Completions.lean#L378) |
| [Theorem 5](#thm-scc) | [`atomic_minimum`](https://github.com/quantumshiro/pqc-network-proofs/blob/e24878883f8525975f63c243c325f64f5c23b2d4/NetworkPQC/Migration/Schedule.lean#L156), [`interleaved_minimum`](https://github.com/quantumshiro/pqc-network-proofs/blob/e24878883f8525975f63c243c325f64f5c23b2d4/NetworkPQC/Migration/Schedule.lean#L167) |
| Delay [(7)](#eq-delay) and deferrals [(34)](#eq-band) | [`inFlight_minimum`](https://github.com/quantumshiro/pqc-network-proofs/blob/e24878883f8525975f63c243c325f64f5c23b2d4/NetworkPQC/Migration/Transit.lean#L158), [`mem_band`](https://github.com/quantumshiro/pqc-network-proofs/blob/e24878883f8525975f63c243c325f64f5c23b2d4/NetworkPQC/Migration/Guard.lean#L60), [`hold_budget_iff`](https://github.com/quantumshiro/pqc-network-proofs/blob/e24878883f8525975f63c243c325f64f5c23b2d4/NetworkPQC/BGP/Guard.lean#L124) |
| Ready feeds | [`reaches_iff`](https://github.com/quantumshiro/pqc-network-proofs/blob/e24878883f8525975f63c243c325f64f5c23b2d4/NetworkPQC/BGP/Waves.lean#L70), [`classical_entry`](https://github.com/quantumshiro/pqc-network-proofs/blob/e24878883f8525975f63c243c325f64f5c23b2d4/NetworkPQC/BGP/Algorithms/Verifier.lean#L98) |
| Lengths [(8)](#eq-wire) and the line | [`paired_bytes`](https://github.com/quantumshiro/pqc-network-proofs/blob/e24878883f8525975f63c243c325f64f5c23b2d4/NetworkPQC/BGP/Algorithms/Cost.lean#L59), [`work_iff`](https://github.com/quantumshiro/pqc-network-proofs/blob/e24878883f8525975f63c243c325f64f5c23b2d4/NetworkPQC/BGP/Algorithms/Line.lean#L113), [`partial_iff`](https://github.com/quantumshiro/pqc-network-proofs/blob/e24878883f8525975f63c243c325f64f5c23b2d4/NetworkPQC/BGP/Algorithms/Line.lean#L106) |
| [Theorem 14](#thm-common) | [`realize`](https://github.com/quantumshiro/pqc-network-proofs/blob/e24878883f8525975f63c243c325f64f5c23b2d4/NetworkPQC/PQC/Common.lean#L74), [`attainable_iff`](https://github.com/quantumshiro/pqc-network-proofs/blob/e24878883f8525975f63c243c325f64f5c23b2d4/NetworkPQC/PQC/Common.lean#L113) |
| Family withdrawal | [`planned_groups_iff`](https://github.com/quantumshiro/pqc-network-proofs/blob/e24878883f8525975f63c243c325f64f5c23b2d4/NetworkPQC/PQC/Diversity.lean#L55), [`guaranteed_groups_iff`](https://github.com/quantumshiro/pqc-network-proofs/blob/e24878883f8525975f63c243c325f64f5c23b2d4/NetworkPQC/PQC/Diversity.lean#L83) |
| Quotas [(19)](#eq-minimum) and paths | [`quota_iff`](https://github.com/quantumshiro/pqc-network-proofs/blob/e24878883f8525975f63c243c325f64f5c23b2d4/NetworkPQC/PQC/Requirements.lean#L29), [`supported_iff`](https://github.com/quantumshiro/pqc-network-proofs/blob/e24878883f8525975f63c243c325f64f5c23b2d4/NetworkPQC/BGP/Algorithms/Service.lean#L72), [`guaranteed_iff`](https://github.com/quantumshiro/pqc-network-proofs/blob/e24878883f8525975f63c243c325f64f5c23b2d4/NetworkPQC/BGP/Algorithms/Service.lean#L97) |
| DNSSEC rollover | [`mixed_overlap`](https://github.com/quantumshiro/pqc-network-proofs/blob/e24878883f8525975f63c243c325f64f5c23b2d4/NetworkPQC/DNSSEC/Algorithms/Main.lean#L81), [`overlap_impossible`](https://github.com/quantumshiro/pqc-network-proofs/blob/e24878883f8525975f63c243c325f64f5c23b2d4/NetworkPQC/DNSSEC/Algorithms/Wire.lean#L179) |
| TLS authentication | [`mixed_chain`](https://github.com/quantumshiro/pqc-network-proofs/blob/e24878883f8525975f63c243c325f64f5c23b2d4/NetworkPQC/TLS/Algorithms/Main.lean#L65), [`attainable_iff`](https://github.com/quantumshiro/pqc-network-proofs/blob/e24878883f8525975f63c243c325f64f5c23b2d4/NetworkPQC/TLS/Resumption/Cohort.lean#L114), [`hundred`](https://github.com/quantumshiro/pqc-network-proofs/blob/e24878883f8525975f63c243c325f64f5c23b2d4/NetworkPQC/TLS/Resumption/Main.lean#L102) |
| QUIC padding | [`extra_client_iff`](https://github.com/quantumshiro/pqc-network-proofs/blob/e24878883f8525975f63c243c325f64f5c23b2d4/NetworkPQC/QUIC/Algorithms/Flight.lean#L78), [`padding_threshold`](https://github.com/quantumshiro/pqc-network-proofs/blob/e24878883f8525975f63c243c325f64f5c23b2d4/NetworkPQC/QUIC/Algorithms/Main.lean#L68) |
| IKEv2 fragmentation | [`fits_iff`](https://github.com/quantumshiro/pqc-network-proofs/blob/e24878883f8525975f63c243c325f64f5c23b2d4/NetworkPQC/IKEv2/Algorithms/Fragmentation.lean#L147), [`budgets_iff`](https://github.com/quantumshiro/pqc-network-proofs/blob/e24878883f8525975f63c243c325f64f5c23b2d4/NetworkPQC/IKEv2/Algorithms/Comparison.lean#L124), [`partial_rollout`](https://github.com/quantumshiro/pqc-network-proofs/blob/e24878883f8525975f63c243c325f64f5c23b2d4/NetworkPQC/IKEv2/Algorithms/Main.lean#L66) |
| SSH reserves | [`reserve_iff`](https://github.com/quantumshiro/pqc-network-proofs/blob/e24878883f8525975f63c243c325f64f5c23b2d4/NetworkPQC/SSH/Algorithms/Threshold.lean#L76), [`exact_reserve`](https://github.com/quantumshiro/pqc-network-proofs/blob/e24878883f8525975f63c243c325f64f5c23b2d4/NetworkPQC/SSH/Algorithms/Main.lean#L48) |

<a name="sub-b-2"></a>

### B.2 Reproduction

Use Elan, Git, Python 3 and OpenSSL with the tested ML-DSA and SLH-DSA profiles. The project pins Lean and library revisions in `lean-toolchain` and `lake-manifest.json`. From the repository root run the following commands.

```sh
lake exe cache get
python3 scripts/check.py --interop
python3 scripts/emit_slh.py --native --all
make -C paper reproduce
lake env lean --run Tools/Waves.lean --compare examples/algorithms.json
make -C paper check
```

See `paper/data/` for graph results in [`rollouts.csv`](data/rollouts.csv), [`deadlines.csv`](data/deadlines.csv) and [`provisioning.csv`](data/provisioning.csv). Building the paper requires LuaLaTeX, Biber, latexmk and Poppler. See [`examples/`](https://github.com/quantumshiro/pqc-network-proofs/tree/e24878883f8525975f63c243c325f64f5c23b2d4/examples) for the comparison inputs and [`docs/reproduction.md`](https://github.com/quantumshiro/pqc-network-proofs/blob/e24878883f8525975f63c243c325f64f5c23b2d4/docs/reproduction.md) for dependency and test details.

**Data and ethics.**

All workloads are synthetic. No messages were sent to live routing peers and no personal traffic traces were collected.

**Disclosure.**

OpenAI Codex assisted with drafting, figures, proofs and reproducibility checks. Authorship, affiliations, contributions, funding and competing interests await confirmation by the authors.

<a name="references"></a>

## References

<a name="ref-1"></a>

**[1]** M. Lepinski and K. Sriram (eds.). [BGPsec Protocol Specification](https://doi.org/10.17487/RFC8205). RFC 8205, 2017. [DOI 10.17487/RFC8205](https://doi.org/10.17487/RFC8205)

<a name="ref-2"></a>

**[2]** Marco Pioppini, Yi-Min Lin, Jonghoon Kwon and Adrian Perrig. [Routing Security in the Post-Quantum Future](https://netsec.ethz.ch/publications/papers/2026_hotnets_routing.pdf). ACM HotNets, 2026. [DOI 10.1145/3847290.3859936](https://doi.org/10.1145/3847290.3859936)

<a name="ref-3"></a>

**[3]** M. Lepinski and S. Kent. [An Infrastructure to Support Secure Internet Routing](https://doi.org/10.17487/RFC6480). RFC 6480, 2012. [DOI 10.17487/RFC6480](https://doi.org/10.17487/RFC6480)

<a name="ref-4"></a>

**[4]** J. Snijders, B. Maddison, M. Lepinski, D. Kong and S. Kent. [A Profile for Route Origin Authorizations (ROAs)](https://doi.org/10.17487/RFC9582). RFC 9582, 2024. [DOI 10.17487/RFC9582](https://doi.org/10.17487/RFC9582)

<a name="ref-5"></a>

**[5]** M. Reynolds, S. Turner and S. Kent. [A Profile for BGPsec Router Certificates, Certificate Revocation Lists, and Certification Requests](https://doi.org/10.17487/RFC8209). RFC 8209, 2017. [DOI 10.17487/RFC8209](https://doi.org/10.17487/RFC8209)

<a name="ref-6"></a>

**[6]** R. Gagliano, S. Kent and S. Turner. [Algorithm Agility Procedure for the Resource Public Key Infrastructure (RPKI)](https://doi.org/10.17487/RFC6916). RFC 6916, 2013. [DOI 10.17487/RFC6916](https://doi.org/10.17487/RFC6916)

<a name="ref-7"></a>

**[7]** T. Yoshikawa. [Post-Quantum Signature Algorithm Profile and Migration Considerations for the Resource Public Key Infrastructure (RPKI)](https://www.ietf.org/archive/id/draft-yoshikawa-sidrops-pqc-rpki-01.html). Internet-Draft, draft-yoshikawa-sidrops-pqc-rpki-01, 2026-07-04.

<a name="ref-8"></a>

**[8]** N. Bindel, B. Hale, D. Connolly and F. Driscoll. [Hybrid Signature Spectrums](https://doi.org/10.17487/RFC9955). RFC 9955, 2026. [DOI 10.17487/RFC9955](https://doi.org/10.17487/RFC9955)

<a name="ref-9"></a>

**[9]** NIST. [Module-Lattice-Based Digital Signature Standard](https://doi.org/10.6028/NIST.FIPS.204). FIPS 204, 2024. [DOI 10.6028/NIST.FIPS.204](https://doi.org/10.6028/NIST.FIPS.204)

<a name="ref-10"></a>

**[10]** NIST. [Stateless Hash-Based Digital Signature Standard](https://doi.org/10.6028/NIST.FIPS.205). FIPS 205, 2024. [DOI 10.6028/NIST.FIPS.205](https://doi.org/10.6028/NIST.FIPS.205)

<a name="ref-11"></a>

**[11]** Robert Tarjan. [Depth-First Search and Linear Graph Algorithms](https://doi.org/10.1137/0201010). SIAM Journal on Computing 1(2), 1972, 146–160. [DOI 10.1137/0201010](https://doi.org/10.1137/0201010)

<a name="ref-12"></a>

**[12]** R. Bush, K. Patel and D. Ward. [Extended Message Support for BGP](https://doi.org/10.17487/RFC8654). RFC 8654, 2019. [DOI 10.17487/RFC8654](https://doi.org/10.17487/RFC8654)

<a name="ref-13"></a>

**[13]** M. Prorock, O. Steele and H. Tschofenig. [FN-DSA for JOSE and COSE](https://datatracker.ietf.org/doc/html/draft-ietf-cose-falcon-07). Internet-Draft, draft-ietf-cose-falcon-07, 2026-12-11.

<a name="ref-14"></a>

**[14]** Rina Dechter, Itay Meiri and Judea Pearl. [Temporal constraint networks](https://doi.org/10.1016/0004-3702%2891%2990006-6). Artificial Intelligence 49(1–3), 1991, 61–95. [DOI 10.1016/0004-3702(91)90006-6](https://doi.org/10.1016/0004-3702%2891%2990006-6)

<a name="ref-15"></a>

**[15]** Christian Artigues. [The Resource-Constrained Project Scheduling Problem](https://www.istegroup.com/wp-content/uploads/2018/01/doc_dtalmanhopmh.pdf). Resource-Constrained Project Scheduling, 2008, 19–35. [DOI 10.1002/9780470611227.ch1](https://doi.org/10.1002/9780470611227.ch1)

<a name="ref-16"></a>

**[16]** Philippe Baptiste, Claude Le Pape and W. P. M. Nuijten. [Satisfiability Tests and Time-Bound Adjustments for Cumulative Scheduling Problems](https://doi.org/10.1023/A:1018995000688). Annals of Operations Research 92, 1999, 305–333. [DOI 10.1023/A:1018995000688](https://doi.org/10.1023/A:1018995000688)

<a name="ref-17"></a>

**[17]** Robert W. Robinson. [Enumeration of Acyclic Digraphs](https://oeis.org/A003024/a003024.pdf). Proceedings of the Second Chapel Hill Conference on Combinatorial Mathematics and its Applications, 1970, 391–399.

<a name="ref-18"></a>

**[18]** Jacques Carlier. [Scheduling jobs with release dates and tails on identical machines to minimize the makespan](https://doi.org/10.1016/0377-2217%2887%2990243-8). European Journal of Operational Research 29(3), 1987, 298–306. [DOI 10.1016/0377-2217(87)90243-8](https://doi.org/10.1016/0377-2217%2887%2990243-8)

<a name="ref-19"></a>

**[19]** Jacques Carlier, Antoine Jouglet and Abderrahim Sahli. [Algorithms to compute the energetic lower bounds of the cumulative scheduling problem](https://doi.org/10.1007/s10479-023-05596-9). Annals of Operations Research 337(2), 2024, 683–713. [DOI 10.1007/s10479-023-05596-9](https://doi.org/10.1007/s10479-023-05596-9)

<a name="ref-20"></a>

**[20]** Daniel Lokshtanov, M. S. Ramanujan and Saket Saurabh. [A Linear Time Parameterized Algorithm for Directed Feedback Vertex Set](https://arxiv.org/abs/1609.04347). arXiv:1609.04347, 2016. [DOI 10.48550/arXiv.1609.04347](https://doi.org/10.48550/arXiv.1609.04347)

<a name="ref-21"></a>

**[21]** Leonardo de Moura and Sebastian Ullrich. [The Lean 4 Theorem Prover and Programming Language](https://doi.org/10.1007/978-3-030-79876-5_37). Automated Deduction (CADE 28), 2021, 625–635. [DOI 10.1007/978-3-030-79876-5_37](https://doi.org/10.1007/978-3-030-79876-5_37)

<a name="ref-22"></a>

**[22]** VCVio contributors. [VCVio: Machine-Checked Cryptographic Proofs in Lean](https://github.com/Verified-zkEVM/VCVio/tree/72d5a06854a24492ca40b65f7c91b65c7023057a). Git revision `72d5a06854a2`.

<a name="ref-23"></a>

**[23]** S. Turner and O. Borchert. [BGPsec Algorithms, Key Formats, and Signature Formats](https://doi.org/10.17487/RFC8608). RFC 8608, 2019. [DOI 10.17487/RFC8608](https://doi.org/10.17487/RFC8608)

<a name="ref-24"></a>

**[24]** Jean-Luc Marichal and Pierre Mathonet. [Computing system signatures through reliability functions](https://arxiv.org/abs/1209.3163). Statistics and Probability Letters 83(3), 2013, 710–717. [DOI 10.1016/j.spl.2012.11.018](https://doi.org/10.1016/j.spl.2012.11.018)

<a name="ref-25"></a>

**[25]** Pranabendu Misra. [On Fault Tolerant Feedback Vertex Set](https://arxiv.org/abs/2009.06063). arXiv:2009.06063, 2020.

<a name="ref-26"></a>

**[26]** Jean-Luc Marichal and Pierre Mathonet. [Extensions of system signatures to dependent lifetimes: Explicit expressions and interpretations](https://arxiv.org/abs/1004.3185). Journal of Multivariate Analysis 102(5), 2011, 931–936. [DOI 10.1016/j.jmva.2011.01.010](https://doi.org/10.1016/j.jmva.2011.01.010)

<a name="ref-27"></a>

**[27]** Roger B. Nelsen. [An Introduction to Copulas](https://doi.org/10.1007/0-387-28678-0). Springer, 2nd ed., 2006. [DOI 10.1007/0-387-28678-0](https://doi.org/10.1007/0-387-28678-0)

<a name="ref-28"></a>

**[28]** Frank P. A. Coolen and Tahani Coolen-Maturi. [Generalizing the Signature to Systems with Multiple Types of Components](https://doi.org/10.1007/978-3-642-30662-4_8). Complex Systems and Dependability, 2013, 115–130. [DOI 10.1007/978-3-642-30662-4_8](https://doi.org/10.1007/978-3-642-30662-4_8)

<a name="ref-29"></a>

**[29]** Divya Padmanabhan and Karthik Natarajan. [Tree Bounds for Sums of Bernoulli Random Variables: A Linear Optimization Approach](https://arxiv.org/abs/1910.06321). arXiv:1910.06321, 2019.

<a name="ref-30"></a>

**[30]** E. Rescorla. [The Transport Layer Security (TLS) Protocol Version 1.3](https://doi.org/10.17487/RFC9846). RFC 9846, 2026. [DOI 10.17487/RFC9846](https://doi.org/10.17487/RFC9846)

<a name="ref-31"></a>

**[31]** K. Kwiatkowski, P. Kampanakis, B. E. Westerbaan and D. Stebila. [Post-Quantum Traditional (PQ/T) Hybrid Key Agreement Mechanisms for TLS 1.3](https://doi.org/10.17487/RFC10024). RFC 10024, 2026. [DOI 10.17487/RFC10024](https://doi.org/10.17487/RFC10024)

<a name="ref-32"></a>

**[32]** J. Iyengar and M. Thomson (eds.). [QUIC: A UDP-Based Multiplexed and Secure Transport](https://doi.org/10.17487/RFC9000). RFC 9000, 2021. [DOI 10.17487/RFC9000](https://doi.org/10.17487/RFC9000)

<a name="ref-33"></a>

**[33]** CJ. Tjhai, M. Tomlinson, G. Bartlett, S. Fluhrer, D. Van Geest, O. Garcia-Morchon and V. Smyslov. [Multiple Key Exchanges in the Internet Key Exchange Protocol Version 2 (IKEv2)](https://doi.org/10.17487/RFC9370). RFC 9370, 2023. [DOI 10.17487/RFC9370](https://doi.org/10.17487/RFC9370)

<a name="ref-34"></a>

**[34]** P. Kampanakis. [Post-quantum Key Exchange with ML-KEM in the Internet Key Exchange Protocol Version 2 (IKEv2)](https://datatracker.ietf.org/doc/html/draft-ietf-ipsecme-ikev2-mlkem-09). Internet-Draft, draft-ietf-ipsecme-ikev2-mlkem-09, 2026-07-05.

<a name="ref-35"></a>

**[35]** R. Kevin Wood. [Factoring Algorithms for Computing K-Terminal Network Reliability](https://doi.org/10.1109/TR.1986.4335431). IEEE Transactions on Reliability 35(3), 1986, 269–278. [DOI 10.1109/TR.1986.4335431](https://doi.org/10.1109/TR.1986.4335431)

<a name="ref-36"></a>

**[36]** W. Kumari, R. Bush, H. Schiller and K. Patel. [Codification of AS 0 Processing](https://doi.org/10.17487/RFC7607). RFC 7607, 2015. [DOI 10.17487/RFC7607](https://doi.org/10.17487/RFC7607)

<a name="ref-37"></a>

**[37]** Robert Lychev, Sharon Goldberg and Michael Schapira. [BGP Security in Partial Deployment: Is the Juice Worth the Squeeze?](https://doi.org/10.1145/2486001.2486010). ACM SIGCOMM, 2013, 171–182. [DOI 10.1145/2486001.2486010](https://doi.org/10.1145/2486001.2486010)

<a name="ref-38"></a>

**[38]** Chen Chen, Limin Jia, Hao Xu, Cheng Luo, Wenchao Zhou and Boon Thau Loo. [A Program Logic for Verifying Secure Routing Protocols](https://doi.org/10.2168/LMCS-11%284:19%292015). Logical Methods in Computer Science 11(4), article 19, 2015. [DOI 10.2168/LMCS-11(4:19)2015](https://doi.org/10.2168/LMCS-11%284:19%292015)

<a name="ref-39"></a>

**[39]** Mark Reitblatt, Nate Foster, Jennifer Rexford, Cole Schlesinger and David Walker. [Abstractions for Network Update](https://doi.org/10.1145/2342356.2342427). ACM SIGCOMM, 2012, 323–334. [DOI 10.1145/2342356.2342427](https://doi.org/10.1145/2342356.2342427)

<a name="ref-40"></a>

**[40]** Tibor Schneider, Roland Schmid, Stefano Vissicchio and Laurent Vanbever. [Taming the Transient While Reconfiguring BGP](https://doi.org/10.1145/3603269.3604855). ACM SIGCOMM, 2023, 77–93. [DOI 10.1145/3603269.3604855](https://doi.org/10.1145/3603269.3604855)

<a name="ref-41"></a>

**[41]** Dimitrios Sikeridis, Panos Kampanakis and Michael Devetsikiotis. [Post-Quantum Authentication in TLS 1.3: A Performance Study](https://doi.org/10.14722/ndss.2020.24203). Network and Distributed System Security Symposium (NDSS), 2020. [DOI 10.14722/ndss.2020.24203](https://doi.org/10.14722/ndss.2020.24203)

<a name="ref-42"></a>

**[42]** R. Arends, R. Austein, M. Larson, D. Massey and S. Rose. [Resource Records for the DNS Security Extensions](https://doi.org/10.17487/RFC4034). RFC 4034, 2005. [DOI 10.17487/RFC4034](https://doi.org/10.17487/RFC4034)

<a name="ref-43"></a>

**[43]** R. Arends, R. Austein, M. Larson, D. Massey and S. Rose. [Protocol Modifications for the DNS Security Extensions](https://doi.org/10.17487/RFC4035). RFC 4035, 2005. [DOI 10.17487/RFC4035](https://doi.org/10.17487/RFC4035)

<a name="ref-44"></a>

**[44]** P. Mockapetris. [Domain names - implementation and specification](https://doi.org/10.17487/RFC1035). RFC 1035, 1987. [DOI 10.17487/RFC1035](https://doi.org/10.17487/RFC1035)

<a name="ref-45"></a>

**[45]** Jason Goertzen and Douglas Stebila. [Post-Quantum Signatures in DNSSEC via Request-Based Fragmentation](https://doi.org/10.1007/978-3-031-40003-2_20). Post-Quantum Cryptography (PQCrypto), 2023, 535–564. [DOI 10.1007/978-3-031-40003-2_20](https://doi.org/10.1007/978-3-031-40003-2_20)

<a name="ref-46"></a>

**[46]** NIST. [Module-Lattice-Based Key-Encapsulation Mechanism Standard](https://doi.org/10.6028/NIST.FIPS.203). FIPS 203, 2024. [DOI 10.6028/NIST.FIPS.203](https://doi.org/10.6028/NIST.FIPS.203)

<a name="ref-47"></a>

**[47]** Marcin Nawrocki, Pouyan Fotouhi Tehrani, Raphael Hiesgen, Jonas Mücke, Thomas C. Schmidt and Matthias Wählisch. [On the Interplay between TLS Certificates and QUIC Performance](https://doi.org/10.1145/3555050.3569123). ACM CoNEXT, 2022, 204–213. [DOI 10.1145/3555050.3569123](https://doi.org/10.1145/3555050.3569123)

<a name="ref-48"></a>

**[48]** David Rive Tolokoum, Yve Bruno Mbezoa and Herve Tale Kalachi. [Predicting transport-induced latency thresholds in post-quantum TLS 1.3 and QUIC handshakes](https://arxiv.org/abs/2612.12600v1). arXiv preprint 2612.12600v1, 2026-12-08. [DOI 10.48550/arXiv.2612.12600](https://doi.org/10.48550/arXiv.2612.12600)

<a name="ref-49"></a>

**[49]** V. Smyslov. [Internet Key Exchange Protocol Version 2 (IKEv2) Message Fragmentation](https://doi.org/10.17487/RFC7383). RFC 7383, 2014. [DOI 10.17487/RFC7383](https://doi.org/10.17487/RFC7383)

<a name="ref-50"></a>

**[50]** T. Reddy, H. Tschofenig and S. Fluhrer. [Post-Quantum Key Exchange with HQC in the Internet Key Exchange Protocol Version 2 (IKEv2)](https://datatracker.ietf.org/doc/html/draft-reddy-ipsecme-ikev2-hqc-00). Internet-Draft, draft-reddy-ipsecme-ikev2-hqc-00, 2026-10-24.

<a name="ref-51"></a>

**[51]** T. Ylonen, C. Lonvick (ed.). [The Secure Shell (SSH) Transport Layer Protocol](https://doi.org/10.17487/RFC4253). RFC 4253, 2006. [DOI 10.17487/RFC4253](https://doi.org/10.17487/RFC4253)

<a name="ref-52"></a>

**[52]** M. Friedl, J. Mojzis and S. Josefsson. [Secure Shell (SSH) Key Exchange Method Using Hybrid Streamlined NTRU Prime sntrup761 and X25519 with SHA-512: sntrup761x25519-sha512](https://doi.org/10.17487/RFC9941). RFC 9941, 2026. [DOI 10.17487/RFC9941](https://doi.org/10.17487/RFC9941)

<a name="ref-53"></a>

**[53]** P. Kampanakis, D. Stebila and T. Hansen. [Post-Quantum/Traditional Hybrid Key Exchange with the Module-Lattice-Based Key-Encapsulation Mechanism for Use in SSH](https://doi.org/10.17487/RFC10042). RFC 10042, 2026. [DOI 10.17487/RFC10042](https://doi.org/10.17487/RFC10042)

<a name="ref-54"></a>

**[54]** D. Miller. [Post-Quantum Composite Signatures in SSH](https://datatracker.ietf.org/doc/html/draft-ietf-sshm-composite-sigs-04). Internet-Draft, draft-ietf-sshm-composite-sigs-04, 2026-12-23.

[Back to top](#top)
