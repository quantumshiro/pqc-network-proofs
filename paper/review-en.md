# Review notes for the English manuscript

[Manuscript](report-en.md) · [Japanese notes](review-ja.md) · [Proof map and commands](README.md#reproduce) · [Data](data/README.md)

This is an author-side assessment of the 28 December 2026 draft. It records objections that affect how a reader should interpret the results. No external reviewer, venue or acceptance decision is implied.

## What is the contribution?

The paper connects decisions at three levels. A packet receiver checks a specific signed route. A migration plan must keep a specified set of independently prepared advertisements admissible. Provisioning determines which plans or signature profiles remain available after a loss. A reader should be able to change any one of these inputs and identify the theorem whose assumptions would change.

The graph algorithms, difference constraints and hitting-set problems have prior literature. The contribution here is the mapping from local admission and transmission rules to those problems, the conditions under which the mapping is exact, and the Lean proofs and executable checks. The [discussion](report-en.md#sec-discussion) distinguishes this work from measurements of path lengths, partial-deployment studies and consistent network updates.

## Major objections and changes

| Question a reviewer could raise | Resolution in this revision | Remaining limit |
|---|---|---|
| Does a verified signature establish the advertised route? | [Theorem on provenance](report-en.md#thm-receive) specifies peer, receiver-loop exclusion, origin authorization and honest exports. The [risk bound](report-en.md#eq-risk) names the exceptional events. | Trust data, signing discipline and signing records are premises. A stale but previously authorized export can satisfy the predicate. |
| What does a quantum adversary change? | The classical verifier may accept every input. The PQ check must still be enforced. The packet theorem covers 15 fixed profiles. The trace result is specialized to ML-DSA. | The signing experiments use classical queries. There is no quantum-oracle reduction, estimated quantum attack probability or proof of the underlying algorithms' hardness. |
| Could the claim be vacuous if every route is discarded? | [Coverage and candidate availability](report-en.md#sec-placement) are separate obligations. A five-AS example holds the three reported rates constant while moving the signer or the enforcing receiver. | Usage observations can refer to another advertisement. Planning from past signers assumes those signers remain available. |
| Does the paired policy describe standard BGPsec validation? | [Size and admission](report-en.md#sec-wire) and [two endpoint policies](report-en.md#sec-policy) identify the local requirements. [RFC 8205 §§4.2, 5.2 and 6.1](https://www.rfc-editor.org/rfc/rfc8205.html) distinguish propagation, validation and suite transition. | The feeds are prepared independently. A transit router must preserve blocks where the specification requires it. The encoding uses an experimental profile. |
| Is early acceptance always preferable? | [The boundary comparison](report-en.md#sec-bridge) separates the change in transmission from the change in admission. A one-byte difference changes the comparison. [Bridge.lean](Bridge.lean) proves schedule preservation for the combined rule. | The result holds delivery bounds and pair availability fixed. Maintaining two signing capabilities can affect both. |
| Is the largest component sufficient with deadlines? | [The windows theorem](report-en.md#thm-windows) and [the three-sender example](report-en.md#sec-timed) show why the critical path and total slot count can both fit while a local batch is oversubscribed. | The proof uses one irreversible switch per site. The finite search may enumerate exponentially many orders. The CLI enumerates ranks only up to four sites. |
| How much does a large-instance certificate establish? | [A lower bound](report-en.md#thm-bound) covers all orders. [Bounds.lean](Bounds.lean) proves that a feasible plan attaining it is optimal and gives a family whose shortfall grows at least quadratically in the group count. | The bound was designed on the four-site examples. The [census](report-en.md#sec-census) uses uniform delay and zero release times. Larger gaps are possible outside those conditions. |
| Do pairing losses require a common timetable? | [The placement theorem](report-en.md#thm-provision) distinguishes choosing an order after a loss from fixing times beforehand. [Provision.lean](Provision.lean) checks a finite family of subsets in which every vertex has a successor. | Each subset contains a cycle by finiteness. The cycle interpretation is explained in the paper. The formal statements use these subsets. A pairing loss leaves single-block transmission intact. |
| Does a count of supported algorithms determine a common choice? | [The exact realization theorem](report-en.md#thm-common) fixes the quantifiers. One assignment precedes all losses, but the target may depend on the event. [Worked example](report-en.md#sec-case) includes cross-family losses. | A family is an input to planning. A shared implementation or key store can create an unlisted failure event. |
| Are the other protocols proved to the same depth? | [Appendix A](report-en.md#sec-protocols) states the object checked for each protocol and [Appendix B](report-en.md#sec-artifact) links to individual declarations. | A message-length result, a coverage bound or a modeled negotiation success does not certify the whole protocol. |

## How to challenge the numbers

1. Recompute the paired length using [the length equation](report-en.md#eq-wire). At eight segments, 72 and 7,856 signature bytes, and 1,656 extra bytes, the pair occupies 65,535 bytes. Increase the extra bytes by one. Every single-block length still fits.
2. On graph 292 compare capacity two and three at delay two. The earliest final index changes from three to two. Disabling the capacity bound would miss this distinction.
3. On graph 75 give A the ability to pair, then move it to B. Both options provision one sender. Only A covers both cycles. With one possible loss, A, B and C together suffice if the order can be chosen afterwards.
4. On the three-site profile case, replace atomic visibility by partial visibility under the paired policy. Only ML-DSA remains eligible. Change the admission and emission policy before drawing a conclusion about the profile family itself.

5. Compare the [five-site submission](data/contention.json) with the [two small groups competing for the same slot](report-en.md#fig-contention). A lower bound of two and a finish at three are consistent with an optimal plan. The CLI explicitly marks this verdict as unresolved.

The three per-graph studies share the same 4,096 graph identifiers. Their 8,192 static comparisons, 16,384 timing results and 131,072 placement decisions have different units. The 41,472 two-site tests include self feeds, failed endpoints and inconsistent windows. They exercise the checker on a different input space. The core replay and 25,643 earlier tests are recorded separately. None of these counts is a sample size for a statistical estimate.

The separate [bound census](data/README.md#bounds) compares 201,984 numbered graph and capacity pairs in Python and Lean. The totals in the paper count labeled instances after weighting each numbered graph by the inverse of its topological multiplicity times the number of labelings. A separate inclusion-exclusion check validates the denominators. Lean proves validity of the bound for arbitrary sizes. The census counts are computational results.

## Before submission

The manuscript is venue-neutral. [Metadata](metadata.tex) leaves author identities and affiliations unset. The authors still need to confirm contributions, funding, conflicts of interest and the disclosure of AI assistance. A venue may also require anonymization of the public repository links. Stronger operational claims would require measured delay bounds, evidence that each feed can carry the assumed blocks, and observations of policy and path changes during a deployment.
