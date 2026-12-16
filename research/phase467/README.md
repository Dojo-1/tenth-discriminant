# Phase 467 — exact cubic residual factorization

2026-12-16. Live verified parent 4c2df84c0cc702e946bac6b562ec69fbe412e163, outward geometry run 49793209908 passed. Active aspect-28 integration 8e99a3f416dad96777fe378fd1866c5b8cd232aa, run 49809791292: all six instrument replays passed; Lean audit still in progress at inspection. Keep it immutable. Strongest verified field cutoff 200^4. The Atlas snapshot is methodological, not current build authority.

## Contract and paper derivation

Use the EXACT Phase448 full-ramp formula and the existing Phase452 proxy, no additional divisor. For R,S,p natural, S,p positive and p*S<=R, let V=valuationWeight, U=uniformValuationLower and W=R^2 S. Algebraic expansion gives

    2(V-U) = (R-pS)^3/(3p^2)
             + R(S-1) + R^2(p-1)/(2p^2)
             + R(2S-1)/(2p) + pS/3 + R/(6p^2).

To derive it, substitute 6V=3RS(S-1)-pS(S-1)(S+1) and U=(S-1/2)(R(R-1)/(2p)-R)-R(R-1)(2R-1)/(12p^2). Clear 6p^2 and expand. Every displayed correction is nonnegative, and R/(6p^2)>0 on the stated positive full-ramp domain. Dropping these corrections is conservative, not equality. The identity uses p*S<=R; do not extend it to truncated ramps.

Let x=R/S. After normalization the leading term is (x-p)^3/(3x^2 p^2)=(x-p)(1-p/x)^2/(3p^2). For x>=p both factors are nonnegative and nondecreasing. Thus whenever p<=k and k*S<=R, with S,p>0,

    2(V-U)/W >= (k-p)^3/(3k^2 p^2).

This is a new elementary derivation from already checked objects; its Lean proof is staged, not compiled. Unlike Phase460's separate V and U envelope, the cubic profile needs no upper aspect cap K and no S>=1e6. That simplification applies ONLY to this residual lemma; other geometric and arithmetic source guards remain necessary. The same six-prime aggregate follows for k>=23 by multiplication by nonnegative logs and summation. Phase452.correctedMass_le_exactOdd remains the inclusion bridge; do not credit both V and V-U. No claim of mathematical literature novelty or new Siegel-zero exclusion.

## Exact crossed controls (M)

Five S values 1,2,7,13,31 crossed with R=0..72 yield 365 domains, each with 365 positive integer p values (not all prime). Exact scaled integer residual (denominator 6p^2), compared against the closed truncated ramp and the ORIGINAL proxy. 133225 cells; 4492 full guarded, including 125 equality boundaries; 1000 independent literal nested sums. All guarded equalities passed. 13476 lower-profile tests at p, midpoint and floor(R/S); these are recipes, possibly repeated. Omitting finite-size terms gives 4492 failed exact equalities, not failed lower bounds. Outside the guard, 103302 identities fail and 25431 happen to hold. The latter are retained; they are not evidence of universal extension. All truncated residuals remained nonnegative. 414 positive-proxy full-weight addition controls reject double counting. No statistical independence or production Gram materialization.

Using the six previously certified log floors, the new pointwise floors sum to 170152807/1e9 at k=25 and 227932771/1e9 at k=28, versus Phase455's 170152075/1e9 and Phase461's 227932077/1e9. The numerical improvement is only 732 and 694 billionths respectively. The main gain is structural: a single aspect-dependent cubic profile, independent of K and the row minimum. These exact floor comparisons are M and conditional on the universal lemma. No lower field threshold is asserted.

## Reproduction and promotion
    node research/phase467/residual.mjs > /tmp/phase467.json
    cmp /tmp/phase467.json research/phase467/receipt.json
The BigInt body ran twice in Code Mode before commit. Standalone Node replay and Lean compilation remain outstanding. New isolated branch from verified geometry parent, no root import, [skip ci]. No disruption of the active 198 verification, no Work mode, no main write. Remaining CI allowance unverified. Independent human review open.
