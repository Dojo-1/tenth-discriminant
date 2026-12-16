# Phase 470 — complementary affine saturation of the residual

2026-12-16. The 198^4 intrinsic endpoint passed live CI 49823180750 at 0eb02e25b8884945785d4c459e2e5417f3d56009. Its frozen evidence is in Phase469, separate branch. This branch is from the verified geometry parent via Phase467 682cf65223b5f9abfea380954a9bc3ce67f1fbf1; no new field bound or changes to verified 198 code. Atlas snapshot provides method only.

## Contract and exact derivation (paper; Lean staged)

Write V(S)=valuationWeight R S p, U(S)=uniformValuationLower R S p and Delta(S)=2(V(S)-U(S)). Fix R>=0, p>0, q=floor(R/p), e=R mod p. The existing valuation is a sum of clipped floor columns; use the already available StaircaseExact.clippedFloorSum_closed, not a new divisor. Each added column at depth t>=q has min(floor(r/p),t)=floor(r/p) for all 0<=r<R. Thus for S>=q:
    V(S)=V(q)+(S-q)*F_q,
    2F_q=q*(2R-p(q+1)).
The proxy is affine in S with slope R(R-1)/(2p)-R. Substitute R=pq+e and subtract:
    Delta(S)=Delta(q)+(S-q)*[R+R/p+e*(1-e/p)].
The slope is nonnegative, strictly positive if R>0. The exact remainder term is essential, not a new mass. The full-ramp Phase467 cubic formula applies for p*S<=R; the saturated affine formula applies for q<=S. They overlap at S=q and together cover all S. This includes q=0 in the affine identity, but the positive-S hypotheses of the prior proxy comparison must still be respected. The normalized residual need not be monotone in S because comparisonScale varies with S. No new divisor and no duplicate residual addition.

## Independent exact controls (M)
Python Fraction script actually executed locally. 365 domains (S in 1,2,7,13,31 and R=0..72) x 365 positive integer p values (not all prime). 130575 guarded affine identities and forward slope checks, 1842 overlap points, 1000 literal nested-sum checks, 120085 q=0 cases, 1825 R=0 cases. All pass. The omitted-remainder mutation fails 126160 equalities; backward extrapolation fails 2574 of 2650 outside-guard cells (76 coincidences retained). No claim that every omitted term invalidates a conservative lower bound.

A second matched finite-size screen uses the 1220 retained primes 29..10000, R=floor(D/4), S=floor(R/28), t=D^(1/4) in 198,200,246,4096,1e6. It measures only the normalized affine increment (S-q)*slope/(R^2 S) weighted by directed log lower floor(log2 p)*.693147. This is a portion of V-U, not the full residual. Floors at scale 1e18: 24258206569804,23302335209616,10180720193757,132458161,0. The final zero is rounding below 1e-18, not zero actual residual. The gain decays with size; no uniform positive constant may be credited on the full unbounded domain. No transport to clipped tail mass. No production Gram materialization or statistically independent samples. Source Git blob fa9940a7a3a43dc758563d10c03c8ace614190d9; receipt Git blob feb073222a744f46f7b762c1a6fdfecfedccc1f0; both from actual local Python execution.

## Gate
    python research/phase470/saturation.py > /tmp/phase470.json
    cmp /tmp/phase470.json research/phase470/receipt.json
One capped 30-minute focused workflow replays Phase467 and Phase470 before building Phase470 (which imports Phase467) and checks dependency/namespace audits. New Lean proofs H until exact-head success. No root-import change, no Work mode, no main write. Enterprise CI remaining allowance unverified. No independent human review, no new Siegel-zero exclusion.
