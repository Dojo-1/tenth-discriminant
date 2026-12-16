# Phase 460 — variable-aspect chart atlas, matched controls and arithmetic transport

2026-12-16. Live repository status, not the July Atlas snapshot: verified intrinsic 200^4 at cbdb980fbcb1f8c08128ac96e5f4b87bb04fd6ce, run 49644917200. The Phase458-459 geometry run 49759166781 was still in progress at last inspection. Preserve both branches. New branch, [skip ci], no Work mode, no main write. Remaining CI allowance unverified.

## Frozen experiment and scope
The 181 geometry domain is not a determinant cutoff. Test whether varying the discrete aspect k, while retaining the same Gram family, recovers a positive scalar certificate below 200. R=floor(D/4), S=floor(R/k), t=D^(1/4), rho=ceil(alpha*t^3), kS<=R<=K*S with K=k+4e-6. Compare eight threshold anchors 181,185,190,195,197,198,199,200 crossed with 365 charts (five k=25..29, 73 alpha=4030/10000..4102/10000). A previous floating screen motivated this limited range, so it is reconnaissance, not a preregistered global optimum or holdout. The exact test freezes all constants and uses the same arithmetic and geometry objects in every chart; short saving deliberately zero. Reject a chart if sufficient interpolation fails; reject the proposed scalar certificate if L-U<=0. A nonpositive certified margin cannot prove the true determinant inequality fails. No field theorem without new exact-head source-to-field gluing.

## Uniform scalar recipe, conditional on formal source transports
Let d0=n^4, R0=floor(d0/4), S0=floor(R0/k), A=alpha+1e-6. Verify ceiling debt, dimension guard and logD/R<=1e-6 from R>=(n/4-.001)t^3 and log t<=t/3. Since D<=4kS+4k-1, the outward/inward area coefficients at t>=n are
  c_lo=3.14159 alpha^2-2A/n-2A/n^3-3/d0
  c_hi=(22/7)A^2+2A/n+2A/n^3+1/d0.
Require c_lo>1/2+1/(4k), and C<=M*S with M=ceil(c_hi*(4k+(4k-1)/S0)). The lower area bound is still a paper argument pending Phase458 CI; no claim that its application here is already checked. Uniform rho/S<=4k A n^3/(d0-(4k-1)). Start long blocks at ceil(64*(1+that ratio)), end before 64k; these blocks satisfy rho+S<=r. Radial blocks run 64..64k-1, using the same four-term atanh prefixes. Recompute reciprocal floors and normalize with S0,K. No short correction.

Arithmetic: from exact full ramp use 2V/W >= (1-1e-6)/K - p/(3k^2) for p<=k. Proxy upper 2U/W<=1/p-(k/3-1/(2e6))/p^2. Only V-U is credited on retained primes with positive lower residual; the chosen k=28 chart uses precisely the six Phase452 primes. Raw loss 3.2923+.0448K+.999997*1.3863, requiring generalization of the R guard to 198e6; same fixed constants. Use exact horizontal p^2 row terms already present in the joint binary and odd product (2,3,5 and the ten selected primes), each bounded by (1/(K*p^2)-2/R0)*log p, rather than the older 25-specific coarse 3/5 and binary bounds. This needs a new exact joint-log normalization bridge, not an additional divisor. Column five-layer lower sum uses reciprocalLayers/M-5/R0. Binary vertical log2/4 retained. Directed prime logs at 1e6. Upper: (.75+1.25/k)*logD+log A-(4.7724+log A)/k+3e-6+(2/k)*(A/(n/4-.001)+1e-6)-saving. Lower uses .999997 logD plus the displayed mass terms; the difference has positive slope and therefore a uniform scalar lower at d0 if the source lemmas are established. Use 8-term exact atanh log enclosures, round logD downward and log A upward at 1e9. All calculations rational; not actual Gram evaluations.

## Executed M results
2920 configurations, 532 rejected sufficient interpolation, 2388 admitted, 251 positive and 2137 nonpositive scalar certificates. Every row retained in grid.tsv, including failed domain guards. The k=25 comparison uses identical chart radius candidates and formulae. Best margin floors (scale 1e12):
- 181: best k=27, alpha=4044/10000, margin -72587232096; fixed k=25 -75596334302; positive 0.
- 185: best k=27, alpha=4044/10000, margin -54762224472; fixed k=25 -58094004057; positive 0.
- 190: best k=27, alpha=4043/10000, margin -32755695825; fixed k=25 -36478076148; positive 0.
- 195: best k=27, alpha=4043/10000, margin -11574545235; fixed k=25 -15680441257; positive 0.
- 197: best k=28, alpha=4042/10000, margin -3197219891; fixed k=25 -7510455750; positive 0.
- 198: best k=28, alpha=4041/10000, margin 1203576339; fixed k=25 -3456540677; positive 9.
- 199: best k=28, alpha=4041/10000, margin 5344648612; fixed k=25 576934571; positive 79.
- 200: best k=28, alpha=4041/10000, margin 9464948607; fixed k=25 4616298148; positive 163.

Selected candidate n=198, k=28, alpha=.4041, K=28.000004, R0=384238404, S0=13722800, capacity 58S, long start 79. Count lower floor 508929690975, upper ceil 517303018826 (1e12 scale). Geometry 24385258085, small35 91893212171, retained residual 227932079087, column 12433081655, horizontal 16812334735, all directed lower floors at 1e12. Exact conditional uniform scalar margin floor 1203576339/1e12. In the matched k=25 grid all 198 certificates are nonpositive. At 181 the best certificate still misses by about .07259. Geometry alone cannot close that arithmetic gap.

## Formal seam (H)
Phase460AspectArithmetic.lean generalizes the checked full-ramp lower and proxy upper to symbolic k,K; proves the typed residual difference and stages the raw rounding bound with R>=198e6. No new arithmetic divisor. No root import or CI triggered. These are uncompiled theorem candidates, with exact prior proof patterns but new hypotheses. Need to check Lean elaboration, then rebuild the actual uniform geometry/row budget, exact horizontal and column normalization for k=28 and source chart at .4041. Do not mix with Phase457.originalSourceValue or Phase446.originalSourceValue: both the row dimensions and radius change. Phase458 remains a separate dependency gate. No independent human review or claim about Siegel zeros.

## Reproduction
    node research/phase460/aspect.mjs /tmp/phase460-grid.tsv > /tmp/phase460.json
    cmp /tmp/phase460.json research/phase460/receipt.json
    cmp /tmp/phase460-grid.tsv research/phase460/grid.tsv
The exact BigInt body executed in Code Mode twice, with matching selected margin and totals. The first attempt failed a BigInt type-mixing error and was repaired before the two valid runs. Standalone Node/Lean replays outstanding. No statistical orthogonality implied by the crossed grid. Promote no field claim before source proof, transitive axiom audit and independent review.
