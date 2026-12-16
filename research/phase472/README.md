# Phase 472 — exact intercept boundary and whole-tail obstruction

2026-12-16. Live branch inspection: verified Phase467/470 head 97d86c735141049337ee1e907ff77bd0d5e399ea, run 49851321082/job 153611060817 SUCCESS. Phase471 parent 6da4568f1124747c77b15e565b56b391ac7b23eb has staged normalization identities. The verified intrinsic 198^4 endpoint is separately frozen at Phase469 42298c32428cc14d9e5fcdf5bc5174bd5e6e352f. Atlas is methodological, not current build authority. Main unchanged.

## Contract and derivation

Let q=floor(R/p), e=R mod p, A=Phase470.saturationSlope, B=Phase471.intercept, p>0. Substitute the verified cubic identity at S=q, use R=pq+e, subtract qA and collect terms. The exact sign polynomial is
    6p^2 B = 3(p-1) R^2 - (4p^2+3p-1+6e(p-e)) R + 2e(p-e)(2e-p).
The sign of this integer expression is the complete pointwise criterion, not a closed classification of all lattice roots. B=-R at p=1. For p>=2 and R>=5p, e(p-e)<=p^2/4 gives
    3(p-1)R-(4p^2+3p-1+6e(p-e)) >= p^2/2,
    2e(p-e)(2e-p) >= -p^3/2.
Hence 6p^2 B >= p^2(R-p)/2 >0. The region is sufficient, not sharp. In the saturated regime S>=q with R,S>0 this yields decreasing normalized residual by the Phase471 cross identity. It does NOT claim all primes/depths are saturated.

## Whole-tail upper (paper theorem targets, H until Lean audit)

Because e<=R and e<p, the combined remainder contribution
    e(p-e)[2(2e-p)-6R]
is nonpositive, as is -(4p^2+3p-1)R. Thus B<=R^2(p-1)/(2p^2). At p>=29, R>=p, S>0, S>=q, R<=29S:
    A=R+R/p+e(1-e/p) <= 3R/2,
    B/(R^2 S) <= 1/(2p S) <= 1/(2R).
Combine the normalized affine identity to obtain
    2(V-U)/(R^2 S) <= 2/R.
For R>=5p in the same regime, B>0 also yields positive residual. For the FIXED retained 1220 primes 29..10000, using log p<10 (p<2^14, log2<.7), total whole normalized weighted residual <=24400/R and tends to zero along the unbounded aspect-28 chart. This is stronger than the previous finite screen of only the affine increment. It excludes a uniform positive additive constant from this fixed tail alone; not a claim about a growing prime inventory or combined source mass. No change of divisor, no new discriminant bound or Siegel-zero exclusion.

## Frozen controls and execution

Prediction: exact polynomial and upper/sign guards agree with the original V,U in all tested cells. Reject any failed equality or bound, preserve failures of omitted remainder. Independent Python Fraction code executed locally, 365 x 365 (R,p)=1..365 plus 365 R=0 controls, 192 literal nested sums, 133225 whole-intercept upper comparisons, 12852 positive-region checks, 365 p=1 comparisons, 131010 omitted-remainder identity mutations rejected, all 133225 normalized cross differences passed. Sign totals match Phase471: 95033 negative, 38191 positive, 1 zero. Not a statistical sampling design.

Production-shaped second screen uses the fixed 1220 primes and t in 198,200,246,4096,1e6. Checks whole residual, not only affine increment, exact unweighted per-prime upper 2/R, positive intercept and saturation guards. Weighted values use directed lower floor(log2 p)*.693147 (not the exact logarithmic sum); the upper uses log p<10. 6100 prime/domain checks. At 198 the whole residual directed log lower is 24844413334606/1e18, upper 6100/96059601. At t=1e6 the upper is 61/625000000000000000000. A printed zero lower floor at this scale is rounding, not vanishing of the actual residual. No production Gram materialization.

    python research/phase472/sign_boundary.py > /tmp/phase472.json
    cmp /tmp/phase472.json research/phase472/receipt.json

Actual local source/output Git blobs 8e98ae185d82052aec8fb454d19426656e40f594 and 7e592e6cb78a3942af02fbc441c0626de85e2d07. No numerical extrapolation is needed for the paper O(1/R) claim. Phase472 Lean stages polynomial, sufficient sign region, p=1, intercept upper and normalized tail upper. One capped 30-minute workflow builds Phase472 with Phase471 dependencies and all four instrument replays, audits namespaces, no root import. Only exact-head success promotes the new formal statements. The aggregate tail corollary is paper-level using the pointwise target; not a new encoded theorem. No Work mode, no main write, remaining enterprise CI allowance unverified, independent human review open.
