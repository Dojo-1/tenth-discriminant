# Phase 462 — aspect-28 geometric row transport

2026-12-16. Frozen parent 99714d29e7bb8307f3c2f20dcd25488a69a0f7b9. Live branch inspection: verified 200^4 remains cbdb980fbcb1f8c08128ac96e5f4b87bb04fd6ce, run 49644917200. Outward geometry run 49759166781 is still active, no new CI launched. Main unchanged. No Work mode; enterprise remaining allowance unverified.

## Contract and failure conditions

Use the selected Phase460 chart R=floor(D/4), S=floor(R/28), rho=ceil(.4041*t^3), t>=198. Geometry here has explicit generic guards S>=13722800, 28S<=R<=28.000004S, rho>=1000, rho<R, 64rho<=15S, actual interpolation cardinality and norm bounds. The observable remains the original integer ordinary-jet trace Gram family at the same Q,D,R,S. This round does not establish that the guards hold universally on the 198 chart; that is a separate domain module. No short-sector credit. Reject stale 25-specific masks, any block outside the row inventory, overlapping credit, failed replay, unproved source comparison or nonstandard axiom. H until compiled.

## Two fixed-aspect obstructions and repairs

The checked Phase443.radialBase only activates at rowIndex<1600, and Phase436.block_sum_lower explicitly requires hi<=25*q and 25*S<=R. Neither can be used unchanged to justify the extra aspect-28 radial saving. The new block_sum_lower_aspect takes an arbitrary natural aspect, with hi<=aspect*q and aspect*S<=R, and uses the existing injective block map and nonnegative sum comparison. The new local radialBase activates exactly 64<=rowIndex<1792. Its local ordinary-jet inequality uses the already checked Phase442.banded_ordinary_jet for every i>=64, not a new jet operator. The old radial_prefix_lower is valid on every i>=64 and is reused. The selected long blocks are 79..1791: 64r>=79S and 64rho<=15S give rho+S<=r. The actual derivativeFactor remains the Phase434 definition, with the established Phase436 log estimate. Both corrections coexist in one row bound; no new arithmetic divisor or new Gram.

## Exact directed certificates

New radial sum 1007750212450037, long reciprocal sum 3115602970631, long square reciprocal sum 769316509196, at scale 1e12. Normalize with exact floor S0=13722800 and K=28.000004. Component lower floors at 1e12: radial 20084206616, long linear 3973962842, long quadratic 327088626, combined 24385258085. The target .02438 survives with a small positive rational slack 35690679338565841484979795602405539/6787770877815190174367504512200100000000. If the old radial mask is retained while the new long-sector sums are used, the same conservative coefficient calculation gives only 21874885520/1e12, below .02438. This is a failure of that certificate, not a lower bound on the actual attainable geometric gain. The prior coarse scalar margin would no longer be positive using that weaker certificate.

The new theorem normalized_original_gram_upper follows the Phase453 actual diagonal and Hadamard proof, extending the radial mask and block inventory and preserving the explicit determinant identity under the unitriangular radial change of basis. Rebuild and audit required.

## Executed M controls and reproducibility

Two Code Mode executions of the exact BigInt body reproduce the same directed sums, positive slack and old-mask failure. 365 source domains (anchors 198,199,200,246,4096 crossed with 73 offsets) and 365 paired radial/long recipes in each domain. 133225 paired observations, 133225 radial and 133225 long block membership checks. 133225 distinct pairs within domains. 14965 radial observations fall outside the old mask and have positive directed log prefixes. 219 domains reject the old start-77 activation. 266450 adjacent-band membership mutations rejected. Exact integer radius ceilings and all stated dimensional guards verified on this grid. Deterministic bounded tests, not statistically independent samples, universal proofs or production Gram evaluations.

    node research/phase462/geometry.mjs > /tmp/phase462.json
    cmp /tmp/phase462.json research/phase462/receipt.json

Standalone Node and Lean replay pending. Phase461 arithmetic floors were also independently recomputed in Code Mode from the coefficient definitions; all 13 per-prime rows and four sums matched the existing receipt. No new source or field claim. The next seam is uniform chart count/domain and baseline upper plus log R transport, conditional on successful outward-cell proof. The 181 domain remains a geometry result only. No human independent review or assertion about Siegel zeros.
