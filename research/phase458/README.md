# Phase 458 — complementary outward lattice cells

2026-12-15. Frozen integration parent cbdb980fbcb1f8c08128ac96e5f4b87bb04fd6ce. Phase452 is P on 8c365e8 (CI 49639365452); strongest verified intrinsic field bound 246^4 on 7300371. The integrated radius200 run 49644917200 is in progress at this round's inspection. Preserve it and main. New branch, no CI, no Work mode. Remaining enterprise CI allowance unverified.

## Contract and paper proof

Same ellipsePairs D rho for D>0, integer rho>=0, Y=floor(rho/sqrt D), C=card Q. The previous inward cells are disjoint and lie inside the disk; the centered cells cover only a smaller disk. Use complementary outward cells: for a nonzero integer x, take the closed unit interval from x away from zero; for x=0 take [-1,1]. For each z in the disk choose x=trunc(z.re), y=trunc(z.im/sqrt D), rounding toward zero. Then x^2+D*y^2<=|z|^2<=rho^2, so (x,y) is in the actual ellipse and its outward cell covers z. Each cell has area sqrt D times (1+1[x=0])*(1+1[y=0]). Over all Q the weight sum is exactly C+(2Y+1)+(2rho+1)+1=C+2rho+2Y+3, including the origin overlap. By finite-union subadditivity (no disjointness required),
    pi*rho^2 <= (C+2rho+2Y+3)*sqrt D.
This yields C >= pi*rho^2/sqrt D-2rho-2Y-3. It is slightly weaker than the simple monotone slice-integral lower but avoids integral and concavity formalization. Combine with the already verified generic inward upper C<=pi*rho^2/sqrt D+2rho+2Y+1. The new Lean module stages coordinate truncation, cover, volume, axis-weight upper and lower inequality. It imports the frozen 246 theorem and existing cell lemmas, not the unverified radius200 closure. H until clean compilation/axiom gate; not imported into root or the active build. This is an independent geometry view.

## Recover the OLD radius in the 200 domain

For t=D^(1/4)>=200 and old rho=ceil(.405*t^3), .405*t^3<=rho<=A*t^3, A=.405001. Y<=A*t and D=t^4. The generic lower and old inward upper imply:
    C/D >= 3.14159*(.405)^2-2*A/200-2*A/200^3-3/200^4
         = 2044996746499/4000000000000 > .51.
    C/D <= (22/7)*A^2+2*A/200+2*A/200^3+1/200^4
         = 2909534882519/5600000000000 < .5196.
The initial stricter proposed .5195 upper was rejected by the exact arithmetic check; the corrected .5196 still gives C<=52S since D<=100S+99 and S>=16e6. Also 2R+S<=.51D, so C>2R+S. These are uniform paper implications conditional on the generic outward-area lemma; no Lean domain theorem or source-field claim yet. The already verified old radius log bound would also improve the scalar upper, but do not infer a smaller field cutoff from this reconnaissance. At 200^4 this could allow use of Phase446.originalSourceValue itself, subject to complete same-radius source guards and the widened K. The conservative new-radius53S route is unaffected.

## Independent M instrument

Actually executed Python Fraction + math.isqrt locally. 357 literal small-box counts and weighted-cell identities; 365x365 exact rational coordinate rounding controls (including both signs and ties); 365 old-radius discriminants with 146438 nonnegative slices; 365x365 exact slice floor inequalities; both directed area bounds, interpolation and 52S comparisons pass on all 365. The previous centered-cell sufficient certificate fails even with a directed upper at 219 domains. This is not failure of interpolation. Minimum actual interpolation slack relative to the stricter 2R+S is 8056411; min actual capacity slack 7498801. 357 origin-multiplicity and 340 nontrivial axis-multiplicity identity mutations rejected (these test the identity, not failure of the area inequality on every mutated input). Source/output git blobs from actual local execution b9ade5446679e95af825be29e3e1155328d0a488 / 580b2c33b8f863c2fc1f656986b65162caddd752. Reproduce:
    python research/phase458/outward_controls.py > /tmp/phase458.json
    cmp /tmp/phase458.json research/phase458/receipt.json
The finite grid is deterministic, not statistically independent; repeated slice indices at small Y are permitted. No production Gram materialization. Kill any claim whose cover, area weights, directed bound or replay fails. Promote only after exact-head Lean checks for the generic lemma and its domain specialization. No human independent review or progress claimed on Siegel zero exclusion.
