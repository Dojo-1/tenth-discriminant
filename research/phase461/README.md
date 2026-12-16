# Phase 461 — one horizontal/column arithmetic interface at aspect 28

2026-12-16. Frozen parent cb6609a6e29eae537b1151c031e5d0269dcfcde8, verified 200^4 field theorem at cbdb980fbcb1f8c08128ac96e5f4b87bb04fd6ce, run 49644917200. Live outward geometry run 49759166781 was still in progress at last inspection. Preserve both independent branches. No new CI, no Work mode, no main write. Remaining CI allowance unverified.

## Contract
Fix the Phase460 selected chart R=floor(D/4), S=floor(R/28), rho=ceil(.4041*t^3), t>=198. This round closes the **candidate arithmetic interface** with all chart guards explicit; it does not claim that the count or geometric budget has been formally transported. Use K=28.000004, R0=384238404, S>=1e6, C<=58S. Every gain must be attached to a term of the existing joint log divisor. Reject any overlap of vertical, horizontal or column layers, or any finite control failure. Source proof, transitive axiom audit and independent review remain promotion gates.

## Exact decomposition
Define H(R,S) = sum over Phase408.selectedPrimes of 2R floorMass(p^2,S) log p, including binary p=2, odd p=3,5, and the ten selected odd primes. The existing Phase331 jointBinaryGramExponent_eq_old_add, jointOddMass_eq_enhanced_plus_ten and Phase262.enhancedOddMass_eq_old_plus give an exact decomposition:
  jointBinaryGramExponent*log2 + jointOddMass
    = binaryNullGramExponent*log2 + exactOddPrimeMass + H.
The extra column mass is left unchanged. The new Lean theorem joint_log_split is a candidate composition of these already checked identities. Use Phase452.correctedMass_le_exactOdd without modifying that mass. The Phase460 generic residual supplies only V-U, not V. No separate determinant or duplicate factor.

## Arithmetic and scalar certificates
For all selected primes use the existing exact floorMass_lower argument, with coefficient 1/(K*p^2)-2/R0. For the column use reciprocalLayers/58-14e-9, since 5/R0<14e-9. Per-prime directed floors in billionths: horizontal sum 16812329, column 12433043, six residuals 227932077, 3/5 91893211. Coarsen to .01681, .01243, .22793, .09189 respectively. The new candidate original_source_lower is generic in D,rho,R,S with actual source positivity, inertness/class number, capacity and aspect hypotheses. It uses the same integerRectangularTraceGram on the right, and raw log R on the left. No new field theorem, no application outside explicit guards.

Independent Python Fraction reconstruction of the selected chart gives geometric saving >= .024385258085 (four-term radial floors, delayed long-sector sums, no short saving). Freeze .02438 for the next Lean geometric transport. Old 200 constant does not apply. Under log D>=21.153, log R>=log D-1.3863 and the reconstructed upper baseline .(89/112)logD-1.0435, the coarse scalar margin is 7580537/7000000000 > 0. The proposed scalar_collision_198 uses exactly these conservative numbers; not a theorem about actual source geometry. The true field endpoint remains H.

## Executed independent finite controls
Python 3.13.5 actually executed the script locally. 365 domains (five anchors 198,199,200,246,4096 and 73 offsets) times 365 recipes (13 primes x 28 capacities from R to 58S, plus aggregate). All 133225 recipe/aggregate observations passed. Actual exact floorSum arithmetic, 664300 layer evaluations, 4745 horizontal, 2190 residual, 730 small35, 132860 column, 128115 monotonicity checks; 1825 positive-proxy double-count controls rejected full-weight addition. 1200 literal floor-sum checks. Capacities are guarded counterfactuals, not actual ellipse enumeration, Gram evaluation or statistically independent samples. New script and output Git blobs 47c86da97d49438b57a328a99cb37c519d08eb84 / 5b63ed9e1dcaccdfe67bb2ca8f97b22075c4ee4e, SHA256 aebae11e8db7d64d66d88e6037daea26eeba5922c82458ad6d69f8e578acf5a7 / c732f8cb5d40a508e7117bd64d56d515bc36e1ee6854338d53cf107b683b0388. Receipt is M, not a universal proof.

## Reproduce
    python research/phase461/controls.py > /tmp/phase461.json
    cmp /tmp/phase461.json research/phase461/receipt.json

## Open seam
Phase460 and Phase461 are uncompiled theorem candidates, with no root import or workflow change. Need checked outward area lemma (Phase458), aspect-28 block sum and universal source-domain transport, then join on one new observable. The 181 geometric domain remains separate. No Siegel-zero exclusion or independent human review claimed.
