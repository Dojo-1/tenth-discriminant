# Phase 463–464 — explicit 198 aspect-28 source chart

2026-12-16. Frozen parent 8dd19c4c19931bbd9fdb038a1b9440be76c41efd. Strongest verified field cutoff 200^4 at cbdb980fbcb1f8c08128ac96e5f4b87bb04fd6ce, CI 49644917200. Outward-cell CI 49759166781 failed at two local proof steps (cell-area congruence and Finset product notation). Targeted repair fe83398279d5fa34bc2a2fbd3a662eff479479a7 is on the independent outward branch, retry 49763546667. This commit does not claim that repair passes. Keep the two branches separate pending the exact-head proof and replay gate. No extra CI, no Work mode, no main write. Remaining CI allowance unverified.

## Frozen chart and uniform domain
D>=198^4=1536953616, R=floor(D/4), S28=floor(R/28), rho198=ceil(.4041*D^(3/4)). R0=384238404, S0=13722800, K=28.000004, rho<=.404101*t^3, 64rho<=15S28, rho<R. Define S28 explicitly; never substitute Tuned.S. D<=112S28+111. Use the outward-cell lower and the verified inward-cell upper to target C>=.508929D and C<=.517304D. Since 2R+S28<=57D/112, the lower coefficient exceeds the interpolation requirement by 3/7000000. The upper gives C<=58S28. This is a particularly narrow sufficient lower guard; do not round it to .5089. The 197 matched lower scalar guard fails for this fixed radius; this rejects that sufficient proof only. No actual 197 field obstruction inferred.

Log D>=21.153, log rho<=.75 log D-.90609, log R between log D-1.3863 and log D-1.3862. R>=49.499t^3 and log t<=t/3 imply logD/R<=1e-6. Count error <=3e-6 and endpoint error <=.000584, from rho/R<=.008164. The baseline constant is at least 1.0435855 before coarsening to 1.0435. The previous Phase461 lower and Phase462 geometric budget are used without crediting a new divisor. Raw normalized constant after log R transport is 5.9329960203, bounded by 5.933.

## Actual chart gluing
Phase464.originalSourceValue names the exact integer Gram, S28, rho198 and comparisonScale. Its upper calls Phase462.normalized_original_gram_upper on this ellipse; its lower calls Phase461.original_source_lower with its actual count, positivity, strict inertness and capacity guards. The field transport applies Phase461.scalar_collision_198 to these two inequalities and then the original maximal-order chart split and CRT closure. No old cutoff or global class-number-one classification used to derive 198. No proof promotion until all new modules and dependencies compile and pass transitive axiom audits.

## Evidence and gate
The exact domain instrument was executed in Code Mode before staging: 20 directed rational guard comparisons including the deliberate 197 failure; 365 actual ellipse counts by exact slices, 145927 nonnegative slices, 365 directed area enclosures, interpolation and 58S comparisons, radius ceilings and domain guards. Minimum actual interpolation slack relative to 2R+S28 was 6062390; minimum actual capacity slack was 7433387. All 365 old aspect-25 inventories differ from S28. These are bounded deterministic controls and rational checks, not a proof of the universal count lemma or an evaluation of the production Gram. The instrument and exact receipt will be retained in this research fiber. No standalone Lean check yet. All new theorem targets H. Source inspection found and corrected two scripting pattern mismatches before any repository update. The 181 domain remains a geometry result only. No independent human review or claim about Siegel-zero exclusion.

## Reproduction
The same BigInt body was rerun successfully in Code Mode before committing the following artifacts. Standalone Node replay remains outstanding.

    node research/phase463/domain.mjs > /tmp/phase463.json
    cmp /tmp/phase463.json research/phase463/receipt.json
