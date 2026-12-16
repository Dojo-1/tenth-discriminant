# Phase 466 — verified complementary geometry, exact aspect-28 integration

2026-12-16. The bundled Atlas is a methodological snapshot; the following promotions come from live GitHub CI and exact Git object identities.

## New verified evidence (P)

Frozen geometry head 4c2df84c0cc702e946bac6b562ec69fbe412e163, tree 296c36009ae7b1739bad8c6f51fd963b9b098f0c. GitHub run 49793209908, job 153405858116, completed SUCCESS. Fresh log inspection confirms:
- Phase458: 27 logical declarations, 23 theorems, 8 runtime-only auxiliaries excluded.
- Phase459: 28 logical declarations, 28 theorems, 0 runtime-only auxiliaries excluded.
- All six printed endpoints depend only on propext, Classical.choice, Quot.sound: disk_subset_outwardCells, outward_area_lower, oldRadius_count_lower_181, oldRadius_capacity_181, oldRadius_gram_pos_181, long_activation_181.
- Exact source build and all requested dependency namespace audits passed.
- Both Python geometry instruments replayed byte-for-byte, including the 365-domain outward-cell count controls and the 181-domain row activation controls.

The generic result for D>0 and natural rho, with C=card(ellipsePairs D rho) and Y=ellipseVerticalBound D rho, is
    pi*rho^2 <= (C+2*rho+2Y+3)*sqrt D.
The 181 specialization uses the ORIGINAL radius ceil(.405*t^3), R=floor(D/4), S=floor(R/25), t>=181. It proves C>=.5108D, 2R+S<C<=52S, actual original integer trace Gram positivity, and long activation for 79S<=64r under 64rho<=15S. This is a geometry-domain theorem, NOT an actual-field cutoff at 181^4. The verified intrinsic field bound remains 200^4=1600000000 at cbdb980fbcb1f8c08128ac96e5f4b87bb04fd6ce, run 49644917200.

## Exact integration, no altered theorem statements

Aspect candidate parent bd13b12ce519b0a338b7899ad3528b1aedf41d28. Relative to common ancestor afdcb28fb1e9f4b4f0bd1ba2b9dc055d0d6a32e1, the verified geometry branch changes exactly three paths: corrected Phase458 source and two repair notes. Transport these by existing Git blob SHA, not regenerated Lean. Verified Phase458 blob b397748311809e53075a30f1a5c7270aabd081e8 replaces stale candidate blob 32e9acb92af271ad96b6c8bb2215fca555363dc3. Phase459 source blob 67dec756cba18933538c1b6cca8397205808e035 and both Python receipts are identical on the two parents. Candidate root imports already include both geometry modules and all five new aspect modules. Keep both histories in one two-parent commit. No other source changes.

## Frozen verification contract (H until exact-head success)

Selected chart R=floor(D/4), S28=floor(R/28), rho198=ceil(.4041*t^3), D>=198^4. Both envelopes refer to the same Phase464.originalSourceValue. Phase461.scalar_collision_198 has conditional rational separation 7580537/7000000000>0. Source proof, not scalar screening, is the gate. Run the existing staged workflow .github/workflows/phase460-464-closure.yml: preflight 22 named contracts and 11 expected mutation failures, six executable receipt comparisons (including grid.tsv), pinned Lean toolchain, regression build of Phase457Field200Candidate and focused build of Phase464Field198Candidate, all listed namespace audits. Any failed replay, compile error or nonstandard axiom prevents promotion. Phase459 is verified separately and not required for the new aspect-28 source domain. The workflow reuses the already checked generic outward_area_lower. No new threshold, no new divisor, no global class-number-one classification used to derive the candidate cutoff. No Siegel-zero claim.

One capped 30-minute focused workflow triggered by this integration; no Work mode, no main write. Enterprise remaining CI allowance not verified; independent human review remains open. Record exact-head results before further changes.
