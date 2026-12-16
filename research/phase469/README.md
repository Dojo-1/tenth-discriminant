# Phase 469 — frozen verified intrinsic 198^4 cutoff

2026-12-16. Live GitHub run 49823180750/job 153510918569 at 0eb02e25b8884945785d4c459e2e5417f3d56009 completed SUCCESS. Fresh job logs checked; see receipt.json. This evidence supersedes the failed head 8e99a3f416dad96777fe378fd1866c5b8cd232aa and the H status of the 198 endpoint. The bundled Atlas is a methodology snapshot, not build evidence.

## Verified encoded result (P)
For a totally complex number field K with degree 2 over Q and class number one:
    |discr K| < 198^4 = 1536953616.
The independent bounded CRT return from the same route gives |discr K| <= 163 and the signed discriminant list. The cutoff is the determinant-stage intermediate theorem, not an improvement to the known final class-number-one classification. It is 3.940399% below the verified 200^4 intermediate cutoff. Main is not merged.

## Source and dependency review map
1. Phase463: R=floor(D/4), S28=floor(R/28), rho=ceil(.4041 D^(3/4)); actual outward-cell lower count, inward upper count, interpolation, 58S capacity, Gram positivity.
2. Phase462: same source Gram, extended radial and long factorial block masks, verified normalized saving .02438; no short credit.
3. Phase461: same source divisor, corrected odd mass including V-U only, horizontal and column terms exactly once; no new divisor.
4. Phase464.originalSourceValue: both source envelopes refer to the identical evaluation inventory and R^2 S28 normalization.
5. Phase461.scalar_collision_198: coarsened exact separation 7580537/7000000000 > 0 under log D >=21.153.
6. Threshold198: odd source chart plus separate even maximal-order exclusion; field equivalence and discriminant transport to the actual intrinsic field invariant. No global class-number-one classification called to obtain the 198^4 bound.
7. Threshold198.canonical_radicand_le_163_via_198: bounded Phase269 certificate below 322^4, then Phase381 signed list; no use of global classification.

Fresh logs report 303 logical declarations, 284 theorems, 16 runtime-only auxiliaries excluded across the six new namespaces. All four printed endpoint axiom lists exactly propext, Classical.choice, Quot.sound. All six instrument replays and source mutation checks passed. The verified 200 endpoint regression also passed. This is a focused build and an AI source review map; not a whole-root audit or independent human mathematical review. The separate 181^4 result remains a geometry domain only. No Siegel-zero exclusion is established. This documentation commit preserves all proof-source blobs and does not trigger CI.
