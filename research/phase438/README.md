# Phase 438 — assemble the 252^4 candidate and repair failed elaboration

Frozen parent 7fa09dd7f506517bba9f8b17b215bbdd4f7f58df, run 49273079047, job 151596086907, failed. Phase435 now compiled and passed AUDIT_OK (30 logical declarations, 24 theorems, 12 runtime-only auxiliaries excluded). Phase436 failed on normalization of the q=64 floor, a generated propositional side goal, a tactic indentation error in quadratic positivity, a one_mul cast, and an unexpanded nested factLinear definition. Phase437 failed on a normalized rational log floor and two leftover 256 literals in positivity arguments for the 252 count. The current patch explicitly repairs these reported errors; no statement is weakened. It is not a claim that the repaired source builds.

## Source-matched closure candidate

Freeze the original ordinary-jet trace Gram, R=floor(D/4), S=floor(R/25), radius256(D)=ceil(.405 D^(3/4)), and exact joint prime factor. Phase438Field252Candidate imports the new geometric aggregation and 252-domain guards, plus the old source identities. For each p in {7,11,13,17,19,23,29,31,37,41}, floorMass_lower yields the weaker S^2<=2*p^2*floorMass+2*p^2*S. Therefore its normalized mass is at least S/(p^2 R)-2/R, at least a_p=1/(25.000001*p^2)-2/10^9. The a_p are positive. Multiply each by the inherited individually verified log lower (reproduced from its source in this module), round down to billionths and sum. Fresh BigInt computation checked both floor inequalities per p. These floors total 4440659/10^9>.00444. All terms replace the earlier uniform log term; the exact equality jointOddMass_eq_enhanced_plus_ten preserves the original product and prevents double counting. The arithmetic lower uses the same Q,R,S,Gram as the geometric upper.

| p | lower log scaled by 10^6 | normalized mass floor scaled by 10^9 |
|---:|---:|---:|
| 7 | 1945910 | 1588494 |
| 11 | 2397895 | 792687 |
| 13 | 2564949 | 607083 |
| 17 | 2833213 | 392134 |
| 19 | 2944438 | 326247 |
| 23 | 3135494 | 237082 |
| 29 | 3367295 | 160149 |
| 31 | 3433987 | 142927 |
| 37 | 3610917 | 105498 |
| 41 | 3713572 | 88358 |

The proposed actual-field theorem is Threshold252.totallyComplex_degree_two_classNumber_one_discriminant_bound_252. It uses only the new source comparison and the established odd/even maximal-order return, not the global class-number-one classification. The separate consequence Threshold252.field_discriminant_abs_le_163_via_252 contracts the new bound with the existing Phase269 finite certificate and Phase381 small-domain actual discriminant classification, preserving the distinction between radicand and discriminant. The exact Phase437 scalar contradiction with .00444 is unchanged. No C1 or zero-free hypothesis.

## Evidence and budget

P at frozen parent: Phase435 compiled namespace audit. P at earlier frozen heads: Phase432 and Phase434. M: directed BigInt ten-prime floors checked here, prior Phase433/435 exact certificates. H: repaired Phase436/437 and Phase438 full source composition until exact-head compilation, transitive axiom audit and exact receipts all pass. No fresh local Lean execution, no claim of external human review. Failure blocks promotion. One focused capped workflow on the existing branch; no Work mode, no main write or whole-root audit, remaining enterprise CI balance unverified. Keep the 252 target fixed until closure; independent human review #50 remains open.
