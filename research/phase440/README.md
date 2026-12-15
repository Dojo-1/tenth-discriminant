# Phase 440 — comment-only closure repair and review map

2026-12-15. Frozen previous head 362b81cef498910affb773ef6615c75490b79c66, [run 49380092285](https://github.com/Dojo-1/tenth-discriminant/actions/runs/49380092285), job 151976090809. Overall conclusion FAILURE. The full log reports exactly one Lean error: a declaration doc comment /-- ... -/ was placed before a namespace command at the Phase438 CRT boundary. This is a syntax error, not a reported failed proof obligation. Lean's recovery continued, and all five requested namespace audits and the printed endpoint axiom checks completed. The exact receipt replays were skipped because Lake exited nonzero.

| Namespace | Logical declarations | Theorems | Runtime-only excluded |
|---|---:|---:|---:|
| TenthDiscriminant.Phase435 | 30 | 24 | 12 |
| TenthDiscriminant.Phase436 | 56 | 50 | 5 |
| TenthDiscriminant.Phase437 | 17 | 17 | 0 |
| TenthDiscriminant.Phase438 | 57 | 52 | 6 |
| TenthDiscriminant.Threshold252 | 18 | 18 | 0 |
| Total across these distinct namespaces | 178 | 161 | 23 |

The axiom printouts for the actual-Gram upper, ten-prime estimate, same-source lower, intrinsic 252^4 bound and final 163 bound contain only propext, Classical.choice and Quot.sound. This is direct evidence from an error-recovering elaboration run; it is not a successful module build or a clean exported artifact. No claim of independent human review.

## Repair and promotion rule

Change the single comment opener before the second Threshold252 namespace to a module documentation comment /-! ... -/. Verify mechanically that reversing this exact replacement recovers the original file byte-for-byte as returned by the connector. Do not edit any theorem statement, proof body, source guard, cutoff, import or CI workflow. Use the existing single focused 30-minute capped workflow. Promote the actual-field 252^4 result only on a successful exact-head build, all required audits and existing receipt replays. Main remains unchanged.

## Human-reconstruction map

The distinction between the determinant-only cutoff and the finite contraction is essential for Tao's challenge. Freeze D as the actual absolute discriminant, with d as positive squarefree radicand only in the maximal-order transport. In the odd chart the source is D=d. The geometric and arithmetic comparisons use the same integerRectangularTraceGram (ellipsePairs D (Tuned.radius256 D)) D (Tuned.S D) (Tuned.R D) (Tuned.S D), normalized by comparisonScale R S. The source definitions remain unchanged.

1. Phase437Domain252 re-establishes the ellipse count, interpolation positivity, radius, aspect-ratio and capacity guards for D>=252^4. These are geometric/arithmetic statements independent of an assumed global classification.
2. Phase434RowTransport: ordinary jets of the integral unitriangular radial polynomial, including the same trace weights, satisfy the combined band and guarded falling-factorial row bound. The original determinant is preserved.
3. Phase435DiscreteSums and Phase436DiscreteBudget: explicit injective original-row blocks, natural quotient logarithmic certificates and two factorial penalties imply the normalized saving .022839. The uniform upper is .8 log D -1.05807-.022839. No selected determinant is introduced.
4. Phase438.original_source_joint_selection_lower_252: the original replacement prime factor and exact joint odd mass identity yield the lower with the individually directed ten-prime contribution .00444, replacing rather than adding to its earlier coarse estimate. The two envelopes concern the identical Gram.
5. Phase437.no_scalar_overlap_252: the scalar envelopes cannot overlap. Its coarse guard has exact positive margin 86963/2500000000 (Phase439 receipt). The scalar claim is distinct from the universal source theorem.
6. Threshold252.totallyComplex_degree_two_classNumber_one_discriminant_bound_252 uses the odd/even maximal-order return and intrinsic rational algebra equivalence. The even chart is handled separately by the inherited small-radicand theorem. The endpoint does not directly invoke a global nine-field classification.
7. Only AFTER obtaining the determinant cutoff, Threshold252.field_discriminant_abs_le_163_via_252 uses the bounded Phase269 CRT and Phase381 small-domain signed discriminant certificate. The resulting 163 endpoint is the known classification consequence, not a new unconditional determinant-only cutoff of 163.

These are source-level reconstruction instructions, not a fresh transitive proof-reference audit or an external peer review. Independent semantic review #50 and cross-method alignment #51 remain open. No new bound below 252^4 is proposed while this clean build gate is outstanding. No Work mode or extra workflow requested; remaining monthly CI balance unverified.
