# Phase 444 CI repair — radial cast order

Failed run: https://github.com/Dojo-1/tenth-discriminant/actions/runs/49542077218 (job 152533648950, head fc71d32d7ff15d6c682e519e81786e4497329e30).
The first actual Lean error is Phase443TangentBudget.lean:347:8. The target contains the real cast of the natural product 499999*(i-64). The old proof attempted Nat.cast_sub before exposing the subtraction through Nat.cast_mul. The subsequent sorryAx report is a consequence of this error. The log shows standard axioms for affine_tangent_loss, short_row_log and short_sum_lower; Phase444 was not reached. The Node 20 deprecation warning was not the cause of the failed build.

Repair only the hz subproof of radial_prefix_lower: cross-multiply the two positive denominators, rewrite Nat.cast_mul before Nat.cast_sub hi, and normalize the remaining field identity. All definitions, statements, finite witness tables, remaining proofs, source guards and workflows remain unchanged. Exact independent integer cross-products checked for all 1536 radial band indices i=64..1599, including the zero numerator at i=64. This is a finite arithmetic check, not a local Lean build.

Promotion requires the new exact-head focused job to pass all existing namespace audits and receipt replays. No new phase or cutoff, no Work mode, no main write. The Phase445 staging branch is left untouched until the repaired geometry passes. Remaining monthly CI balance unverified.
