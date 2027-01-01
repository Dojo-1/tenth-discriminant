# Phase 522 · From ordinary jets to the normalized ceiling

Base `a74b1ec91d18217b15ff5732e652d75370eb045d`. Research branch only.

**S**. [Lean source](../../lean/TenthDiscriminant/Phase522.lean) implements the
[Phase 521 derivation](../phase521/graded.md). For each point and derivative
order, take the real and imaginary parts of the mixed jet times $\sqrt2$.
Their Gram equals the congruence by the unit determinant row matrix.
Only the auxiliary features are scaled. The log determinant on the left
is that of the original integer matrix.

**M**. Run `python3 research/phase522/check.py` for small index controls
and a rational lower bound on the credit. **R**. Lean verification pending.
Local mathlib cache retrieval returned HTTP 403. The focused workflow
builds the pinned dependencies and checks seven endpoints.
