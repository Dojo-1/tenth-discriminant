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

## Reconstructing the bound

Let $Q$ be the original ellipse, $M=|Q|$, $k=\lfloor S/6\rfloor$,
and $N=(R-8S)S$. Write $B_i$ for the Phase 515 bound on the squared
norm of mixed row $i$. The proof uses the following chain.

1. `factor` expands both sides entrywise. Pairing real and imaginary
   coordinates gives the trace form, including its factor of two.
2. At depth $h=S-1-j$, divide each coordinate by $7^{(k-h)_+}$.
   For $r\ge8S$, the transformed derivative already contributes
   $7^{-h}$ relative to its envelope. Since $h+(k-h)_+\ge k$, the
   squared norm is at most $B_i/49^k$. For other rows the scaling
   can only decrease the norm.
3. `cost` counts both coordinates for each point and reverses the
   derivative order. Restoration costs $2M\sum_{a=1}^k a=Mk(k+1)$
   powers of 49. `savings` counts $Nk$ powers saved by the high rows.
   With $M\le58S$ and $N\ge20S^2$, Phase 521's budget gives

$$
\log\det A+\tfrac{17}{10}S^3\log49\le\sum_i\log B_i.
$$

4. The geometry proof now accepts any quantity below this sum.
   [The row comparison](../../lean/TenthDiscriminant/Phase515Gram.lean)
   and [the normalization](../../lean/TenthDiscriminant/Phase515Geometry.lean)
   retain the previous theorem statements. Divide by $R^2 S$.
   Using $R/S\le28.000004$ and $\log49\ge3.89$, the extra credit is at least
   $1.7\cdot3.89/(28.000004)^2>0.00843$.

The target for [the original source value](../../lean/TenthDiscriminant/Phase516Field.lean)
is therefore $\frac{89}{112}\log D-1.18057$, previously
$\frac{89}{112}\log D-1.17214$. The proof uses $873600000\le D<173^4$.
Extending the dimension, radius and counting estimates below the lower
endpoint is a separate task. No smaller field cutoff follows here.

## Verification history

[1216af6e](https://github.com/Dojo-1/tenth-discriminant/actions/runs/53177995531)
failed in Phase522 after the prerequisites built. The errors included a
namespace collision, an extra sum rewrite, dependent rewriting in the
row count and normalization of the determinant cast inside the log.

[12d6cfde](https://github.com/Dojo-1/tenth-discriminant/actions/runs/53181519053)
failed on opposing power rewrites and an ambiguous diagonal name in
`assembly`. Five independent endpoints passed their axiom prints.
