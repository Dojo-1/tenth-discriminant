# Phase 532 · How much of the third quartet is already explained?

[Phase 531](../phase531/README.md) detected an ordered loop in synthetic
Gram matrices. Here the loop survives on ordinary polynomial jets. Its
determinant estimate loses badly to retaining eight coordinates intact.
We can move the quaternion average to the **residual** of the last four.

## The experiment

Run `python3 research/phase532/check.py` from the repository root with assertions
enabled. The script extracts the named functions from [the exact verifier](../../tools/verify_exact.py)
and [Phase 531](../phase531/check.py) using Python's syntax tree to avoid
optional libraries and top-level tests. Only run on trusted source.

Use $D=7,11,19,43,67,163$, each with three nested ellipses
$x^2+Dy^2\le D(Y+1/2)^2$ for $Y=1,2,3$. Rebuild the Gram at each stage.
The 24 rows are $Z^rW^s$ in lexicographic order, $0\le r<6$, $0\le s<4$.
Evaluate at $Z=x+y\sqrt{-D},W=\bar Z$ with jet orders 0 and 1 in $Z$
holding $W$ fixed. The two integer channels carry weights $2,2D$.

Under central inversion the order $j$ jet has sign $(-1)^{r+s-j}$.
In a product at equal jet order the two $j$ signs cancel. Opposite
total parities therefore have zero Gram entry. Each parity gives twelve
rows, split in order into three quartets. The two determinants multiply
exactly. Nested ellipses are separate observations and their gains must
never be multiplied together.

## Three comparisons

Write $H$ for the diagonal product. Balance each row by dividing by
$\lfloor10^6\sqrt{G_{ii}}\rfloor$, apply Phase 531 and restore the
squared product of the divisors to obtain $U$. For the projected edges
$a,b,c$ all 36 blocks satisfy

$$
\operatorname{Re}(abc)^2 < |a|^2|b|^2|c|^2.
$$

This strict gap survives independent quaternion frames. The script also
checks that exchanging the first two factors changes the real part in
the chosen chart. That exchange alone is frame dependent.

For each choice of last quartet write the reordered positive Gram as
$\left(\begin{smallmatrix}A&B\\B^T&C\end{smallmatrix}\right)$.
The best two-group bound $P$ is the minimum of $\det A\det C$.
Now remove everything predicted by the first eight rows and measure what
remains in the last quartet's own metric:

$$
S=C-B^TA^{-1}B,\qquad
T=C^{-1/2}SC^{-1/2},\qquad
\tau=\tfrac14\operatorname{tr}(C^{-1}S).
$$

Averaging $T$ over right quaternion units gives $\tau I_4$ by Phase 531.
Equivalently apply arithmetic-geometric mean to its four eigenvalues.
Since $0<T\le I$, the determinant satisfies

$$
\det G=\det A\det C\det T\le\det A\det C\,\tau^4\le\det A\det C.
$$

Call the minimum of the middle expressions $L$. This estimate is invariant
under arbitrary invertible changes within each group after accounting for
the determinant Jacobian. The trace uses rational elimination without
square roots. This is a classical Schur and trace inequality. It does
not isolate any advantage specific to quaternion arithmetic.

## Results and limitations

Every block passed exact checks for $\det G\le L<P<U<H$,
$0.00001<L/P<0.215$ and $U/P>7500000$.
Output columns give $D,Y$, parity, $L/P,U/H,U/P$, strict loop gap and
factor exchange. Only printed ratios use floating point for presentation.

The largest observed $L/P$ was about 0.214768. This measures improvement
over the best tested eight-plus-four split. Computing $S$ already makes its
small determinant accessible. The analytical use would be to bound
$\operatorname{tr}(C^{-1}B^TA^{-1}B)$ from below without inversion at scale.
For example, any real eight-by-four predictor $X$ gives

$$
B^TA^{-1}B\succeq B^TX+X^TB-X^TAX
$$

by expanding $(X-A^{-1}B)^TA(X-A^{-1}B)$. Taking the trace against
$C^{-1}$ preserves this inequality. A sparse predictor built from nearby
monomials would suffice if it gave a uniform positive normalized trace
on enough disjoint blocks. This remains open.

These are small verifier parameters, outside the production field theorem.
No class-number hypothesis was used. No new Lean result or change to the
reported 837,000,000 cutoff follows.