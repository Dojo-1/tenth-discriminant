# Phase 518. Which coordinates carry the energy?

[Phase 517](../phase517_shell/README.md) kept at least 98.1% of the squared
energy in one derivative order on a shell. Why does that force correlations
between different rows? Every row uses the **same** small set of real columns.
If the shell depended on the degree, the dimension argument could fail.

## Reconstruct the matrix

Read [Phase518Gram.lean](../../lean/TenthDiscriminant/Phase518Gram.lean)
with a point $z_a$, a degree $r_i$ and an order $h=m-j$ in mind.
The two entries for $(j,a)$ are the real and imaginary parts of
$(r_i)_h z_a^{r_i-h}$. For example, at $3+4i$ with degree three and
order two the entries are 18 and 24. Their squared sum is 900, exactly
$6^2 |3+4i|^2$. The lemma `pair_energy` proves this for all orders.

Sum those squares over all points and orders to get $E_i$.
The derivative of order zero at the boundary contributes a positive
term, so `energy_pos` allows division by $\sqrt{E_i}$. The resulting
matrix $V$ has unit row norms by `unit_diagonal`.

Let $Q$ contain the discarded points. The columns for $j=0$ outside
$Q$ number exactly $2H$ where $H$ counts the retained points.
The lemma `projected` divides the retained energy by the **full**
row energy. Renormalizing after projection would erase the loss.

## What follows

**P**. For $D\ge873600000$, use $S=\lfloor D/112\rfloor$ and the
Phase 516 radius $\rho$. Assume $r_i\ge m+2S$, all moduli at most
$\rho$, one attaining it, $|Q|\le D$, $H>0$, and
$S(\rho^2-|z_a|^2)\ge\rho^2\log D$ for each discarded point.
With $N$ rows and $G=VV^T$, `gram_bound` applies the Phase 514
projection inequality to give

$$(0.981N)^2\le 2H\left(N+\sum_{i\ne j}G_{ij}^2\right).$$

The sum counts ordered pairs. The theorem needs no assumption on the
signs of the correlations. Each diagonal entry contributes one.

**M / R**. For spacing 172 on the Phase 517 interval, the
[exhaustive scan](../phase517_shell/scan.cpp) found $N\ge90698$
and $H\le1812$. Substitution gives mean off-diagonal energy at least
$0.981^2\cdot90698/3624-1>23$. This numerical application still needs
the concrete ellipse instantiation and a Lean certificate for the counts.
The matrix here uses normalized monomial features with counting measure.
No determinant saving for the original integer trace Gram follows.

## Checks

[Focused CI](https://github.com/Dojo-1/tenth-discriminant/actions/runs/52539364860)
passed at [5a9baa08322826ce5684a9fd41b840e3ae624281](https://github.com/Dojo-1/tenth-discriminant/commit/5a9baa08322826ce5684a9fd41b840e3ae624281).
All six theorems passed the [axiom audit](../phase518/audit.py)
allowing only `propext`, `Classical.choice` and `Quot.sound`.
Production imports are unchanged.

Run `python3 research/phase518_gram/replay.py` from the repository root.
The independent check uses Gaussian integer multiplication and exact
rational squared correlations on 80 small rows, including the origin
and order zero. It tests the coordinate conventions using the actual
minimum projected share in each example. These examples do not test
the large-discriminant threshold.
