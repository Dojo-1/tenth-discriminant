# Phase 531 · What survives a trip around three frames?

Start with three groups of four vectors. Each group sees the same volume.
Even examining every pair of groups gives identical answers in our two examples.
Yet when the third group arrives the squared volumes separate, **65,536 versus
160,000**. The missing datum is how the three comparisons compose around a loop.

This is a linear algebra lemma and a synthetic experiment. The arithmetic question
is whether the trace-Gram family forces such a loss. The reported Phase 525
cutoff of 837,000,000 stays unchanged.

## A bound on the original matrix

Take any positive definite real Gram matrix. Choose twelve coordinates in
three ordered groups of four. Call the resulting principal matrix $G$.
Alternatively, after earlier groups $A$ have arrived, use the conditional Gram
$G=C-B^T A^{-1}B$ of the next twelve vectors, where $B$ is their cross block
with the past and $C$ their own Gram. This subtracts the part already explained
by the past. Recompute it at each step from the **original** matrix.
The block determinant identity multiplies these conditional determinants,
so disjoint successive steps need no independence assumption. Handle any
remainder by ordinary Hadamard on its conditional Gram.

Identify each quartet with Hamilton's quaternions in order $1,i,j,k$.
Let $R_u$ multiply each quartet on the right by $u$. Form

$$P(G)=\tfrac14\sum_{u\in\{1,i,j,k\}} R_u^T G R_u.$$

The eight signed units form a group and opposite signs give identical
conjugations. Thus every block of the average commutes with right multiplication.
Such a block sends $x$ to $T(1)x$ by linearity, hence is left multiplication.
Symmetry now gives the quaternion Hermitian array

$$
\begin{pmatrix}
x&a&\bar c\\
\bar a&y&b\\
c&\bar b&z
\end{pmatrix}.
$$

Here $x,y,z$ are quarter traces of the diagonal blocks. Orthogonality and
concavity of log determinant give $\det G\le\det P(G)$, strictly unless all
conjugates coincide. Eliminate the first quartet. The remaining diagonal
entries are $y-|a|^2/x,z-|c|^2/x$ and the upper off-diagonal entry is
$b-\bar a\bar c/x$. Eliminating once more gives the real determinant bound

$$
\det G\le
\left(xyz-z|a|^2-x|b|^2-y|c|^2+2\operatorname{Re}(abc)\right)^4.
$$

The fourth power counts real coordinates. No quaternion determinant convention
is needed. Positive semidefinite principal blocks follow by continuity.
For rational inputs every step can use exact fractions. Keep arithmetic
divisibility on the original integral determinant, since averaging and
conditioning can introduce denominators.

## What moves and what stays

Independent left unit frames $s,t,u$ change the edges to
$\bar s a t,\bar t b u,\bar u c s$. The loop becomes $\bar s(abc)s$.
Its real part survives even if each frame depends on earlier samples.
For nonzero edges the normalized product is the unit quaternion describing
the round trip. A zero edge simply contributes zero to the cubic term.
This transport comes from cross correlations. Choosing different quartets
can change the estimate and must be recorded.

With $x=y=z=3$ and $c=k$, compare the two arrival histories.

| First two edges | One quartet | Any pair | Loop | All three |
|---|---:|---:|---:|---:|
| $i,j$ | 81 | 4096 | $-1$ | 65536 |
| $j,i$ | 81 | 4096 | $+1$ | 160000 |

Entries for groups are real Gram determinants. Both matrices already equal
their averages. The best bound using one pair times the remaining diagonal
block is $4096\cdot81=331776$ in both cases. The loop distinguishes them.
A full real Schur calculation also sees this information. Projection can
lose it elsewhere. Adding one to the first diagonal entry gives respectively
$98304\le104976$ and $224000\le234256$ after averaging.

Run `python3 research/phase531/check.py` from the repository root with assertions
enabled. The columns give the three successive determinants followed by
the perturbed determinant and its projected upper bound.

## How to falsify the arithmetic proposal

Fix the field and the evaluation family. Order samples by nested shells with
a fixed tie break. Retain the same integral basis and compare the conditional
bound above with the existing analytic budget on the same samples. Record
both the contribution of the pair norms and the extra loss relative to
replacing $\operatorname{Re}(abc)$ by $|a||b||c|$. A uniform gain from
order requires control of this latter gap on enough blocks. Orthogonal
quartets give zero gain, so dimension alone cannot force it. No such density
estimate, field computation or Lean verification is claimed here.
