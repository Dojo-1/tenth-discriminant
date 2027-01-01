# Phase 525 · A smaller ellipse and a better choice of derivative depth

Research branch based on `65a719d04a39adce4cec8fd7e98d9f76a2ef7b11`.

**P**. For a totally complex degree-two number field of class number one,
$|\mathrm{disc}(K)|<837000000$. The [18 axiom audits](https://github.com/Dojo-1/tenth-discriminant/actions/runs/53191536654)
and the [Phase 523](https://github.com/Dojo-1/tenth-discriminant/actions/runs/53191536618)
and [Phase 524](https://github.com/Dojo-1/tenth-discriminant/actions/runs/53191536560)
regressions passed at `aff733217b28fcf232ff8f4be756869b560faca8`.

## How the count enters twice

Use $R=\lfloor D/4\rfloor$, $S=\lfloor D/112\rfloor$ on
$837000000\le D<841000000$. Phase 524 handles the upper interval.
For both sides of the comparison take
$\rho=\lceil0.402460D^{3/4}\rceil$. Write $M$ for the number of
lattice points in that ellipse.

[The domain estimates](../../lean/TenthDiscriminant/Phase525Domain.lean)
place $v=\sqrt D$ between 28,930 and 29,000. For each of the 137
heights $j=-68,\ldots,68$, use a chord between inward-rounded values of
$\sqrt{0.402460^2v-j^2}$. Multiplying by $v$ gives an inner half-width.
After allowing for integer rounding, the total is at least
$0.508929D+4000>2R+S$. A separate padded area estimate gives
$M\le0.514D$. Since $D\le112S+111$ and $S\ge7470000$, this implies
$5M\le288S$.

* [Arithmetic](../../lean/TenthDiscriminant/Phase525Arithmetic.lean) uses
  $S/M\ge5/288$ in the column selection estimate. Recomputing the 13
  prime contributions raises the column lower bound from 0.012432 to
  0.012519. The horizontal bound remains 0.016812 with $R\ge209000000$.
* [Geometry](../../lean/TenthDiscriminant/Phase525Field.lean) pays
  $Mk(k+1)$ powers of 49 to restore scaled columns and saves $Nk$ powers
  on $N=(R-8S)S\ge20S^2$ rows. For $x=k/S$ the leading lower estimate
  after division by $S^3$ is $20x-57.6x^2$. Its maximum occurs at
  $25/144$. The theorem `budget` accounts for the linear term and the
  floor in $k=\lfloor25S/144\rfloor$, proving a net exponent of at
  least $1.736S^3$. The [shared assembly](../../lean/TenthDiscriminant/Phase523Bounds.lean)
  applies this budget to the original integer trace Gram.

## Numerical comparison

The normalized geometric ceiling is $(89/112)\log D-1.18084$.
The arithmetic lower bound under class number one has the larger slope.
At the conservative input $\log D=20.54530$ the difference is
$3515487/70000000000>0.00005$. Either reverting the column estimate
or reverting the normalized determinant credit from 0.00861 to 0.00843
would lose the separation at this input.

**M**. Run `python3 research/phase525/check.py` from the repository root.
It recomputes 274 endpoint widths, 26 prime contributions and the rational
gap, then tests the floor budget across complete residue periods.
At $v=29000$, changing 0.402460 to 0.402459 would leave only 3394.968
points above the linear baseline in this rounded count, below the chosen
4000 allowance. This sensitivity check does not rule out a different count.

**R**. At $D=836640000$ the dimension requirement still holds but the
same affine lines miss separation by about 0.000031. Below that value
the current lower bound on $S$ would also require revision.
