# Phase 517. Where does the energy of an ordinary jet go?

Fix the [Phase 516 ellipse](../phase516/README.md), with radius $\rho$,
$S=\lfloor D/112\rfloor$ and $D\ge873600000$. We want to know whether
high degree rows can occupy nearly disjoint directions. Two different
concentrations matter. They may use the same derivative order and still
live on different points. We need both coordinates at once.

## From the falling factorial to the shell

Read [Phase517Jets.lean](../../lean/TenthDiscriminant/Phase517Jets.lean)
starting with `adjacent`. Write $J_h(x)=((r)_h x^{r-h})^2$ for the
squared magnitude of the ordinary derivative at modulus $x$.
When $r\ge m+2S$, for every $h<m$ we have

$$ (r-h)^2 J_h(x)=x^2 J_{h+1}(x),\qquad
J_h(x)\le (17/128)^2 J_{h+1}(x). $$

The identity survives at zero. The inequality uses $64\rho\le17S$
and $r-h\ge2S$. Sum first over points with fixed nonnegative weights,
then over orders. The lower orders together cost at most 0.018 times
the entire sum because their successors occur only once each. This is
`top_share`. A divided derivative would change the recurrence.

Now use counting measure. Suppose one point has modulus $\rho$ and
at most $D$ points are discarded, each satisfying
$S(\rho^2-x^2)\ge\rho^2\log D$. Put $y=x^2/\rho^2$.
Then $y^{r-m}\le\exp(-(r-m)(1-y))\le D^{-2}$.
The boundary point alone bounds the cost of the entire discarded set
by $1/D$ times the top energy. Hence the retained top order carries
at least $0.982(1-0.001)=0.981018$ of the total. The statement
`shell_share` rounds down to 0.981 and works without normalizing the row.

## The sample missed the worst case

**M**. For $873600000\le D<173^4$, take $m=S-1$, degrees
$r=m+2S+172j$ with $0\le172j<2S$, and $N=\lceil2S/172\rceil$.
Set $\delta=\lceil30\rho^2/S\rceil$. Since $D<2^{30}$, discarding
$x^2\le\rho^2-\delta$ meets the logarithmic test. The point
$(\rho,0)$ supplies the boundary value. A bounding rectangle gives
fewer than $D$ points. At height $u$ put $a=\rho^2-Du^2$.
The number retained is exactly

$$2(\lfloor\sqrt a\rfloor-\lfloor\sqrt{a-\delta}\rfloor).$$

The [scan](scan.cpp) checks that the inner radicand stays nonnegative
through height 69 and that height 70 is empty. It corrects every
floating root by integer comparisons. Run from this directory with
assertions enabled.

```sh
g++ -O3 -std=c++17 scan.cpp -o /tmp/scan && /tmp/scan
python3 replay.py
```

| Search | Largest H | First D attaining it | N there |
| --- | ---: | ---: | ---: |
| 1,119 samples | 1,780 | 874,976,399 | 90,841 |
| All 22,145,041 integers | 1,812 | 873,600,265 | 90,698 |

[Python](replay.py) independently reproduces the full scan witness by
subtracting two ellipse counts. The worst ratio $N/H$ occurs there too.

**H / R**. To apply [Phase 514](../phase514/README.md), identify the
normalised real and imaginary features with the scalar squares above,
using two coordinates per retained point. Conditional on that identification
and the scan, the lower bound for mean ordered off-diagonal squared
correlations is at least

$$0.981^2\frac{90698}{2\cdot1812}-1
=\frac{13943369663}{604000000}>23.$$

The next formal step is to prove that identification and supply a checked
shell count. This calculation concerns correlations within a single
matrix. It gives no new field cutoff and no cross-scale estimate.

## Verification record

The [first run](https://github.com/Dojo-1/tenth-discriminant/actions/runs/52531530026)
on `290e46e16ea8dea431ac605df7db084f285126df` was cancelled when the
spatial comparison was added. It supplies no proof evidence.

**P**. [Focused Lean and axiom audit](https://github.com/Dojo-1/tenth-discriminant/actions/runs/52531713975)
passed on [5efbb003f4bc65ba6e119e6322c3ea8a1a3bc770](https://github.com/Dojo-1/tenth-discriminant/commit/5efbb003f4bc65ba6e119e6322c3ea8a1a3bc770).
All six declarations passed the [audit](../phase517/audit.py) allowing
only `propext`, `Classical.choice` and `Quot.sound`. This was a focused
module build. The production root was unchanged. The scan and Python
replay were run separately and are computational evidence.
