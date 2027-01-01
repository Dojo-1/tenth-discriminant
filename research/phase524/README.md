# Phase 524 · Extending the determinant comparison to 841 million

Research branch based on `02c590502e906e5948fc1ecb724d399821c1991d`.

**P**. For a totally complex degree-two number field of class number one,
$|\mathrm{disc}(K)|<841000000$. The [15 axiom audits](https://github.com/Dojo-1/tenth-discriminant/actions/runs/53190408068)
and [Phase 523 regression](https://github.com/Dojo-1/tenth-discriminant/actions/runs/53190407975)
passed at `2b6fa5413fab7050adc1f4cd7a40b4caaeab6720`.

## Why the radius changes

The new interval is $841000000\le D<872000000$. Phase 523 handles
larger parameters. At the new lower endpoint $\sqrt D=29000$, so
the ellipse with the previous radius has no points at heights $\pm69$.
Even the 137 inner rows need more width near the other end of the interval.
Use $\rho=\lceil0.402740 D^{3/4}\rceil$ for both sides of the comparison.

In [the domain proof](../../lean/TenthDiscriminant/Phase524Domain.lean),
put $v=\sqrt D$. At each height $-68\le j\le68$, round
$\sqrt{0.402740^2v-j^2}$ down to six decimals at $v=29000,29530$.
The chord between these values is a lower bound by concavity.
Multiply by $v$ and count integers symmetrically, allowing one unit
of loss per row. The total is at least $0.508929D+30000$, enough for
$M>2R+S$ where $M$ counts all points, $R=\lfloor D/4\rfloor$ and
$S=\lfloor D/112\rfloor$. The separate upper bound gives $M\le58S$.
The widened radius costs 0.00058 in the normalized geometric ceiling.

## How the arithmetic accommodates smaller dimensions

[The arithmetic proof](../../lean/TenthDiscriminant/Phase524Arithmetic.lean)
uses $R\ge210000000$ and $S\ge7500000$. In the column estimate
$5/R\le24\cdot10^{-9}$. The horizontal estimate subtracts
$2/210000000$ for rounding. Recompute the two contributions at each of
the same 13 primes using the existing certified logarithm floors. Truncating
each product at nine decimals gives the following totals.

| Contribution | Sum of rounded terms | Lower bound used |
|---|---:|---:|
| Column | 0.012432709 | 0.012432 |
| Horizontal | 0.016812185 | 0.016812 |

The two lower bounds together improve by 0.000044 over Phase 523.
The [shared geometry lemmas](../../lean/TenthDiscriminant/Phase523Bounds.lean)
use the relaxed dimension requirement. The Phase 523 field statement stays intact.

## The comparison

[The field proof](../../lean/TenthDiscriminant/Phase524Field.lean) bounds the
logarithm of the original integer trace Gram determinant divided by $R^2 S$.
The ceiling is $(89/112)\log D-1.17999$, including the Phase 522 credit.
At the conservative log input $20.55000$ the arithmetic floor exceeds
it by $5487/70000000$. The difference increases with $\log D$.

**M**. Run `python3 research/phase524/check.py` from the repository root.
It checks all 274 endpoint widths, 26 prime contributions, and the gap.
The calculation alone does not establish a field theorem.

**R**. At 840 million both dimension requirements still hold, but
substituting $\log(840000000)$ in the same affine comparison gives a
gap of approximately $-0.000145$. A smaller radius on the shorter
interval could reduce the ceiling. It would require a new count.
