# Phase 519. How thick must the shell be?

Start from [Phase 518](../phase518_gram/README.md) at `97b3dbbae2a873ba9a63a77fd8659c18646636e6`.
The previous scan paid 30 units of radial deficit because $D<2^{30}$.
But the exponential decay uses a natural logarithm. We can pay 21
because $30\log 2<21$. Keeping fewer columns strengthens the Gram bound.

## One interval, seventy heights

For $873600000\le D<173^4$ let $S=\lfloor D/112\rfloor$,
$\rho=\lceil161D^{3/4}/400\rceil$ and $t=21\rho^2/S$.
Retain precisely the lattice points satisfying
$\rho^2-t<x^2+Du^2\le\rho^2$. Equality at the inner edge is discarded.

**M**. Run `python3 research/phase519/certificate.py` with assertions enabled.
The first two integer comparisons bound the unrounded squared radius divided
by $D$ between 4788 and 4849. Rounding up adds at most $4200001<D$
to the square. Thus $4788D\le\rho^2\le4850D$, so $|u|\le69$.
Since $112S\ge D-111$ and $D/(D-111)$ decreases,
$t\le T=11407202<D$.

At height $u$ write $a=\rho^2-Du^2$ and $b=(4787-u^2)873600000$.
Then $a-t>b>0$. On the positive half-axis the retained interval has length

$$\sqrt a-\sqrt{a-t}=\frac{t}{\sqrt a+\sqrt{a-t}}<\frac{T}{2\sqrt b}.$$

An interval of this length contains at most $w$ integers whenever
$4bw^2\ge T^2$, since $w+1$ integers span at least $w$.
The script checks both sides of the minimal integer choice at each height.
There is no point with $x=0$. Counting signs gives
$2w_0+4\sum_{u=1}^{69}w_u=1374$. This is an upper bound.
The previous measured maximum of 1812 concerned a wider shell.

## What the rows tell us

Use $m=S-1$, $N=\lceil2S/172\rceil\ge90698$ and degrees
$m+2S+172i$ for $0\le i<N$. Divide the Phase 518 inequality by
$2HN$ where $H$ counts retained points. The boundary point guarantees $H>0$.
For the normalized counting-measure Gram this yields

$$\frac1N\sum_i\sum_{j\ne i}G_{ij}^2
\ge \frac{0.981^2\cdot90698}{2\cdot1374}-1>30.$$

The denominator is the number of rows. Dividing by the number of ordered
pairs instead would give a much smaller statistic. The same constants
fall short of 31. No determinant saving for the integer trace Gram follows.

**R**. [Lean source](../../lean/TenthDiscriminant/Phase519Ellipse.lean)
uses the complex points $x+iu\sqrt D$ in the bounding rectangle, filtered
by norm. **P**. Lean verified the conditional Gram inequality. The shell hypothesis still needs a Lean proof
relating the norm filter to the integer widths above. Production imports unchanged.

## Independent check of the narrower shell

**M**. From this directory run

```sh
g++ -O3 -std=c++17 scan.cpp -o /tmp/scan519 && /tmp/scan519
python3 witness.py
```

The [scan](scan.cpp) checked all 22,145,041 integers with assertions enabled.
Its first maximum and smallest ratio both occur at $D=874021204$.
There $N=90742$ and $H=1282$. The [recount](witness.py) subtracts
two complete ellipse counts at that point, $444955021-444953739=1282$.
The scan would give a bound above 33 per row. The theorem uses the
weaker 30 so that its counting obligation can be discharged with just
70 width checks and a proof that they cover the shell.

## Verification history

[First run](https://github.com/Dojo-1/tenth-discriminant/actions/runs/53143961106)
at `aeaa39fcc8939aa2dcd7cfc16d2c07cd218cdff8` failed in `box_count` at line 39.
The arithmetic tactic left the product by `Int.toNat 139` opaque.
Consequently the dependent Gram endpoint was unverified. The retry
reduces this constant explicitly with the same hypotheses and audit.

[Retry passed](https://github.com/Dojo-1/tenth-discriminant/actions/runs/53146155671) at `c6c94a99d8d14f49c708a59e97705152bcb85d51`.
The integer checks and all three axiom audits passed. The audit allows
only `propext`, `Classical.choice` and `Quot.sound`. The focused build
covers the Phase 519 dependency chain. It does not rebuild the full root.
