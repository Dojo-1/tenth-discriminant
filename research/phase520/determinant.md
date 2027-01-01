# A determinant consequence for the original rows

**S · paper argument, outside the Lean audit.** The correlation mean
throws away information we can use directly. Every high row puts most
of its mass in the same columns. Make those columns cheaper, apply
Hadamard, then pay to restore them using Cauchy–Binet.

Use exactly the [Phase 516 source](../../lean/TenthDiscriminant/Phase516Field.lean)
on $873600000\le D<173^4$. Write $R=\lfloor D/4\rfloor$,
$S=\lfloor D/112\rfloor$, $m=S-1$, and $A$ for the original
[integer trace Gram](../../lean/TenthDiscriminant/IntegerTraceGram.lean).
Let $K=(R-3S+1)S$. The claim is

$$\det A\ \le\ 1024^{2748}50^{-K}\prod_i A_{ii}
\ <\ 49^{-K}\prod_i A_{ii}.$$

## Which matrix?

The defining rectangle has $0\le r<R$ and $0\le s<S$. The ellipse
agrees with Phase 519. Indeed $Dy^2\le\rho^2\le4850D$ forces
$|y|\le69$, and $\rho\ge1000$ ensures the converse box inclusion
for points satisfying the norm filter. Each jet has complex value
$(r)_h z^{r-h}\bar z^s$ for $h\le r$ and zero otherwise.
For integer coordinates $(a,b)$ its real feature pair is
$(\sqrt2 a,\sqrt{2D} b)$. Ordinary dot products therefore reproduce
the factor $2(aa'+Dbb')$ exactly. Write $A=FF^T$ for these real rows.
The boundary point at order zero guarantees every diagonal is positive.

## Why all conjugate exponents work

For $r\ge m+2S$, first take $s=0$. The Phase 517 successor estimate
costs at most 0.018 of total squared energy below order $m$. At the
top order the discarded fraction is at most $1/D$ by the same
boundary comparison as in [Phase 517](../phase517_shell/README.md).
The Phase 519 logarithm guard justifies using 21.

Now multiply squared terms at each point by $|z|^{2s}$.
The successor estimate is pointwise and so survives summation.
At top order, the ratio of each discarded term to the boundary term
acquires a factor $(|z|/\rho)^{2s}\le1$. Hence the discarded fraction
remains at most $1/D$. The retained top coordinates carry at least
$0.982(1-1/D)>0.981$ of every such row. There are exactly $K$ of
these rows. This step uses the full degree interval, with no stride.

## Pay once per real column

Let $P$ contain the two real columns per retained top-order point.
By the shell count $|P|\le2748$. Divide those columns of $F$ by 32
to obtain $B$. Each high row's squared length becomes at most
$(0.019+1/1024)A_{ii}<A_{ii}/50$. Other squared lengths cannot
increase. Hadamard gives $\det(BB^T)\le50^{-K}\prod_i A_{ii}$.

In the Cauchy–Binet sum each squared maximal minor is multiplied by
$1024^{-|P\cap J|}$ for its chosen column set $J$. Every term is
nonnegative, so $\det A\le1024^{2748}\det(BB^T)$.
Finally $(50/49)^{49}>2$ by the binomial theorem and
$K\ge25S^2>49\cdot10\cdot2748$. This proves both inequalities.

## What is still missing?

The reference product is the diagonal product **before** the row
operations used in [Phase 515](../../lean/TenthDiscriminant/Phase515Geometry.lean).
The proof gives no permission to subtract this saving from that
transformed estimate. One would have to prove concentration for
the transformed rows or compare the complete competing ceilings.
No field cutoff improvement follows here.

**M**. Run `python3 research/phase520/transport.py` for three small weighted
Gram examples and six exact minor expansions. Dropping the restoration
cost fails on the identity. The examples test the scaling algebra only.
