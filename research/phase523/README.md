# Phase 523 · Using the determinant saving below 873,600,000

Research branch based on `4416b18981738030948b7475e454f3f6500ccc89`.

**P**. [Lean CI](https://github.com/Dojo-1/tenth-discriminant/actions/runs/53184654144)
passed all 12 axiom audits at `b50f51623d01e4617babb62376e0543c40f16102`.
For a totally complex number field $K$ of degree two and class number one,
the absolute field discriminant satisfies $|\mathrm{disc}(K)|<872000000$.

## Where the old argument stopped

Write $D$ for the odd discriminant parameter. With $R=\lfloor D/4\rfloor$
and $S=\lfloor D/112\rfloor$, the old requirement $S\ge7,800,000$ first
fails at $873,599,999$. [The new bounds](../../lean/TenthDiscriminant/Phase523Bounds.lean)
use $S\ge7,785,000$ and retain $R\ge218,000,000$. At $D=872,000,000$
we have $S=7,785,714$ and $R=218,000,000$. Reducing $D$ by one more
would break the latter inequality. This is the reason for the new endpoint.

## Counting the same points

[The domain proof](../../lean/TenthDiscriminant/Phase523Domain.lean)
uses the same radius $\lceil0.4025 D^{3/4}\rceil$. Put $v=\sqrt D$.
For each integer height $j$ from $-69$ through $69$, the allowed horizontal
half-width is at least $v\sqrt{0.4025^2v-j^2}$. The square root is
concave in $v$. Round it down to six decimals at $29,529$ and $29,929$
and interpolate linearly. Multiplying by $v$ gives an inner half-width
throughout the interval. Twice that width minus one pays for integer
rounding in each row. Summing yields
$M\ge0.508929D+30,000>2R+S$, enough for positive definiteness.
A separate upper estimate gives $M\le58S$ for the column restoration.

## Comparing the two sides

[The field proof](../../lean/TenthDiscriminant/Phase523Field.lean)
uses the logarithm of the original integer determinant divided by $R^2 S$.
The Phase 522 credit lowers its upper bound to
$(89/112)\log D-1.18057$. Under class number one the arithmetic lower
bound has slope $0.999997$ in $\log D$. At the conservative log input
$20.5862$ the difference is exactly $281687199/35000000000>0.008$.
Without the credit of $0.00843$ this difference is negative.
Phase 514 handles $D\ge173^4$. The even chart is handled separately
before passing to the absolute field discriminant.

**M**. Run `python3 research/phase523/check.py` from the repository root
to reconstruct all 278 endpoint widths and check the rational comparison.
**R**. The next interval requires new arithmetic estimates below
$R=218,000,000$ and a fresh capacity check. The production import list
remains unchanged.
