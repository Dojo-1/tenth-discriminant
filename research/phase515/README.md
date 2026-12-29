# Phase 515. What did rounding cost us?

The previous proof excludes absolute discriminants at least $173^4$.
This phase deals with the interval $172^4 \le D < 173^4$.
The target is a strict determinant-stage bound of $875213056$ for totally
complex quadratic fields of class number one. The final classification is unchanged.

## Why keep the exact factor?

The [Phase 514 rotation](../phase514/README.md) makes a change of rows
with diagonal entries one. It preserves the determinant. The length bound
for a row of degree $s$ contains a factor raised to the power $s$.
Even a small rounding error in that factor accumulates.

Write $C(k)=k^k/(k+1)^{k+1}$. In the first section the old estimate
uses $C(1)/2=1/8$. The rotation gives $C(3)=27/256$.
For degree four, the ratio of the two bounds from this factor alone is
$(27/32)^4$, about 0.507. The other costs of the proof still apply.

[Jet](../../lean/TenthDiscriminant/Phase515Jet.lean) keeps $C(2k+1)$.
[Gram](../../lean/TenthDiscriminant/Phase515Gram.lean) lets each row
choose its section while preserving the original integer determinant.
[Geometry](../../lean/TenthDiscriminant/Phase515Geometry.lean) separates
the saving on entry into a band from the smaller savings on subsequent steps.

To understand the rational check, suppose $x/y \le (1-a/128)^{128}$
with $x,y>0$ and $0\le a\le1$. Taking logs and using
$\log(1-u)\le-u$ gives $\log x+a\le\log y$.
The lemma `ratio_saving` proves that implication once. The lemmas
`first_saving` and `step_loss` check ratios for the 12 starting bands
and the 35 adjacent steps. The increments telescope, so no saving is counted twice.

## From rows to fields

[Domain](../../lean/TenthDiscriminant/Phase515Domain.lean) uses radius
$\lceil 0.402510 D^{3/4}\rceil$ and 139 horizontal rows. Their real
half-widths after scaling are concave in $\sqrt D$. A chord between
two certified endpoint widths fits everywhere between them. The 1,035
boundary samples in the replay are an additional check.

[Arithmetic](../../lean/TenthDiscriminant/Phase515Arithmetic.lean) adjusts
the horizontal rounding allowance for the smaller row count. The column
allowance still suffices. In millionths of the common scale, the geometric
saving is $63843+35170+1480+24340-13=124820$.
The terms come from the earlier band estimate, the new rotation savings,
the terminal rows, the radial and factorial penalties, and the cost of the
binomial prefactor.

Start with `scalar_separation` in [Field](../../lean/TenthDiscriminant/Phase515Field.lean).
At $\log D=20.5899$, the lower line exceeds the upper line by
$24361121/70000000000$, about 0.000348. The difference increases with
$\log D$. Lean asks only for 0.00030. In the odd case, class number one
would put the same normalized log determinant between these lines. That
is impossible. Phase 514 covers larger D and the earlier even case still applies.

## How far apart can the rows be?

This is a separate question. For the test ellipse $D=t^4$, let $L$ be
the bit length of $D$, $H$ the number of shell points, $g$ the row spacing
and $N$ the number of rows. The [energy proof](../../lean/TenthDiscriminant/Phase515Energy.lean)
starts from two estimates, $H^2\le22^2t^2L$ and $t^4\le57gN$.
Four times the shell size is at most the number of rows whenever

$$ (5016g)^2 L \le t^6, \qquad 5016=4\cdot22\cdot57. $$

Indeed $4H\le88t\sqrt L\le t^4/(57g)\le N$.
Each point supplies two real coordinates. If at least 98% of each unit
row's squared norm lies on them, the mean sum of squared off-diagonal
correlations is at least 0.9. Recurrence then prevents summability by
[Phase 514](../../lean/TenthDiscriminant/Phase514Energy.lean).

At $t=172$, spacing 172 leaves 90,866 rows and 1,740 shell points.
The conditional lower bound improves to 24. The sufficient spacing test
reaches 185 here and 16,344 at $t=800$. No conclusion follows for gaps
above this sufficient threshold. The statistic measures correlations within
each matrix, not inner products between different scales.

The shell and mass estimates remain hypotheses in Lean. The [shell replay](shell.py)
checks the integer estimates at both linear spacing and the largest
certified gap for each integer scale from 172 through 800. The
[analytic shell argument](../phase514/README.md) uses the common radius
upper bound $0.404t^3$, which still holds here. This research line is
independent of the field theorem.
