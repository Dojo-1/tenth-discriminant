# Phase 516. Between two fourth powers

A cutoff need not be a fourth power. The class number argument uses a
whole number of columns $S=\lfloor D/112\rfloor$. The estimates we
inherit from [Phase 515](../phase515/README.md) require at least 7,800,000
columns. The smallest integer D meeting that requirement is exactly
$112\times7{,}800{,}000=873{,}600{,}000$. One less loses a column.
This is a limit of the current estimates. It says nothing about optimality
of the underlying determinant method.

## How to reach the column threshold

At $171^4$ the two old lines miss by about 0.00443. Even at our new target,
keeping the old radius gives too little room. We reduce the radius coefficient
from 0.402510 to 0.402500. A smaller ellipse shortens the vectors but also
risks losing too many lattice points.

For example, the new lower endpoint has $29556 < \sqrt D < 29557$.
The table starts at 29556, rounding outwards so the whole interval is
covered. At the top we keep 29929, the square of 173. The interpolation
weights have denominator $29929-29556=373$. The extra million in
`chord` converts table units back to real widths. Each of the 139 rows
has a concave scaled half-width. Its endpoint chord stays inside the
ellipse, including at the non-square lower endpoint.

[Domain](../../lean/TenthDiscriminant/Phase516Domain.lean) checks both
tables and the interpolation. [Field](../../lean/TenthDiscriminant/Phase516Field.lean)
uses the same arithmetic floor and Gram saving as Phase 515. The improved
geometric ceiling subtracts 1.04732 instead of 1.04729 before that saving.
At the conservative log bound 20.58813 the margin is
$10177427/700000000000$. The lemma `scalar_separation` certifies 0.00001.
The arithmetic line rises faster, so checking the lower endpoint suffices
for this last comparison. The older theorem covers D at least $173^4$.
This is an intermediate bound, independent of the final classification.

## Where the shell mass comes from

Imagine splitting one unit of squared row norm by derivative order, highest
first. If each next order carries at most 0.018 times its predecessor,
summing these inequalities charges at most 0.018 to all lower orders combined.
If at most D discarded points cost at most $1/D^2$ each, the additional
loss is at most 0.001 for D at least 1000. At least 0.981 remains, enough
for the previous 0.98 projection criterion.

[Concentration](../../lean/TenthDiscriminant/Phase516Concentration.lean)
formalizes this accounting. Read `derivative_tail`, `excluded_mass`,
`shell_mass`, then `energy_from_decay`. The latter accepts the aggregate
excluded mass bound. Applying these lemmas to all actual jet rows still
requires proving their decay, spatial loss and shell size estimates.
The [replay](replay.py) tests radius ratios and shell thickness on 1,119
samples. Those checks do not prove the missing uniform bounds. This line
is separate from the field proof.
