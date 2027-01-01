# Phase 521. How often do we pay for a shared column?

Starting from [Phase 520](../phase520/determinant.md) at `5a474608ce8a018a7702e116a8846a014e16745c`,
read [Phase521Transport.lean](../../lean/TenthDiscriminant/Phase521Transport.lean)
from `affine` to `ellipse_det`.

Take a real feature matrix $F$ and hold all but one column fixed.
If the remaining column is $v$, its contribution to the Gram is $vv^T$.
Write $A$ for the Gram with that column zeroed. Then

$$\det(A+t vv^T)=t\det(A+vv^T)+(1-t)\det A.$$

To see why, put $v$ to the right of $A$ and append the last row
$(-t v^T,1)$. The Schur complement of the bottom-right 1 gives
the left side. The last row is affine in $t$, and the determinant
is linear in that row. This works even if $A$ is singular.

Dividing one column by 32 takes $t=1/1024$. Since $\det A\ge0$,
restoring the column costs a factor of at most 1024. Induction over
the shared set $P$ pays once per column. A row of squared length $d$
with energy $e$ in those columns now has squared length
$d-(1023/1024)e$. The theorem `transport` applies Hadamard to these
new lengths, allowing any verified upper bounds on them.

For the Phase 519 ellipse, take any $n$ degrees at least $m+2S$.
Each normalized ordinary jet has $d=1$ and $e\ge0.981$ on the same
at most 2748 real coordinates. The theorem `ellipse_det` gives

$$\det(VV^T)\le1024^{2748}50^{-n}.$$

**P**. [Focused Lean CI](https://github.com/Dojo-1/tenth-discriminant/actions/runs/53166598814) passed at `003ec32290c25ca1b0b1d653b36c3728a844d3b1`. All 14 audited declarations used only the permitted axioms `propext`, `Classical.choice` and `Quot.sound`. The exact controls also passed. The application uses conjugate exponent
zero. **R**. The full integer trace Gram comparison still requires the assembly described below. Production imports unchanged.

## Checks

[First build](https://github.com/Dojo-1/tenth-discriminant/actions/runs/53162281612) at `eea9cdf6f2f7ff693b3de5f360cd4d533daa3938` failed at lines 100 and 138. The pinned library uses a different spelling of the insertion lemma and the ellipse box needed namespace qualification. No mathematical statement changed in the repair.

[Graded scaling](../../lean/TenthDiscriminant/Phase521Graded.lean) also tests the Phase 515 transformed polynomial. For high rows `graded_jet` retains a factor of seven per derivative step in the envelope.

[Second build](https://github.com/Dojo-1/tenth-discriminant/actions/runs/53164231004) at `5a3023f3fb4c2a3111ac2a9f9fd21aa25570bc35` failed in `budget` at line 142. The auxiliary inequality charged 58 instead of 580 after clearing the denominator 10. The repair strengthens the intermediate estimate to $103S+580(k+1)\le200S$. The endpoint is unchanged.

[How graded scaling applies after mixing](graded.md) gives the proposed full comparison and its remaining proof obligations.
