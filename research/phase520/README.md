# Phase 520. How many points fit on a row?

[Phase 519](../phase519/README.md) at `c2ed52b9ef840e24733981a9b062af96714c6ba0` used
a shell bound as an input. [The proof](../../lean/TenthDiscriminant/Phase520Shell.lean)
starts with the very same filter. Its points have integer coordinates
$(x,y)$ and complex value $x+iy\sqrt D$.

For $873600000\le D<173^4$ the squared radius lies between
$4788D$ and $4850D$. Put $q=x^2+Dy^2$. The strict complement of
the discard inequality and $112S\ge D-111$ give

$$0\le \rho^2-q<11407202,\qquad q>4787D.$$

## Count differences instead of taking square roots

At height $y$ suppose $|y|\le u$ and choose integers $L,w$ with

$$L^2\le(4787-u^2)873600000,\qquad 2wL\ge11407202.$$

Then $|x|\ge L$. If a second retained point at this height had
absolute coordinate at least $|x|+w$, the difference of the two
squares would be at least $2wL$. That exceeds the allowed difference.
For example at height 69 we may use $L=150095$ and $w=38$.
Heights 0 through 25 need only three absolute coordinates each.

Choose a point minimizing $|x|$ in a nonempty row. Its absolute coordinate
starts a half-open interval of $w$ integers. The pair consisting of
absolute coordinate and sign distinguishes every point in that row.
An empty row costs nothing. Summing the upper bounds $2w$ over the
139 signed heights gives 1,374. Eleven groups suffice for the width test.

**M**. The [integer check](../phase519/certificate.py) gives the same
total. Run `python3 research/phase519/certificate.py` from the root.
**P**. [Focused Lean CI](https://github.com/Dojo-1/tenth-discriminant/actions/runs/53156737977) passed at
[`71d972ebf7ebfce6dd917f78d46ebe84c1f3465f`](https://github.com/Dojo-1/tenth-discriminant/commit/71d972ebf7ebfce6dd917f78d46ebe84c1f3465f).
All eleven declarations passed the audit allowing only `propext`,
`Classical.choice` and `Quot.sound`. The theorem `shell_count` supplies
the last counting premise of Phase 519. The resulting theorem `gram` gives
$\sum_i\sum_{j\ne i}G_{ij}^2>30N$ for the Phase 519 normalized
counting-measure matrix. Production imports are unchanged. The focused run built this dependency
chain only.

**S / R**. A [column-scaling argument](determinant.md) gives a separate
saving against the original diagonal product on paper. Formal verification
and compatibility with the transformed Phase 515 bound remain open.
