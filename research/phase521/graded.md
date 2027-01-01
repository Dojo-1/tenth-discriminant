# Can we keep the Phase 515 gain?

**S · derivation for the original matrix.** The remaining formal step is
to assemble the estimates below at the integer determinant. Here is why
the two savings can coexist. This argument uses the derivative envelope
after the row change. It makes no claim that the fraction 0.981 survives
cancellation in a transformed row.

## The same determinant and the same diagonal bounds

Use $873600000\le D<173^4$ and the parameters in
[Phase 516](../../lean/TenthDiscriminant/Phase516Field.lean). Write
$M$ for the cardinality of the integer ellipse and $N=(R-8S)S$.
Then $M\le58S$ by the sharp count and $N\ge20S^2$ since $R\ge28S$.
Let $B_i$ be the individual diagonal bounds inside the logarithms in
[Phase 515, twelve_sections](../../lean/TenthDiscriminant/Phase515Gram.lean).
The proposed strengthening is

$$\det A\le 49^{M k(k+1)-Nk}\prod_i B_i,\qquad k=\lfloor S/6\rfloor,$$

where $A$ is the **original** integer rectangular trace Gram.
Exponents in this display are signed.

Take the real feature matrix with both real and imaginary parts multiplied
by $\sqrt2$, and apply the existing determinant-one matrix `mixed`
with the enabled predicate. The real Gram is now $TAT^t$, with determinant
$\det A$. This is precisely where Phase 515 would apply Hadamard.

## The part of the old estimate we can reuse

Write $m=S-1$, $h=m-j$ for derivative order $j$. For $r\ge8S$ and
$0\le s<S$, the band $b=\min(12,\lfloor(r-m-s)/(2S)\rfloor)$
is at least three. In particular every such row is enabled.
Put $a=\max(1,\lfloor S/3\rfloor,s)$ and
$p=\min(3b,\lfloor bS/a\rfloor)$. Then $pa+1\ge7\rho$.
Indeed $3ba\ge3S-6$ and $\lfloor bS/a\rfloor a>bS-a\ge2S$,
while $7\rho\le119S/64$.

Let $E_i$ denote the Phase 515 envelope. The existing polynomial action
identifies the transformed jet with the derivative of the rotated
polynomial at the point, holding the conjugate fixed. The
[descent inequality](../../lean/TenthDiscriminant/Phase515Jet.lean)
bounds its magnitude by

$$E_i\,|z|^h/(pa+1)^{\overline h}\le E_i\,7^{-h}.$$

Divide both real coordinates at depth $h$ by $7^{w_h}$ with
$w_h=\max(k-h,0)$. Since $h+w_h\ge k$, every such jet is bounded
by $E_i7^{-k}$. Summing squares gives $2MS E_i^2/49^k=B_i/49^k$.
All other rows retain their old bounds because every scaling is a contraction.

## Counting the cost

Each depth has $2M$ real coordinates shared by the whole matrix. The
restoration exponent is therefore

$$2M\sum_{h=0}^{S-1} w_h=2M(1+\cdots+k)=Mk(k+1).$$

Applying the graded determinant inequality gives the displayed claim.
The net exponent $Nk-Mk(k+1)$ is at least $17S^3/10$. The old logarithmic
sum can then be reduced by at least $(17/10)S^3\log49$ before normalization.
The untouched Phase 515 estimates can be applied to that same sum.
No change to the lower arithmetic estimate is involved.

**M**. At $S=7800000$, substituting the conservative counts gives
817283411880000000000 for the net exponent. Run
`python3 research/phase521/graded_check.py` from the repository root.
The exact controls check the orientation of the weights and show that
undercounting restoration by one fails on an identity matrix.

**R**. The real feature factorization after mixing, the finite products
over the actual row and column indices and the final log comparison still
need a single Lean theorem. The present domain begins at the existing
cutoff. Moving below it also needs estimates valid for smaller S.
