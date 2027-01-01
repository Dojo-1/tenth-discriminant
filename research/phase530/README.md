# Phase 530 — Moving-frame trace-Gram research atlas

**Status:** S/H geometry with exact finite-dimensional controls. No new class-number-one theorem. Phase 525's reported Lean-verified bound, `|disc K| < 837000000`, remains unchanged. This work preserves existing arithmetic and analytic proof obligations.

## The ellipse is a chart, not the underlying object

The two-coordinate ellipse selects algebraic-integer samples. The obstruction used in the original proof is carried by a **high-dimensional integer trace-Gram operator**. Its coefficient-space dimension grows with the sampled family. The strategy is therefore not to discard the original arithmetic, but to stop confusing its sampling chart with the geometry of the resulting operator.

Let `E: R^n -> V` evaluate a finite family in an inner-product space and let `G=E^T E`. For any invertible moving frame `F` on coefficient space, `H=F^T G F`. Then

```text
det(H) = det(F)^2 det(G).
log det(H) - 2 log |det(F)| = log det(G), when G > 0.
```

A basis change alone cannot improve the determinant bound. This is a compulsory **negative control**, not an achievement to be counted as number-theoretic progress.

For varying frames `F(t)`, set `C=F^(-1) F'`. Then `F'=F C`, and the *covariant* derivative is

```text
D_C H := H' - C^T H - H C = F^T G' F.
```

For parameter directions `a`, use `C_a=F^(-1) partial_a F`. A globally defined frame yields a flat pure-gauge connection: nonzero geometric holonomy needs a genuinely nontrivial connection or gluing, and cannot be inferred merely from changing frames. Ordering matters: in general `F1 F2 != F2 F1`.

At fixed dimension, exterior powers retain more information than the final scalar determinant: for `0 <= k <= n`, the squared Hilbert-Schmidt norm of `wedge^k E` equals the sum of squares of all k-by-k minors of `E`, or equivalently the k-th elementary symmetric polynomial of the eigenvalues of `G`. At k=n it is `det G`. Under a general congruence, individual eigenvalues and intermediate minors **change**, so they must be transported and bounded, not called invariants.

## All research lines, one working branch

1. **Arithmetic/field bridge:** Preserve the same maximal-order quadratic field, divisibility, class-number-one hypothesis, integer evaluation family, and two-sided original trace-Gram inequalities. Every improvement must reach that exact object.
2. **Analytic and lattice-count bridge:** Finish checking the Phase 529 rational tangent envelope for the original Phase 525 radius and formalize `1000*M <= 57009*S`. The two-dimensional ellipse remains a necessary arithmetic sampling chart, not our overall conceptual geometry.
3. **Determinant budget:** Verify Phase 528's conditional Lean lemma `17540*S^3 + 10000*M*k*(k+1) <= 10000*N*k`, and its assumptions, under the exact count bound. Keep it outside production imports until compiled.
4. **Local arithmetic / primes:** Preserve horizontal, column, inertness, and prime contributions without retroactively substituting candidate decimal gains. Re-prove any changed normalized inequality with rational/log certificates.
5. **Moving-moving frames / Worldlets / tendrils:** Interpret discriminant intervals and embedding charts as local coefficient-space frames; track `GL(n,Z)` changes of integral basis and the genuine determinant-line Jacobian. Non-unimodular transformations cannot be treated as lattice symmetries. The sampled dimension changes with D: frame differentiation only applies within fixed-rank strata.
6. **High-dimensional exterior-power frontier:** Seek a truly *new* inequality on the original Gram operator's spectrum or singular-value volume distribution, informed by arithmetic. A prettier coordinate representation with the same determinant does not qualify.
7. **Noncommutative / hypercomplex lift:** Optional operator-valued probes can be expressed in a faithful real representation. They enter the actual number-theoretic bound only after specifying the correct determinant, integrality, trace compatibility, and transport remainder. They are hypotheses, not shortcuts.

## Executable negative controls

`research/phase530/check.py` tests an exact **6-by-4 evaluation matrix**, its **4-by-4 positive Gram**, two noncommuting unimodular frames and a non-unimodular frame. It checks full determinant covariance and the top exterior-power identity, plus *negative controls* showing that uncorrected determinants and traces can change. It uses integer arithmetic only; there are no random trials, statistical claims, or numerical approximations. The checks are deliberately too weak to imply any new discriminant bound.

### Promotion rule

Do not change the 837M cutoff unless all of the following hold: exact cardinality certificate verified for the needed D-interval; Phase 528 Lean budget compiled; original arithmetic and geometric inequalities recalibrated; exact source determinant comparison assembled; field transport and axioms audited; CI green on the precise source SHA. Any apparent advantage disappearing after the frame Jacobian correction is **retired**.

**Branch policy:** write all future phase files to `research/phase467-cubic-residual`, with `main` the intended other branch. Branch inventory on Jan 2, 2027 found **310 existing branches**, so the requested two-branch cap is **not currently satisfied**. Existing branches must be archived and safely pruned through an appropriate branch-management capability before claiming compliance. Do not silently delete unmerged research.
