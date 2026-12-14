# Phase 432 — direct closure of the original Gram route

14 December 2026. Frozen main 7e3964a93f1e7beff98df01c9f030f730e814ff6. This branch composes earlier checked results without using the previous global classification as a premise. The separate analytic C1 and fixed-strip research stays on Phase430–431 (ed2410f6dbba55480ad2bae0ed6aae3b176a00d1). No C1 or zero-free hypothesis is imported into this closure. No new determinant-only cutoff or priority claim. Independent human semantic review #50 stays open.

## Typed transports

Let K be totally complex quadratic, h(K)=1, and D=|disc(K)|. Let d be the positive squarefree radicand of a rationally equivalent canonical imaginary quadratic field. Do not confuse d, D and the positive integer trace-Gram determinant.

1. Phase408 gives D < 256^4 = 4294967296 from the original ordinary-jet trace Gram, not from a global classification. The maximal-order chart has D=d or D=4d; hence d<=D.
2. Phase269.finite322_certificate is a previously checked bounded arithmetic obstruction on 163<d<322^4, d=3 mod 8, with guardedPrimeTests d finite321Primes. The field-to-inertness bridge supplies those tests for class number one. Since d<256^4<322^4, the obstruction closes this entire upper interval.
3. Phase381 gives the nine necessary canonical radicands below 653; the small positive results in RemainingPositiveClassNumber prove the reverse direction using separate Minkowski and prime-norm arguments. Return through the maximal-order field discriminant and rational algebra equivalence to the actual signed discriminant list and D<=163.

The resulting candidate Lean module Phase432DeterminantCRTClosure.lean exposes an iff up to rational algebra equivalence and the signed field discriminant membership and absolute bound. Its proof bodies explicitly use the Phase408, Phase269 and Phase381 declarations. The generic radicand_le_163_of_finite_cap can also receive other certified caps inside 322^4. These are new *compositions* of existing formal work, not new class-number-one mathematics. The old global FieldClassification proof route is not called. The new source is staged in the root audit; fresh compilation and axiom checks are required before promotion.

In our geometric terminology, the base is the actual bounded discriminant domain. The local fibers are exact residue constraints, with CRT as the gluing map and empty upper-band section as obstruction. This is a finite pullback/intersection of congruence fibers, not a claim about a new sheaf cohomology class. The arithmetic and geometric determinant estimates still concern the same Gram. The finite residue contraction happens only after the actual-field return, so it does not change the source or move a factor into a different determinant.

## Exact independent-order finite replay (M)

Protocol: freeze cap=256^4, strict guarded local predicates, base primes 3..19 and suffix primes through 109, with a separate [164,437) band. Expect both CRT enumerators to agree at every stage and no survivor above 163. Construct wheel by direct lift and negative-square mask, and separately by Euler criterion with modular inverses; enumerate in opposite order. Fail on any discrepancy, missing small-band witness, or erroneous exclusion at d=163,p=41. This replays a known theorem on a smaller interval, not a blind discovery. All arithmetic integers are within exact safe JS integer range (products for modular tests are <109^2).

Wheel modulus 38798760; 12960 residues. 1434658 actual candidates in [437,256^4). Two last candidates at p=107:
- d=585811843, roots at p=109: 41, 68
- d=1764959683, roots at p=109: 6, 103
All disappear at p=109. The lower band has 34 explicit guarded witnesses. The strict endpoint control preserves d=163: the root at 41 cannot be used because 4*41>163. The two enumeration orders agree at all 22 stages. The finite replay does not replace the inherited Lean certificate.

## Smaller determinant cutoffs: quantify the unpaid scalar remainder

The literal Phase408 scalar lower minus upper is
    g(D) = (199997/1000000)*log D + log(2)/4
      -57103/10000 +4659/625000 -16895455/(625000 D)
      +6931/1000000 +873747/250000000 -42/R
      +1386/100000 +106958/100000,
where R=floor(D/4). For D>=4 this expression is increasing, since the log term increases, the reciprocal debts decrease, and R is nondecreasing. All comparisons below are on this scalar expression only. Its source bounds have not been transported below 256^4. Some smaller endpoints even violate the old R>=10^9 guard. Do not read the table as a new field bound.

Use log n=8 log 2+log(n/256) with directed rational atanh series (40 terms and rigorous geometric tail). For log 2 use z=1/3; for log(n/256) use z=(n-256)/(n+256). A positive additive gain exceeding the certified endpoint debt, combined with *valid source bounds throughout D>=n^4*, would make the scalar collision work there by monotonicity. The exact lower/upper margins and sufficient gain in millionths are recorded in scalar_receipt.json. Diagnostic table (margin interval scaled by 10^9):
| n | n^4 | lower | upper | sufficient extra gain / 10^6 |
|---:|---:|---:|---:|---:|
| 256 | 4294967296 | 382551 | 382552 | 0 |
| 255 | 4228250625 | -2748523 | -2748522 | 2749 |
| 254 | 4162314256 | -5891899 | -5891898 | 5892 |
| 252 | 4032758016 | -12215949 | -12215948 | 12216 |
| 248 | 3782742016 | -25016033 | -25016032 | 25017 |
| 240 | 3317760000 | -51247505 | -51247504 | 51248 |
| 224 | 2517630976 | -106440993 | -106440992 | 106441 |
| 200 | 1600000000 | -197102626 | -197102625 | 197103 |
| 163 | 705911761 | -360754058 | -360754057 | 360755 |

Thus 255^4 is the smallest immediate next step in n, with additional normalized gain at least about 0.002749 sufficient for the scalar part alone. The debt is a typed scalar remainder, not a cohomology class. A proof must deliver it through the same ordinary jets, folded metric, original ellipse, and re-established guard conditions. No transfer from PR #311's selected minor or any other determinant is presumed.

## Reproduce

    node research/phase432/contraction.mjs
    node research/phase432/scalar_debt.mjs
    cd lean
    lake build TenthDiscriminant.Phase432DeterminantCRTClosure

The JS bodies were executed directly in code mode and exported with Node wrappers; no independent Node shell run claimed. Formalization branch triggers the repository's existing bounded CI configuration. Read exact-head results before declaring the new composition checked. No changes to old mathematical sources or CI policy. Main is not modified; issue #50 is not closed. No general zero-exclusion or class-number-two global bound is implied.
