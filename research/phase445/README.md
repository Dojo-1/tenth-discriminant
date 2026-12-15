# Phase 445 — re-establish the 250^4 source domain and arithmetic lower

2026-12-15. Frozen parent fc71d32d7ff15d6c682e519e81786e4497329e30. Phase444 run 49542077218 was still in progress at the round start. Do not cancel or mutate that run. Phase440 verified 252^4 and Phase442 local transport remain the checked floor. The new branch is staged with skip ci and no workflow changes; the new Lean source has not compiled.

## Frozen proof target and promotion rule
Keep D as the actual absolute discriminant in the odd maximal-order chart, and R=floor(D/4), S=floor(R/25), rho=radius256(D), the original ellipse, ordinary jets, trace Gram and exact joint prime factor. Re-establish the guards for D>=250^4 without calling any 252-domain result below its hypothesis. The new module depends on the earlier checked arithmetic/field source, not on the pending Phase444 geometry. Require clean exact-head Lean compilation, dependency/axiom audit and exact receipts before promotion. No further cutoff reduction in this round.

## New domain constants
t=D^(1/4)>=250, S>=39000000, R>=975000000, 25S<=R<=25.000001S, rho>=1000, 6rho<=S. Replace the old cell bound by delta=(1+t^2)/2 <= .002001 t^3 and rho-delta>=.402999 t^3. The lower pi bound 3.14159 suffices, via the existing Mathlib Real.pi_gt_d20:
    3.14159*(.402999)^2 - .51 = 21995819160159/100000000000000000 > 0.
The previous 3.14 gives a NEGATIVE margin for this cell constant, a guard-failure control, not a counterexample to interpolation. The original upper padded count stays <=.519D and actual count <=52S. Use R>=62.499t^3 and rho<=.405001t^3. To retain log D/R<=1e-6, use log t = log(t/2)+log 2 <= t/2, by log x<=x-1 and log 2<=1. Thus the loss bounds .000003 and .00052 remain sufficient with rho/R<=.00649 and log(R/rho)/R<=1e-6. The normalized baseline .8 log D-1.05807 is unchanged. The smaller-domain source proofs are adapted from the previously checked Phase437 proofs, not assumed outside their original hypotheses.

## Arithmetic debt and same-source replacement
The 252-domain rounding debts 2/10^9 and 5/10^9 do not follow from the weaker R>=975000000 guard. For ten-prime horizontal mass use 1/(25.000001*p^2)-2/975000000. For the column cost use reciprocalLayers(p)/52-6/10^9, since 5/975000000<6/10^9. The original selectionCost, floorMass, extraMass, and jointOddMass are unchanged. Recompute the directed scalar floors in billionths with the already available per-prime log lower certificates:
| p | column floor | ten-prime floor |
|---:|---:|---:|
| 2 | 6456593 | 0 |
| 3 | 3506695 | 0 |
| 5 | 1547030 | 0 |
| 7 | 890919 | 1588493 |
| 11 | 419195 | 792687 |
| 13 | 316175 | 607083 |
| 17 | 200294 | 392134 |
| 19 | 165548 | 326247 |
| 23 | 119147 | 237081 |
| 29 | 79728 | 160149 |
| 31 | 70988 | 142926 |
| 37 | 52111 | 105497 |
| 41 | 43523 | 88358 |
Totals 13867946/10^9 > .01386 and 4440655/10^9 > .00444. The ten-prime contribution is the SAME Phase438.tenMass in the exact joint mass identity, not an extra divisor. The candidate original_source_joint_selection_lower_250 uses the unchanged original Gram and the rebuilt capacities to derive the previous lower envelope.

## Scalar certificate
Eight-term odd-log enclosures prove 22.0858<log(250^4)<22.0859 in exact rational arithmetic. With log D>=22.0858, log2>=.693147, D debt<=1e-8, R debt<=2/975000000 and geometric saving .029591, the candidate scalar contradiction has coarse positive margin 83241707/195000000000 (floor 426880548/10^12). This is weaker than the previous endpoint margin .000435662, but allows a simple uniform Lean certificate. The scalar statement is separate from the actual source geometry and arithmetic, neither of which may be inferred from this number.

## Executed controls and next gate
The exported BigInt function body was executed in Code Mode, not in a separate Node process. Twelve directed rational guard comparisons, including the deliberate old-pi guard failure, and the 13 column/10 ten-prime floors were reconstructed. Run node research/phase445/domain_guard.mjs to replay. All scalar evidence is M; new universal Lean source remains H. This round stages domain, scalar and same-source arithmetic lower, but does not assert an intrinsic 250^4 theorem. Next: finish Phase444 clean verification, build Phase445, then compose the identical Gram upper/lower with the scalar collision and the existing maximal-order field return. The finite CRT contraction is a separate subsequent result. No new CI, no Work mode, no main write. Remaining enterprise CI allowance unverified. Independent human review remains open.
