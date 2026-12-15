# Phase 454 — exact slice-count observation and concave upper chart

2026-12-15. Frozen geometric parent 68f4bc0a2def0d83a91f8ca369919c873d7d9dd2. The live Phase452 job 152753917463 failed on an ambiguous quotient rewrite and recursive finite-set membership. Targeted repair 8c365e84782b68a84c1228b6f21492975ef811af is on the independent arithmetic branch. The verified 246^4 field theorem is unaffected. No new field theorem, no main write, no new geometry CI. The Phase453 conservative 53S route is preserved; this optional count improvement is not yet a Lean dependency of it.

## Contract
Same Q=ellipsePairs D rho, with actual integer radius rho=ceil((811/2000)t^3), t=D^(1/4), R=floor(D/4), S=floor(R/25). Retain the old radius as a matched control; distinguish failure of a sufficient analytic guard from failure of actual interpolation. The prospective new upper C<=52S must be derived from the exact lattice-slice count, not extrapolated from observations. A failed count identity, failed directed bound, or false mutation rejection kills the corresponding claim. No production Gram materialization, no inference of statistical independence.

## Exact count and concavity (paper proof, Lean transport H)
For D>0 and integer rho>=0, let Y=floor(rho/sqrt(D)) and f(y)=sqrt(rho^2-D*y^2) for 0<=y<=rho/sqrt(D).
Every integer y with |y|<=Y contributes exactly 2*floor(f(|y|))+1 horizontal integers; all other slices are empty. In particular
  C=2*rho+1+sum_{y=1}^Y (4*floor(f(y))+2).
The original definition restricts both integer coordinates to [-rho,rho], which is redundant for D>=1 inside the ellipse. The function f is concave (upper boundary of a convex ellipse; alternatively f''(y)=-D*rho^2/f(y)^3<0 in the interior for rho>0, with continuous endpoint extension). For every full unit interval [k-1,k], the concavity chord lies below f, so
  integral_0^Y f >= (f(0)+2*sum_{k=1}^{Y-1}f(k)+f(Y))/2
when Y>=1. Thus
  C <= 4*integral_0^Y f + 2*f(Y)+2Y+1
    <= pi*rho^2/sqrt(D)+2*f(Y)+2Y+1.
For Y=0 the same upper inequality follows directly from C=2rho+1, without using the trapezoid sum. Also f(Y)^2=(rho-Y sqrt(D))(rho+Y sqrt(D))<=2rho sqrt(D). Hence the generic improved upper is
  C <= pi*rho^2/sqrt(D)+2*sqrt(2rho sqrt(D))+2Y+1.
This replaces the previous axis boundary term 2rho by an endpoint slice term of order sqrt(rho sqrt(D)). It is a paper-level derivation, not a new formally verified theorem.

At t>=200 with rho<=A*t^3, A=.405501 and D=t^4, use pi<22/7, sqrt(2A)<.901 and sqrt(t)>=14. Then
  C/D <= (22/7)A^2 + 1.802/(200*14) + 2A/200^3 + 1/200^4
      < .518.
The rational right-hand side rounded DOWN to trillionths is 517427008003/10^12; the exact comparison with .518 is what certifies the positive margin. With D<=100S+99 and S>=16e6, .518D<=52S. This recovers the old capacity by a genuinely different geometric upper. It does NOT use the old capacity theorem below its hypothesis.

## Executed M instrument
Five fourth-root anchors 200,201,203,246,4096 crossed with 73 distinct residues, including the adversarial 96 residue at 200. Exact integer radius ceilings and square-root floors, with 357 literal small-box controls. Count the full ellipse by its vertical slices, not by an area proxy. For each of the 365 actual C values, vary 13 primes x 28 capacities from C to 53S, plus one aggregate observation. Evaluate the original selectionCost five-layer floor sums exactly and use the previously certified log floors. Only the first capacity is the actual ellipse count; the other capacities are counterfactual controls. Every point count is reconstructed without enumerating billions of lattice pairs.

All 365 new-radius counts satisfy the interpolation condition; both 52S and 53S capacity comparisons pass on all 365. 146584 nonnegative vertical slices for the new radius, 146438 for the old radius. The concave upper is tested using directed integer square roots and 22/7. 365 outer-slice plus-one mutations violate their exact squared-radius constraint. The minimum integer slack of the conservative concavity upper below 52S is 4131194 in this grid.

Correction: the old radius also passes actual interpolation in all 365 sampled domains, with minimum slack 8056414. The new radius minimum slack is 10582262. The Phase453 old-radius guard failure is only a failure of the sufficient cell-area proof, NOT evidence that the actual old ellipse is too small. Do not infer universal interpolation at the old radius from this grid.

Arithmetic cross-grid: 133225 cells, 664300 prime-power layer evaluations, 128115 monotonicity comparisons. Minimum directed aggregate at ACTUAL counted C 13956706462/10^12; at 52S 13867821201/10^12; at 53S 13606157832/10^12. These finite minima must not be used as universal constants. The analytic 52S bridge could recover the conservative .01386 with the new rounding debt, subject to separate proof of the column certificate. Keep .01360 in the Phase453 proof route until that optional bridge is verified.

## Reproduction and limits
Executed twice in Code Mode before commit using BigInt. The standalone Node script is the same function body and prints its exact receipt; independent container/CI replay not yet done. No Lean source or workflow changed here. New paper proof H until the exact count identity, concavity integration, endpoint bound and capacity implication are formalized. Finite tests M. The stronger arithmetic residual remains H until repaired Phase452 CI is green. No independent human review or claim about Siegel zeros. Work mode not used and enterprise CI balance unverified.
