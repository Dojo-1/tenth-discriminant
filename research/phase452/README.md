# Phase 452 — retained-prime residual (same original divisor)

2026-12-15. Frozen verified parent 73003711873ca51889fe715be9ca2dc78a892157, run 49572989466/job 152643285338 completed SUCCESS. Phase449Short 92 logical/82 theorems; Phase449 37/35; Phase450 120/111; Phase451 3/3; Threshold246 18/18. All audits and replays succeeded. Principal actual-field cutoff 246^4 and subsequent CRT contraction to 163 have standard three axioms only. Main remains at the reviewed 256^4 floor. No whole-root audit or independent human review in this round.

## Mathematical target, controls and kill rule

Keep valuationWeight, uniformValuationLower, exactOddPrimeMass, originalSourceValue, and all determinant divisors fixed. For the six already retained primes 7,11,13,17,19,23, recover ONLY V-U, where V is the original exact valuationWeight and U the original uniformValuationLower. Do not add V to an aggregate that already includes U. Goal: a normalized residual lower >=.17014, for S>=1e6 and 25S<=R<=25.000001S; prove it belongs to the SAME odd production mass, then transport to the actual existing Gram on the verified 246 domain. Freeze cutoff 246 until new geometric domain guards are established. Any failed proof, nonstandard axiom or failed replay kills promotion. One focused capped workflow, no Work or main change. Remaining CI allowance unverified.

## Exact source comparison

Let W=R^2 S and K=25.000001. The checked Phase448 full ramp identity gives 2V/W >= (1-1e-6)/K - p/1875 for p<=25, S>=1e6 (adapt the proof, do not extrapolate its previous 36e6 statement). Meanwhile the original proxy has the exact expansion
  2U/W = (1-1/(2S))*((1-1/R)/p-2/R) - ((R-1)*(2R-1)/(6RS))/p^2.
The first term is at most 1/p, and the second numerator is R/(3S)-1/(2S)+1/(6RS) >=25/3-1/2e6. Thus
  2(V-U)/W >= (1-1e-6)/K-p/1875-1/p+(25/3-1/2e6)/p^2.
Multiply each positive coefficient by its directed log floor. The six floors in billionths sum to 170152099, permitting .17014. This is a replacement of an undercounted term. In particular U can be NEGATIVE (p=7), so do not simply add residual to the clipped certified mass. The proof uses the raw mass: certifiedSmallOddLower <= uniformSmallOddLower, sum of the selected nonnegative residuals <= sum over retainedSmallPrimes, and uniformSmallOddLower plus the full residual sum equals retainedSevenMass. Combine the exact 3/5 contribution and the existing tail bridge, with tail budget and clipping applied only in the safe direction. The new correctedMass <= exactOddPrimeMass is the key seam; no extra divisor. Under the existing 246 guards, the candidate lower constant 5.69643 becomes 5.52629, on the same integer Gram. No new field theorem asserted.

## Executed independent finite controls

Python Fraction script executed locally. 365 dimension configurations x365 prime parameters, 133225 exact proxy comparisons, 9125 full-ramp guarded cases, 124100 truncated cases (all reject unguarded full formula), 2190 selected residual inequalities, 1825 positive-proxy double-count controls, 1248 literal min-sum comparisons and 365 aggregate checks. The initial proposed dimension generator violated the sharp aspect guard on 151 cases; these are explicitly counted and rejected before using the guarded dimension generator. Source and receipt git blobs from actual container run: d56ddda590f5d4550af7a4c3e958c14aeed18160 and 450532718e1b6abf6b0c7b92b4151168b93ed259. Exact observed minimum normalized weighted residual .170152809403 (finite-grid lower rounded down). Replay:
    python research/phase452/residual_controls.py > /tmp/phase452.json
    cmp /tmp/phase452.json research/phase452/receipt.json
These are M, not a universal proof or production Gram computation.

## Next bridge (H)

The magnitude .17014 suggests that an affine scalar envelope with unchanged other terms might reach approximately fourth-root 200. This is only a counterfactual scalar diagnostic: original geometric radius/interpolation and 6*rho<=S guards fail when extrapolated that far, and the raw/column domain debts also require rebuilding. No 200^4 claim. Next research should rederive the geometry for the larger rho/S ratio, e.g. separate short-sector start and long-sector activation bands with the new ratio, adjust radius constant and interpolation count, and recompute all budgets before selecting a threshold. Preserve independent evidence states for arithmetic, geometry, correction and field gluing. The new Lean module is H until successful exact-head build, axiom audit and all replays. No new assertion about Siegel zeros.
