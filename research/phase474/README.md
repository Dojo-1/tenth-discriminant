# Phase 474 • Growing prime range

For P ≥ 2 and R ≤ PS, largeValuationMass_eq in PrimeMassLower.lean (in namespace
TenthDiscriminant) already uses the exact linear floor sum F via the
factorial decomposition. Write Q for the sum of squared floors and M
for the sum of r² over 0 ≤ r < R. At each prime above P, compare V with
L = (S − 1/2)F − M/(2p²). Then

    2(V − L) = M/p² − Q ∈ [0, R(R−1)/p].

Indeed x² − floor(x)² ≤ 2x for x ≥ 0. Sum with x = r/p.
The Lean target proves the finite log-weighted version over largeFactorialPrimes.
Dividing by R²S bounds the normalized gap by
∑ log(p)/p divided by S, hence by log(R)(1+log(R))/S for R ≥ 2
by comparison with the integer harmonic sum. This tends to zero at
S = floor(R/28). This limiting argument is on paper.

The earlier proxy U replaces F by R(R−1)/(2p) − R.
Adding 2(V − U) to the large-prime baseline would credit
(2S−1)(F − R(R−1)/(2p) + R) twice. This conclusion concerns only the
floor correction. The production bound also relaxes factorial mass,
higher prime powers and the reciprocal tail. In particular its budget
uses 1/(p(p−1)), while L uses 1/p². Savings from tightening those
inequalities are separate. No field cutoff changes.

Run `node research/phase474/controls.mjs` from the repository root.
For 10000 < p < R, raw, net and cap sum the log-weighted values
2(V − U), 2(V − L) and R(R−1)/p divided by R²S respectively.
Integer numerators and direct small checks use BigInt. Log-weighted
aggregates are floating estimates. The direct checks include q=S and
empty ranges. The focused build imports PrimeMassLower independently
of the Phase 471–472 audit.
