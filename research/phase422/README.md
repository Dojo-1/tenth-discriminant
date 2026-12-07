# Phase 422: odd-character moment and uniform Abel sign certificates

Parent 8601d0b642fe1dacb318005860e7a6c5f628155c. Frozen exact formal head 7b5cb9132a915b32b21e0b34525b1fd103685b52, verified by run 47762480184; no new CI, no public-main change, independent review #50 remains outstanding. This sidecar advances the complementary Dirichlet sign line, not the determinant threshold.

## Proof-level transport, external classical premises

For negative fundamental D=-d, use the primitive odd quadratic character chi_D, chi_D(d-n)=-chi_D(n), chi_D(1)=1 and zero period sum. Pair each finite conductor period in the convergent real Dirichlet series, valid for s>0 by bounded partial sums. With A=kd+d/2, y=d/2-n, the difference (A-y)^(-s)-(A+y)^(-s) has expansion 2*A^(-s)*sum_{j>=0}(s)_(2j+1)/(2j+1)!*(y/A)^(2j+1). All coefficients positive. Write M_j=sum chi(n)*((d-2n)/(d-2))^(2j+1) over 1<=n<d/2. If all M_j>0, L(s)>0 for s>0. For 0<s<=1 the remaining weights are positive strictly decreasing in j, since (s)_m/m! is nonincreasing and (d-2)/(2A)<1. Summation by parts gives positivity if all cumulative M_j prefixes are positive. Exact monotone power brackets certify blocks of exponents; when the normalized negative mass is <1, the leading +1 and monotone decay certify every later moment. No finite sampling extrapolation. The ordinary half-period nonnegative prefix criterion is a sufficient classical control. Failed tests do not imply zeros.

A different sufficient test is R_d(z)=sum chi(n)*r_n/(1-r_n^2*z)>0 on [0,1], where r_n=(d-2n)/d. All denominators strictly positive. For every shifted reciprocal-period sum the kernel difference is (d/A^2)*r_n/(1-r_n^2*(d/(2A))^2), with A>=d/2. The Stieltjes representation x^-s=sin(pi*s)/pi * integral_0^infty v^-s/(x+v)dv transfers positivity to each paired period for 0<s<1; s=1 is immediate. Prove strict positivity over full dyadic intervals by monotonic lower bounds on positive terms and upper bounds on negative terms. No inference from sampled points alone.

Finally let A_D(t)=sum_{1<=n<=t}chi(n), periodic on the positive real axis, mu=d^(-1) integral_0^d A_D, and F_D(t)=integral_0^t(A_D(u)-mu)du, also periodic. C=max|F_D| is computed exactly at integer breakpoints. For N a positive multiple of d, summation by parts and integration by parts in the centered tail give

L(s)/s = sum_{n=1}^{N-1} A_D(n) integral_n^{n+1} t^(-s-1)dt + mu*N^(-s)/s + E,  |E|<=C*N^(-s-1).

Indeed the first partial summation gives the tail s*integral_N^infty A_D(t)t^(-s-1)dt. Subtract mu, integrate the periodic primitive once more, bound the absolute integral by s*C*N^(-s-1). The finite integral weights and N^(-s)/s are decreasing on [1/2,1]. For mu>0 (checked from the period), take lower endpoint-directed contributions from the positive weights at s_hi and upper contributions from the negative weights at s_lo; subtract C*N^(-s_lo-1). The direct signed-series comparison uses the same centered tail and local s_hi*C*N^(-s_lo-1) error. Both arms use exact scaled integer powers, and every dyadic midpoint is bounded by the geometric means of the adjacent directed power bounds. Verify a complete interval cover, not merely endpoint signs. The classical functional equation with positive gamma/conductor factors and root number +1 also transports positivity from [1/2,1] to (0,1/2). No class-number input. Neither the actual-field character identification nor the analytic identities are formalized here.

## Executed finite controls [M]

See the three sequential pre-registration files and summary_receipt.json. Full moment sweep through d=2000 timed out; use the completed d<=1000 range only for moments, not the aborted run. 303 fields: ordinary prefix 156, individual moments 239, cumulative moments 273; 30 unresolved. D=-19 distinguishes moments from ordinary prefixes; D=-43 has a negative cubic moment but passes the cumulative test. Resolvent d<=1000: 280/303; d<=2000: 547/609. All 609 independent direct 7/8 Abel intervals strictly positive. D=-163 provides a certified negative R(1/2) although its L(7/8) lower endpoint is positive; retire periodwise positivity as a necessary condition. The 62 failures are preserved in the summary, not counted as real zeros. On the common 303-field domain the resolvent success set contains the cumulative moment success set in this measurement only.

Uniform Abel: all 609 fields 5<=d<=2000 on the whole real interval [1/2,1] (d=3,4 separately have trivial paired positive kernels). Identical two-period cutoff N=2d, directed scale 10^16 and depth/node caps. Initial raw control used s<=1 for its tail error; 608/609 passed, D=-1411 unresolved. Tightened raw error to interval-local s_hi before accepting comparison; final raw and grouped both 609/609. Raw visits 48163 nodes, grouped 1089; 24386 vs 849 leaves, depths 14 vs 7. These are subdivision counts, not equal per-node cost or measured runtime superiority. Correlated code authorship; neither result is a new universal zero-free theorem. A synthetic odd period of length 64 with positive mean numerator 56 has negative L(7/8) by a separate direct Abel interval; both uniform algorithms correctly refuse certification. The synthetic period is not a quadratic character. Full raw receipts retained locally; committed summary retains all unresolved discriminant IDs, the important negative endpoints and corrected baseline counts.

## Reproduction

    python research/phase422/moment_sign.py 1000
    python research/phase422/resolvent_sign.py 1000
    python research/phase422/resolvent_sign.py 2000
    python research/phase422/uniform_abel.py 2000
    python research/phase422/hostile_control.py

All arithmetic is deterministic; fixed-point powers are outward rounded. No fresh Lean build, no independent human review, no new unconditional class-number-one bound. The useful next gate is a scalable conductor-dependent bound on the centered partial-sum primitive, or an exact analytic/formal bridge; finite positivity through d=2000 does not cover the full determinant range or establish the Tao challenge's desired uniform exclusion.
