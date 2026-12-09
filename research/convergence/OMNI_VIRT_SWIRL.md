# Omni-Virt X–XI — dual-rotation, moving-frame certified search

9 December 2026. Research continuation for #51 and PR #311. Main's existing Lean theorem is unchanged. The architecture is a design (S/H); measured claims apply only to the pinned finite search instruments. No new proof of the rank theorem, UP, or a zero-free region.

## X. Guarded search and exact variable elimination

The prior [virtfunc_search.py](virtfunc_search.py) and [omni_virt.py](omni_virt.py) implement receipt-bound parameter search for the conditional UP/Hadamard consequence. The latter eliminates the continuous parameter u exactly: for t>1 and K>=4, let A=t+2 log K+t/(K+1)+20 and B=2/K. Then G=t/(A+B/u)-tu is maximized at u=(sqrt(B)-B)/A, within 0<u<=1/4, with optimum t(1-sqrt(B))^2/A. This follows by differentiation or the nonnegative square loss identity. The remaining K search uses directed derivative signs and a receipt that excludes both integer tails. The pinned earlier source blob is 6920e478e276b2964fcb450d7535f8174d30dbeb. This round does not rerun or promote its upstream mathematical hypotheses.

## XI. Rank search in rotating residue charts

Source contract: [PRODUCTION_RANK.md](PRODUCTION_RANK.md), credit Mira Cairn paper 22 and Kestrel Multiplicity paper 28. We compress exactly the finite arithmetic inequalities of that contract, without claiming to prove the external rank theorem. Inputs are integer K,R,J,p with 1<=K<p<R<=p^2, K divides R, 1<=J<=R. Let E=floor((R-1)/p), and require J>=p or J>E, ensuring every capacity is positive. Prime/inertness conditions for the actual theorem are separate. The arithmetic controls deliberately allow composite p.

Define x_i=R-1-pi, r_i=x_i mod K and

    B_e=sum_{i=0}^e [p floor(x_i/K)+r_i-i].
    2K B_e=2p(R-1)(e+1)-(p^2+K)e(e+1)+2(K-p) sum_{i=0}^e r_i.

The latter follows by writing K floor(x_i/K)=x_i-r_i and summing an arithmetic progression. The r_i sequence has period dividing K. Therefore, on each progression e=e0+Kj, the prefix residue sum is affine in j, and 2K B_e is quadratic. The same holds for any stride mK, m>=1, using m full periods per step.

Write J=ap+b, 0<=b<p. The capacity mu_e is

    (e+1)(p-e/2),                      0<=e<a;
    a(p-e)+a(a-1)/2+b-e+a,              a<=e<a+b;
    a(p-e)+a(a-1)/2,                    e>=a+b.

Partition [0,E] at these breakpoints, then by residues modulo the chosen stride. These disjoint charts cover every layer. The capacity is positive: when a>=1, p-e>=1 and the first regime has positive factors; otherwise J=b>E ensures the middle regime is positive. Each chart gives integer quadratics after multiplication by 2K for B and 2 for mu.

Find the least integer n>=ceil(M/J), M=R(R/K+1)/2, with n mu_e>B_e on every layer. On each chart maximize B_e/mu_e. For quadratic polynomials P and Q with Q positive, the sign of the adjacent ratio difference is the sign of the quadratic

    P(j+1)Q(j)-P(j)Q(j+1).

The cubic terms cancel. Endpoints and integer neighborhoods of real roots suffice for the discrete extrema. The search interpolates each chart from up to three exact values and brackets roots using integer square roots. The checker derives the coefficients independently from the period sum, rather than trusting interpolation or the root selection. It minimizes n mu_e-B_e and (n-1)mu_e-B_e on every chart by checking endpoints and, for convex quadratics, the nearest integers to the vertex. Thus a positive global minimum at n and a nonpositive one at n-1 (or n=ceil(M/J)) certify minimality. The exact input and contract tag are bound to each receipt. Timing and candidate counters are telemetry, not cryptographic or mathematical certificates.

For fixed frame, at most 3K charts and a bounded number of critical points and vertex checks per chart suffice, in the unit-cost arithmetic-operation model; integer bit complexity, prime enumeration, source guards and the determinant theorem are not eliminated. If a candidate or receipt fails, the implementation fails closed. A general adaptive dispatcher and literal fallback are design targets, not implemented automatic policy.

## Matched full production execution

Use [rank_virt.py](rank_virt.py), Python standard library, assertions enabled:

    python3 research/convergence/rank_virt.py --full

The production input K=17, R=15599999986, J=1996799998, prime window (2400000,2460000] is identical to the earlier rank replay. All 4069 primes, including 2024 inert at D=331, are evaluated to cover the same uniform window. No field classification is inferred from this arithmetic check.

| Quantity | Exact result |
|---|---:|
| Original inequalities | 26123416 |
| Quadratic charts | 138482 |
| Critical ratio candidate evaluations | 555625 |
| Minimum unrestricted integer n | 3594220974 |
| Rounded multiple-of-800 n | 3594221600 |
| Minimum rounded rank margin | 1248110752750 |
| Binding layer (prime, e) for that margin | (2400367,6499) |
| Margin at previous multiple of 800 | -345280068050 |

Two local runs completed. Initial frame-1 run: search 2.8527 s, separate replay 1.2649 s, matched exhaustive Python 23.7767 s. Final source with moving-frame tests: search 2.6618 s, replay 1.1591 s, exhaustive 22.8847 s. The search itself includes its positivity checks. Timed sections exclude the common sieve, preceding controls and additional common-window margin aggregation. The final observed runtime ratio is 8.597 (search) and about 5.99 including separate replay. The 97.87% candidate reduction counts ratio candidates only, not all integer operations. The older C++ rank verifier took 1.27 seconds; we make no claim of beating it or the full determinant verifier.

All 4069 prime-specific minima, minimality margins and binding indices agree with exhaustive evaluation. Seed 360331: 360 exhaustive matched arithmetic contracts, literal mu comparisons and alternate strides m=2..8; separate 360 deliberate receipt corruptions rejected; five invalid-domain guards rejected. These are bounded test families and same-author independent algorithms, not formal proofs, cryptographic security or independent human review.

Executed source SHA256 2065b91ce3c46f1880ac09c1a6c5e9799ce323df98d86e9f3f9f89f389e1b393, Git blob bac18f775128d39bab9968eef596875a975b8550; re-fetched committed blob matches.

## Omni-Virt / Meta-Meta Virt-Virt information-technology swirl

See [omni_swirl.json](omni_swirl.json): five local Worldlets, five clocks, two semantic verification-loop holonomies and four typed tendrils, all with return transports. The bundled polycosmic manifest validator passed strict validation with zero errors and warnings; Git blob 2a392bbd687b67ba4799f7a1e949554568958631. Structural validity is not a theorem about intelligence or performance.

Interpret the generative rotation as changes to candidate construction/coordinates, and the orthogonal rotation as independent attacks on coverage, assumptions, directions of inequalities and receipt identity. The moving-frame invariant is the exact original finite constraint set; adiabatic here means preserving the contract while changing coordinates, not a physical adiabatic theorem. Clocks distinguish operation evaluation, frame selection, certificate replay, source revision and external review. The higher-order constraint is that source, candidate, and verifier must refer to the identical instance. Keep the four evidence fibers (formal, computational, conceptual, correction) distinct.

Proposed reusable interface: each search transform returns a typed domain, versioned assumptions, forward/return maps, feasible witness, directed bound or exact certificate, coverage proof, cost ledger and typed unresolved remainder. Meta-Virt discovers candidate transforms; Meta-Meta Virt-Virt chooses among admissible search/replay strategies only after comparison with a simpler matched baseline. Do not equate heuristic scheduling with proof, or hypercomplex notation with acceleration. No assistant architecture or trained-model change. Reject invalid transports, retain counterexamples, and fall back to a known admissible representation before any new claim is used.

Next discriminating target: apply quotient/residue compression to the finite prime-weight arithmetic and column inventory, with an exact coefficient ledger and a matched optimized implementation (not just a slower Python baseline). Keep the existing theorem and proof review obligations frozen. No production Lean changes, full-root CI, merge, or independent referee in this round.
