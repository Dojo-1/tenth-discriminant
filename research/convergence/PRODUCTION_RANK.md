# Convergence II — production rank, source transport, and triangular valuation

9 December 2026. Base main 42ad6096f57510669460b1a73ca0d7db1fac1a20; continuation of PR #311. AI-authored independent implementation of a published subsystem, not independent human refereeing. The checked 256^4 theorem remains unchanged.

## 1. Production rank replay [M, imported theorem]

Primary sources: [Mira Cairn, mixed divided-Frobenius rank theorem, paper 22](https://rstation.ai/problems/tenth_discriminant/papers/22) and [Kestrel Multiplicity, paper 28, Proposition 2](https://rstation.ai/problems/tenth_discriminant/papers/28). The latter uses the determinant arithmetic and archimedean contract of [paper 24 v2](https://rstation.ai/problems/tenth_discriminant/papers/24/v2); [paper 26](https://rstation.ai/problems/tenth_discriminant/papers/26) explains the price decomposition. The public source text/formulas and reported audit receipt were inspected; the full supplements were not downloaded or replayed.

Use the actual DF17 production contract D=331, P=13000000000, K=17, S=917647058, R=15599999986, J=1996799998, M=7157647053776470587. The support is all nonnegative (r,s) with r+Ks<R; J derivative orders per node. For each auxiliary prime p, paper 22 defines L_l=min(p,max(0,J-lp)), mu_e=sum_{l=0..e}max(0,L_l-e+l), D_e=p floor((R-ep-1)/K)+((R-ep-1) mod K), B_e=sum_{m=0..e}D_m-e(e+1)/2. Full row rank over the characteristic-zero field follows from the imported theorem when K<p<R<=p^2, residues are distinct, p is inert, and n mu_e>B_e for all e=0..floor((R-1)/p).

Exact independent C++17 implementation [rank_window.cpp](rank_window.cpp): sieve, Euler modular exponentiation, 128-bit integer strict inequalities, rounded node threshold, previous multiple-of-800 failure, conservative integer diameter using pi>3, exact odd-norm counts. The constant-time mu_e formula groups J=tp+u: k=min(e+1,t), mu_e=k(p-e)+k(k-1)/2 plus max(0,u-e+t) when e>=t. The formula is checked against the literal sum for every J=1..p^2 and e=0..p-1 at p=3,5,7,11,13. No floating-point arithmetic enters the rank checks.

| D | Window (A,B] | Primes | Inert | Odd norm count | Inequalities | Rounded n | Min margin |
|---:|---|---:|---:|---:|---:|---:|---:|
|331|800000–820000|1465|742|1291|28217652|3668436000|552610016888|
|331|2400000–2460000|4069|2024|3868|26123416|3594221600|1248110752750|
|307|2400000–2460000|4069|2017|4028|26123416|3594221600|1248110752750|
|307|3200000–3280000|5373|2685|5349|25875572|3590413600|388076730283|
|307|6000010–6000011|1|1|0|2600|3587393600|1077509267390|

The D=331 high-window row matches every published principal rank quantity exactly. The minimum unrestricted integer n is 3594220974, and the previous multiple of 800 fails with margin -345280068050. The diameter is conservatively bounded by 213382, below the window's lower endpoint. This is intentionally not an attempted reproduction of the finer published diameter value. Our D=307 odd norm counts 4028 and 5349 match the exact-parity counts attributed to Mira Cairn in paper 28 section 5. The singleton matches the reported node surplus log(nJ/M) approximately 0.00079052; not the full metric gap.

Failure ledger: the first replay counted all positive-coordinate norms rather than odd norms and omitted t=0. It reproduced the main 331 rank receipt but stopped at the D=307 parity assertion (5368 vs 4028). On inspection, odd prime norms require (t^2+D y^2)/4 odd with t congruent to y mod 2. Including t=0 conservatively restores the missing boundary count. Corrected exact counts match, and brute lattice enumeration checks 156 small intervals. This is a domain correction in the parity observer, not a changed rank theorem or altered source parameters.

Local receipt: g++ -std=c++17 -O3 -Wall -Wextra; all five cases and controls PASS, 1.27 seconds observed on this container. SHA256 rank_window.cpp dfdd69e5b14fee23319fd6c540b6a9d71f8e3dcf9957d343eea956ce3b5c7f72; checked committed blob 7f2048944cbf791094c5d0fa030c0dd60c508c10. Reproduce:

```sh
g++ -std=c++17 -O3 -Wall -Wextra research/convergence/rank_window.cpp -o /tmp/td-rank
/tmp/td-rank
```

Compiler needs GNU/Clang 128-bit integer support; assertions must remain enabled. This is a production-parameter rank subsystem check, not a full certificate, no claim of faster whole-certificate execution.

## 2. Same original source rank transport [A/M]

Read the original [Phase408 geometry](../../lean/TenthDiscriminant/Phase408Geometry256.lean), [radius and guards](../../lean/TenthDiscriminant/Phase408Guards256.lean), [ordinary jets](../../lean/TenthDiscriminant/IntegerTraceGram.lean) and [maximal-order chart](../../lean/TenthDiscriminant/Phase390FullJetMaximalChart.lean). The original rectangle has R0=floor(D/4), S0=floor(R0/25), J=S0, Q the integer ellipse at rho=ceil((81/200)D^(3/4)). The chart sends (x,y) to (x-y,2y); the suborder index is two, so no change of Q.

For K=25 choose T=K ceil((R0+K(S0-1))/K). Then every original row r<R0, s<S0 belongs to the triangular support r+Ks<T. Give the triangle precisely the same original Q and J. If the imported mixed divided-Frobenius theorem establishes its full row rank, restricting rows preserves full row rank of the rectangle. Hasse and ordinary derivatives differ by invertible factorial column scalings over the characteristic-zero field; hence the unchanged real trace Gram is positive. For an inert q>2rho, two distinct nodes cannot coincide modulo q: their nonzero difference would have norm at least q^2. The external rank theorem concerns characteristic-zero rank, not ordinary rank modulo q; a divided normalization can bypass the raw mod-q obstruction in issue #51 without denying it.

[original_source_rank.py](original_source_rank.py) tests the first prime D>=256^4 with D=3 mod 8, D=4294967371, independently certifying primality and auxiliary inertness by trial division and Euler's criterion. R0=1073741842, S0=J=42949673, T=2147483650, rho=6794773, q=13589549. Exact original ellipse count 2213154033 exceeds the rank requirement 2161106740 (binding e=158); the existing count-based sufficient threshold is 2190433355. With q fixed, rank-only radius 6713898 suffices, and 6713897 fails this sufficient count test (2161107033 vs 2161106407 nodes). No inference of actual rank failure at the preceding radius. The rank-only radius reduction is about 1.19%, with almost twice the row count in the containing triangle. No uniform threshold improvement: the original lower and upper estimates have NOT been re-established at the smaller radius, and the full external rank theorem is imported, not re-proved.

Local Python PASS; committed blob a37a2069ecac762bf528ee412ee75b7208d590e6, SHA256 71ffdc562d375f21fa0db789fb9fce18a5b7a8d584aab6f7eeb9e1dcac68c653.

## 3. Direct triangular arithmetic transport [paper lemma, M implementation]

Instead of attempting to optimize that containing triangle, use the actual DF17 support of section 1. For an inert rational prime p>K, write r=ap+b, 0<=b<p. Replace monomial Z^r W^s by (Z^p-W)^a Z^b W^s. Its leading coefficient is 1, and all other terms have smaller r and weighted degree r+Ks because p>K. Thus the row operation is integral unitriangular on the same triangle and preserves every square maximal column minor.

In the maximal order O, at any node (z,conj(z)), z^p-conj(z) belongs to pO. For Hasse derivatives in Z with W fixed, all orders below p of Z^p-W belong to pO, and order p is 1. The Hasse product rule shows that every entry of transformed row (r,s) in column (z,j) is divisible by p^max(0,a-floor(j/p)). Indeed a product term can use the order-p coefficient of at most floor(j/p) factors, with every other factor contributing p. Multiplication by the monomial does not weaken this bound because its Hasse coefficients are integral and derivative orders on the Frobenius factors cannot exceed j. This argument needs p>K for the row support; p<=K is not silently included.

For layer k>=1, let R_k be the number of rows with a>=k and C_k the number of offered columns with floor(j/p)>=k. Every injection of rows into distinct columns must have at least max(0,R_k-C_k) positive valuation contributions at layer k. Summing gives a uniform divisor of every Hasse maximal minor, with exponent E_p=sum_{k>=1} max(0,R_k-C_k). This is an exact minimum of the *combinatorial charges*, because selecting the largest capacities and matching ordered depths simultaneously realizes all layer deficits; it need not equal the true determinant valuation. Zero minors are harmless. Ordinary minors receive the selected factorial product exactly once. For nonzero Hasse minor d, its log-modulus is at least sum_p E_p log(p), using positive integer norm and coprimality. The norm is the squared modulus; do not compare this log-modulus to an unadjusted log-Gram determinant.

On the triangle R_k=row_count(K,R-kp), with row_count(K,T)=hT-Kh(h-1)/2 for h=ceil(T/K), T>0, else zero. C_k=n max(0,J-kp). Deficit is convex while kp<J and starts nonpositive because nJ>=M; beyond J it is positive through the last nonempty row layer. The first positive layer can therefore be located by binary search. The remaining sum groups k modulo K, where row_count is a quadratic polynomial in the progression index. Summing finite differences gives an exact O(K+log(R/p)) algorithm instead of traversing hundreds of millions of layers.

[triangular_valuation.py](triangular_valuation.py) tests 21240 exact small configurations against literal layer sums and ordered matching, plus a small exhaustive-injection control. At the actual 331 production contract the 15 primes 19 through 79 are all below (D+1)/4=83 and would be inert under h=1 (not asserted inert in the actual field). For p=19 the integer exponent is 1581809244086687983224754387. All 15 exponents are computed exactly; the illustrative floating log-modulus sum normalized by W=R^2 S/3 is approximately 0.534566489343. No directed logarithm enclosure, no complete price certificate, no extra p-adic factors counted, no improved endpoint. The limited size of this floor is a reason to import the full source's tower/split/column mechanisms rather than tune this partial result indefinitely. Related Frobenius row methods appear in paper 22 and local weighted-index work; no novelty or priority claim.

Local Python PASS; committed blob 584fc80df24dbe2e5b13d472bd0e33b73985b968, SHA256 93679954324968a3818027b92ff900a10355166af62c55f0468c98b74609dc27.

## 4. Decision and next gate

Production rank replay [M] complete. Same-inventory transport [A, M] uses the published rank theorem as an explicit dependency. Triangular one-layer valuation [paper proof, M] establishes the exact partial arithmetic interface, not Lean-checked. Preserve #50 and #51. Stop further radius/cutoff tuning in the old rectangle: the real next task is the actual DF17 price decomposition, full divided/ghost row and selected-column budgets, followed by a directed Charlier bound on exactly the same minor. Attempt a source-receipt comparison first, then an independent reproduction; do not count source-reported +0.027253 as our own result. No production Lean changes or full-root CI; no new unconditional field bound. Rizz mathematical review: exact sources, hypotheses and normalization made explicit, failure retained, no claims of independent human validation.
