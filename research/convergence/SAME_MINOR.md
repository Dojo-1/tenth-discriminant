# Convergence VI — an alternative same-minor certificate for D=331 (9 December 2026)

**Status:** literature-dependent candidate singleton proof, with independently evaluated numerical components (M/A) and paper-level elementary bridges supplied here. No new Lean theorem, independent human review, global cutoff, or claim of mathematical priority. The 256^4 theorem on main is unchanged. The source verifier remains unavailable; the split-debit model deliberately differs from its published numerical receipt.

## 1. Fixed contract and nonzero minor

Put D=331, m=(D+1)/4=83, K=17, S=917647058, R=KS=15599999986, J=1996799998, n=3594221600, P=13000000000, C=m^4-1=47458320. Let Lambda={(r,s) in N^2:r+Ks<R}; M=R(S+1)/2=7157647053776470587 and W=R^2 S/3. All normalized logarithms below are **norm** logs divided by W, not logs of the entire trace Gram.

Assume h(-D)=1 for contradiction. The maximal order O=Z[omega], omega=(1+sqrt(-D))/2, is a UFD. Norm(x+y omega)=x^2+xy+my^2. Every nonreal element has norm at least m: for odd y use (2x+y)^2>=1, and for even nonzero y use y^2>=4. Thus a split prime p<m would contradict principal generation of a prime ideal of norm p; all such primes are inert (D is prime, with only D ramified). In particular 2 is inert.

Take the n nearest distinct lattice points z_i of O, ordered by radius with arbitrary ties. Tile by unit horizontal intervals in each row of height sqrt(D)/2, centered at the lattice sites. Cells have area sqrt(D)/2 and covering radius delta=sqrt(D+4)/4. Covering a disk shows the ith nearest point has radius at most sqrt(i sqrt(D)/(2 pi))+delta. With b=sqrt(n sqrt(D)/(2 pi)), choose rho=b+delta and eta=1/10000>=delta/b. Consequently |z_i|/rho <= (sqrt(i/n)+eta)/(1+eta).

Use [paper 22, Theorem 1](https://rstation.ai/problems/tenth_discriminant/papers/22) for rank. A direct trial-division and Euler-criterion calculation checks that q=2400001 is an inert prime. Since 2rho<q, distinct nodes are distinct modulo qO. The checks K<q<R<=q^2 and 1<=J<=R hold. For each e=0,...,floor((R-1)/q), put x=R-eq-1, update B by q floor(x/K)+(x mod K)-e starting at 0, and require n mu_e>B; writing J=aq+b', k=min(e+1,a), mu_e=k(q-e)+k(k-1)/2+1_{e>=a}max(0,b'-e+a). All 6500 inequalities pass with minimum margin 1416619917880. Hence the Hasse matrix H with rows (r,s) and columns (i,j), 0<=j<J, has a nonzero maximal minor. Its entry is binom(r,j)z_i^(r-j) conjugate(z_i)^s for j<=r, zero otherwise.

## 2. One integral priced matrix

Let S_C be the rational split primes <=C. Set c_j=prod_{p not in S_C} p^floor(j/p), a finite product. Use A=H diag(c_j) and choose a nonzero maximal minor Delta on column set I of cardinality M. This has the same selected columns as the nonzero Hasse minor. It is integral in O and its norm is a positive integer. No other choice of minor is made in the lower or upper bound.

For an inert p, use the local weighted Hasse algebra: all coefficients of order j, after multiplication by p^floor(j/p), lie in O localized at p. The algebra is closed under products by the Hasse product rule and superadditivity of floor(j/p). At (z,conjugate(z)), F=Z^p-W has its zeroth coefficient divisible by p (inert Frobenius), its coefficients 1,...,p-1 divisible by p, and coefficient p equal to 1. Thus F/p is integral in this weighted algebra. Also G=(Z^(p^2)-Z)^p has coefficients of order <p divisible by p (at least one constant factor in each product), and orders >=p are covered by the column weight. Thus G/p is integral in the same algebra.

For each s choose g_s(W)=prod_{i=0}^{s-1}(W-a_i), where a_i is the base-p^2 digit expansion of i in O, using the p^2 pairs of coefficients of 1,omega modulo p as digits. The first s indices meet every residue class modulo p^ell at least floor(s/p^(2ell)) times. Therefore g_s(w) is divisible by p^alpha_p(s), where alpha_p(s)=sum_{ell>=1}floor(s/p^(2ell)). W is held fixed in every Z jet.

For p>=K use the monic row polynomial F^a Z^(r-pa) g_s(W) with a=floor(r/p), extracting exponent a+alpha_p(s). For p<K use a=min(floor(r/p),floor((R-1-r-Ks)/(K-p))), b=floor((r-pa)/p^3), and row F^a G^b Z^(r-pa-p^3 b) g_s(W). Replacing a leading Z^p by W increases weight by at most K-p, which is covered by the guard; all lower terms of G lower Z degree; g_s lowers W degree. Each basis is integral unit triangular in lexicographic (r,s) order on the original Lambda. The row exponent is a+b+alpha_p(s).

The identity sum_Lambda a=sum_Lambda s for p<K follows by counting layers: a>=k iff r>=pk and r+Ks<=R-1-(K-p)k. Shift r by pk to get the smaller triangle of parameter R-Kk. This is also the number of rows with s>=k. Summing the floor lower bound for b gives a dyadic (and general small-prime) exponent at least
    sum s + (sum r-p sum s)/p^3 - M + sum alpha_p(s).
At p=3,5,7,11,13, take the maximum of this elementary bound and the compatible finite-jet row bound from [paper 64, Theorem 4](https://rstation.ai/problems/tenth_discriminant/papers/64):
    sum_{Lambda} [s+alpha_p(floor(r/p))
      +max(0,alpha_p(s)-C_p(J),floor(s/p^2)-floor((J-1)/p^3))],
where C_p(J)=max_{0<=j<J}(ceil(pj/(p^2-1))-floor(j/p)). This is an imported theorem, not an independently formalized result; the two local credits overlap and are not added.

At a split p, O tensor Z_p=Z_p x Z_p. The monic row Z^r prod_{i=0}^{s-1}(W-i) retains v_p(s!) in both components, since the binomial polynomial is integral on Z_p by density of nonnegative integers. This gives a unit triangular basis within Lambda. For p>C the retained column scaling also extracts sum_{(i,j) in I} floor(j/p); for p<=C this term is absent. If T=floor(M/n), b'=M-nT, the sum is at least B(p)=n sum_{0<=j<T}floor(j/p)+b' floor(T/p) by sorting the n copies of each derivative order. Here T=1991431761, b'=3464232987. At ramified D discard all valuation contributions.

Primewise row changes need not coincide: each is a determinant-preserving basis change used to bound the valuation of the **same Delta**. Combining norm divisibilities at distinct rational primes gives the lower norm-log bound. Only primes <=P are used. With F_r(t)=sum_Lambda floor(r/t), F_s(t)=sum_Lambda floor(s/t), the all-inert baseline at p>=K is F_r(p)+sum_{ell>=1}F_s(p^(2ell)). Hence for each split p (necessarily >=m) the debit from that baseline is precisely
    E(p)=F_r(p)-sum_{ell>=0}F_s(p^(2ell+1))-1_{p>C}B(p).
The ramified debit is the entire inert baseline at D. The lower bound is not a trace-Gram bound.

## 3. UFD price and slope interface

Use normalized nonreal primitive representatives (u,y) with u>=0,y>0,u=y mod 2, gcd((u-y)/2,y)=1, norm (u^2+Dy^2)/4. These represent associates modulo conjugation (units are +/-1 here). The pure-imaginary primitive representative is (0,2), norm D. Under h=1 each split prime has exactly one such representative of prime norm; every primitive representative factors only into powers of one orientation per split prime and at most one ramified factor. An inert rational factor, a pair of conjugate split factors, or two ramified factors violates primitivity.

Every factor of a composite of norm <=P has norm <=floor(P/m). The finite irreducible inventory is obtained by marking primitive products of two nonunit elements, including both relative orientations, one factor having norm <=sqrt(P/m) when marking reducibles up to P/m. Every factor of a primitive product is primitive; a real nonunit factor would violate primitivity. Under UFD, the remaining candidates are exactly the primitive irreducibles. For a multiset with d distinct nonramified factors, relative orientations contribute 2^(d-1) possibilities modulo global conjugation. Repetitions of a factor retain one orientation; the ramified factor contributes no orientation. Under the reductio assumption these products are distinct modulo units/conjugation.

The exact count and directed band evaluation of all primitive candidates, including the gross ramified correction, give an upper debit 11.57595014358850; see [split_loss_bands.cpp](split_loss_bands.cpp). The band assertions certify nonnegativity of the proposed E on occupied norm bands, allowing all composite lengths >=5 to be ignored for the credit. Distinct formal multisets of lengths 2,3,4 then give a lower composite credit 4.28806250096632 from [directed_price.cpp](directed_price.cpp). This subtraction does not depend on equality with the source split-debit number. It is conditional on the UFD premise, not on the actual class number of D=331.

Since C<m^4, only lengths 2 and 3 occur among composites of norm <=C. Excluding the pure-imaginary ramified element, the corresponding full subtraction gives exactly the hypothetical capped split first-power slope. Add the universal higher-power slope. The directed enclosure
    6.59423367303797 <= sigma <= 6.59424848860663,
where sigma=sum_p log(p)/(p(p-1))+sum_{p in S_C}log(p)/p,
is evaluated by directed_price.cpp. The composite price match in Convergence V is supporting evidence, not used as a substitute for these identities. See [PRICE_RECONCILIATION.md](PRICE_RECONCILIATION.md) for the numerical compression and the mismatch history.

## 4. Independent all-inert baseline

Let sr=sum r, ss=sum s, d_r=2sr/W. By Legendre, the sum over all primes of F_r(p) log p is the sum of log(r!) over Lambda minus the higher-power factorial contributions. Bound the latter above by sr times Sigma=sum_p log(p)/(p(p-1)). Compute Sigma by directed summation through X=100000 and bound the positive tail by (X+1)(log X+1)/X^2, via the all-integer majorant and integration of log t/t^2.

For r>=1, log(r!)>=r log r-r, with 0 log 0=0. Write f(x)=x log x-x and g(x)=(1-x)f(x), both nonpositive on [0,1]. Multiplicity of r is S-floor(r/K)<=S(1-r/R)+1. The total variation of g is <=2 (product of bounded monotone factors), its integral is -11/36, and f>=-1. Bounding the R-point Riemann sum error by the variation gives the normalized lower estimate
    d_r log R - 11/6 - 12/R - 6/S - d_r Sigma.
This uses no large prime enumeration and is evaluated downward.

To drop primes p>P, note P<R<2P, so F_r(p)=#Lambda_(R-p). For u=R-p, with h=ceil(u/K), the count h u-Kh(h-1)/2 is at most u^2/(2K)+u/2+K/8. Put f(t)=(R-t)^2/(2K)+(R-t)/2+K/8. Import [Dusart 2010, Theorem 5.2](https://arxiv.org/abs/1002.0442), the explicit Chebyshev estimate |theta(t)-t|<=0.2t/log^2(t) for t>=3594641. Here log P>23, so relative error <=delta'=1/2500 on [P,R]. Partial summation with the decreasing f gives the normalized upper tail
    (2/W)[(1+delta') integral_P^R f(t)dt + 2delta' P f(P)].
Replace the primary term at each p<K by the small-prime local basis bound of Section 2, subtracting the upper estimate sr/p. Use the correct log interval endpoint for signed corrections. Add the exact even tower for p>=K (only p^2<S contribute). The resulting independently computed all-inert baseline is >=19.919801030740, not the source's reported baseline.

## 5. Same-minor geometric normalization

Let u_i=z_i/rho, L=log(R/rho)-sigma. By the directed geometry and capped slope bounds, L is in [5.343355708053,5.343370523623], contained in [5.343,5.344]. The residual metric matrix of [paper 22, Section 8.2, equations 8.11–8.19](https://rstation.ai/problems/tenth_discriminant/papers/22) has entries
    B(L)_(r,s;i,j)=(r)_j exp(Lj) R^(-j) u_i^(r-j) conjugate(u_i)^s.
The exact identity is
    A_I = diag(rho^(r+s)) B_I(L) diag((c_j/j!) exp(sigma j)).
Therefore the row factor gives normalized log norm 2(sr+ss) log(rho)/W, and each selected column residual is
    h_j=j sigma-log(j!/c_j)
       =sum_N w_N (j mod N)/N >=0,
where N=p^ell, ell>=2, for all primes, plus N=p for capped split primes, with weight w_N=log p. This uses exactly the capped matrix from Section 2. The real scaling does not change the arithmetic lower bound or license a second subtraction.

Bound the selected-column residual by the entire nonnegative inventory, n copies of j=0,...,J-1. The identity
    sum_{j<J}(j mod N)=aN(N-1)/2+b(b-1)/2, J=aN+b,
implies the upper bound J(N-1)/2. Direct enumeration gives 2490986 nonramified primitive candidates up to C, thus at least as many candidates as split primes; bound each capped first-power term by J log C/2. For higher powers, sum exact residues for p<=100000 and p^ell<=J-1, then the geometric tail starting at N>J. Bound p>100000 using the same positive Sigma tail and sum j=J(J-1)/2. The normalized total column correction is <=0.004275717482.

For B_I(L) import the Charlier bound for one selected minor, including the nJ-M omitted-column correction. Its directed evaluation (60-digit Decimal with widened transcendental endpoints) from [charlier_metric.py](charlier_metric.py) gives correction <=0.412416075939 uniformly on the enclosing L box. The radial bound is <=12.211340368661. This is an application of the selected-minor bound, not an estimate of a sum of all minors. Combined upper <=12.628032162081 (using unrounded directed components).

## 6. Numerical certificate, tests, and remaining review

| contribution | directed bound |
|---|---:|
| all-prime primary lower | 20.881721686294 |
| prime tail upper | 0.004687037021 |
| corrected baseline lower | 19.919801030740 |
| full candidate debit upper incl. ramified correction | 11.57595014358850 |
| composite credit lower | 4.28806250096632 |
| complete column correction upper | 0.004275717482 |
| archimedean upper | 12.628032162081 |
| composed margin lower (from unrounded components) | **0.003881226037** |

Under the explicitly imported rank, finite-jet, Charlier and Chebyshev results, the derived same-minor bounds contradict one another if h(-331)=1. This is a literature-dependent candidate proof of an already known singleton exclusion; its paper arguments and imported hypothesis matching need adversarial review before promotion. It does not by itself establish the global cutoff 307 or 163, or formalize the original Gram theorem.

Run from research/convergence with Python assertions enabled:
    python same_minor_bridge.py
    python local_valuation_controls.py
    python same_minor_bridge.py --replay

The last command checks source hashes, rebuilds both C++ numerical programs with -Werror, runs them and the metric/local controls, verifies the expected directed receipt strings, and then evaluates the new scalar bridge. In this environment the combined command reached "PASS: all prior pinned numerical receipts and local controls reproduced" before a 90-second tool timeout; the separate scalar run completed and printed GAP SIGN POSITIVE. Thus every component was executed, but do not label the single-command wrapper an uninterrupted pass. The code prints a nonpositive sign if the calculation fails, rather than asserting the desired sign. The independent integer calculations use outward fixed-point atanh logs and square-root enclosures; Charlier retains its stated Decimal/pi trust boundary.

New standalone controls: 400 floor pairs, 220 finite-jet cases, 2401 residuals, 400 log-product overlaps; local controls: 36150 priced entries, 27 same-minor identities (24 nonzero), 6 cap identities, 2298 arbitrary bottom-order selections. These are finite algorithmic checks, not proofs of universal bounds. Explicit negative controls prevent inert/split/ramified or Hasse/ordinary conflation.

Executed source SHA256:
- same_minor_bridge.py: 76db55cc88a0eee8baa9fbbce179d8fec6b677704dbb8ef0d25498b71786c681
- local_valuation_controls.py: f9b3d1a752a209ba54b7c1ed580bb4ecc863ffd24036f7c061adfe6f79ae9c75

Both committed blob hashes matched their executed files. Earlier source component hashes are pinned in the replay wrapper. Preserve the earlier split-debit mismatch; do not identify this reconstruction with the unavailable paper 24/v2 verifier. Credit [paper 26](https://rstation.ai/problems/tenth_discriminant/papers/26) and [paper 28](https://rstation.ai/problems/tenth_discriminant/papers/28) for the external price decomposition and production contract.

**Next gate:** adversarially check the imported theorem hypotheses and the same-minor normalization; then transfer the pipeline to D=307 (with its actual parameters) rather than tune the already positive D=331 margin. Keep the existing 256^4 Lean proof and review issues unchanged.
