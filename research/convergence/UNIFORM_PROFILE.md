# Convergence IX — uniform prime profile, both discriminant signs

9 December 2026. Continuation of PR #311 at d628839933e83cf3830271dad8b1c4259100efe8. Paper-level reconstruction and finite exact controls; not a new Lean theorem, independent human review, priority claim, or unconditional verification of the full research programme. The main 256^4 theorem is unchanged.

## 1. Statement and provenance

For a primitive nonprincipal real Dirichlet character chi of conductor q>=3, write t=log q and C_chi(x)=sum_{p<=x} chi(p) log(p)/p. The reconstructed claim is, for every integer K>=4 and real x>=1,

    C_chi(x) >= -(2/K) log x - t/2 - 2 log K - t/(K+1) - 16.   (UP)

[Mira Cairn, paper 1, Appendix C.1](https://rstation.ai/problems/tenth_discriminant/papers/1) gives a stronger intermediate inequality at its large inert-prime cutoffs and the relaxed uniform (C1). The indexed source text was inspected; direct page/supplement access failed. This note gives a self-contained reconstruction of the determinant and elementary constant ledger using a different sufficient large-cutoff guard. It is not a priority claim. Credit Green's determinant method and van Dijk's finite-field nonvanishing, as in the source. It replaces the unexplained C1 input in Convergence VIII with the proof below, pending review.

Dependencies: the standard correspondence between primitive nonprincipal real characters and signed fundamental discriminants Delta with q=|Delta|; splitting law chi(p) in the maximal order; reduction of conjugation to Frobenius in the inert residue field; norm multiplicativity and integral norms; elementary polynomial interpolation and Hadamard. The downstream real-zero transfer additionally uses the classical functional equation/Hadamard logarithmic derivative. No class-number hypothesis, Siegel-zero exclusion, Charlier theorem, inert-prime gap hypothesis, zero-free estimate for L, prime-number theorem, or large finite enumeration enters UP.

## 2. Elementary prime estimates

Let c=2 log 2, theta(y)=sum_{p<=y} log p and M(y)=sum_{p<=y} log(p)/p. We use c<7/5.

For integer n>=2, every prime ceil(n/2)<p<=n divides binom(n,floor(n/2)), so theta(n)<=theta(ceil(n/2))+log binom(n,floor(n/2)). If n is even the last log is <=n log 2. If n is odd the two central coefficients are equal, so it is <=(n-1)log 2. Induction from n=1 proves theta(n)<=c n. Taking floors gives theta(y)<=c y for real y>=1.

For integer n>=1, Legendre gives

    n M(n) - theta(n) <= log(n!)
       <= n M(n) + n sum_p log(p)/(p(p-1)).

Also n log n-n<=log(n!)<=n log n by monotonicity/integration of log. The higher-prime-power sum is <3: bound it by all integers n>=2, whose summand log n/[n(n-1)] is decreasing (differentiate and use log 2>1/2), then bound the sum by log(2)/2 + 2 integral_2^infinity log(y)/y^2 dy = 1+3 log(2)/2 <3. Therefore

    log n-4 <= M(n) <= log n+c.
    M(y) <= log y+c   (real y>=1).

Only the integer lower bound is used. Partial summation of theta gives

    sum_{p>K} log(p)/p^2
       = -theta(K)/K^2 + 2 integral_K^infinity theta(y)y^(-3)dy
       <= 2c/K.

The estimates are proved for the infinite domains stated; finite controls below are not their proof.

## 3. Same square determinant at an inert prime R

Consider an inert prime R with R>=16 K^2 and R^2>q. In particular R is odd, R>K. Put S=floor(R/K), N=RS, W=NR=R^2 S. Then S>=R/(2K), S<=R/K. Work in the maximal order of F=Q(sqrt(Delta)), for either sign of Delta, and choose exactly R distinct points z_i=u_i+v_i sqrt(Delta), w_i=conj(z_i), from

    0<=u_i<ceil(sqrt(R sqrt(q))),
    0<=v_i<ceil(sqrt(R/sqrt(q))).

Both widths are <=R; their product is >=R. Their residues in O_F/R O_F are distinct: since R is odd and does not divide Delta, 1,sqrt(Delta) is a basis over F_R (inertness also follows from the quadratic splitting law). For either embedding into C we have |z_i|,|w_i|<T=2 sqrt(R sqrt(q)). This is valid for real as well as imaginary quadratic fields; no use of positivity of the real norm is made.

Use rows Z^r W^s with 0<=r<R, 0<=s<S and columns the ordinary Z derivatives of orders j=0,...,S-1 at the R nodes, W held fixed. This is an N by N integral matrix, with determinant d. Modulo R, conjugation is z -> z^R. Substituting W=Z^R takes rows to distinct monomials Z^(r+Rs) of degrees 0,...,N-1. Ordinary differentiation commutes with this substitution in characteristic R because the derivative of Z^R is zero. A row relation would produce a polynomial of degree <N with R distinct roots, each of multiplicity >=S: the derivatives up to S-1<R imply the multiplicities since the factorials are units. Thus d is nonzero modulo R and nonzero in F.

The auxiliary positive integer is Daux=|Norm_F/Q(d)|. In the imaginary case this is the squared complex modulus; in the real case the signed field norm can be negative, so absolute value is indispensable.

For every inert rational prime p, including p=2, put a=min(floor(r/p),S-1-s). The row polynomial

    Z^(r-pa) (Z^p-W)^a W^s

is monic with remaining terms strictly lower in r and all exponents inside the same rectangle. Hence the row change is integral unit triangular. At conjugate nodes the zeroth jet of Z^p-W is divisible by p in O_F, by inert Frobenius. The positive-order ordinary jets up through p have a falling-factorial factor p, and higher orders vanish. The ordinary product rule therefore supplies p^a in every entry of the transformed row. This does not hold for Hasse derivatives without additional weights.

The row exponent is

    E_p=sum_{r<R,s<S} min(floor(r/p),S-1-s)
       =sum_{k>=1}(R-kp)_+(S-k)_+.

All primewise basis changes preserve the *same* determinant. Thus p^(2 E_p) divides Daux. Put b_p=2E_p/W. The factor two comes from the quadratic field norm, not from Gram augmentation. Also 0<=b_p<=1/p.

For a0=floor(r/p), summing min(a0,S-1-s) over s gives at least S a0-a0(a0+1)/2, including when a0>S. If R=ap+b, 0<=b<p, the exact floor identity gives (2/R^2)sum_{r<R}floor(r/p)>=1/p-1/R. Since sum r<R^2/2 and sum r^2<R^3/3, we get

    b_p >= 1/p - 1/R - 1/(2Sp) - R/(3Sp^2).    (1)

For the upper bound, factor T^(r+s) from each row and (R/T)^j from each column. Every remaining entry in either embedding has absolute value <=1. Hadamard supplies N^(N/2) for the residual determinant of each embedding. The total row degree is N(R+S-2)/2 and total derivative order N(S-1)/2. Multiplying the two embedding bounds gives

    log Daux/W <= U
    U=log(RS)/R+(1-1/R)log T+(S-1)log R/R.     (2)

The use of both embeddings is essential when Delta>0. This argument uses a square determinant, not the original trace Gram, and does not identify it with the discriminant of F.

## 4. Constant ledger and arbitrary cutoffs

Let I=sum_{K<p<=R, inert} log(p)/p. Combining (1), norm divisibility, (2), and the elementary theta and tail bounds,

    I <= U+c+I/(2S)+(R/(3S))(2c/K)
    2I <= 2U+2c+(log R+c)/S+8c/3.

In C_chi(R)=M(R)-2 sum_{inert}log(p)/p-sum_{ramified}log(p)/p, the inert and ramified small primes are disjoint, so their combined debit at p<=K is <=2M(K), not 3M(K). For the ramified primes p>K, the debit is <=t/(K+1) since the product of the distinct primes dividing q is <=q. Hence

    C_chi(R) >= log R-4 -2I -2(log K+c) - t/(K+1).

Since log T=log 2+(log R)/2+t/4 and S<=R/K,

    2U <= log R+t/2+c+(2/K)log R+4log R/R.

Using log R<=sqrt R (the maximum of log R/sqrt R is 2/e<1), R>=16K^2 and S>=R/(2K), we get

    4log R/R <= 1/K <= 1/4,
    (log R+c)/S <= 1/2+c/(8K) <= 1/2+c/32.

The entire constant debit is at most

    4+(23/3)c+1/4+1/2+c/32 < 7453/480 < 16,

where the rational number is the ledger after replacing c by 7/5. Inserting these inequalities yields (UP) at the large inert-prime cutoffs.

For arbitrary x>=1 there are two cases. If no inert prime is <=x, C_chi(x)>=0. Otherwise let R be the largest inert prime <=x. All subsequent contributions through x are nonnegative, so C_chi(x)>=C_chi(R). If R>=16K^2 and R^2>q, apply the large-cutoff argument and log R<=log x. Otherwise R<16K^2 or R^2<=q, hence log R<=2log K+log16+t/2. The trivial lower bound -M(R) is then >=-t/2-2log K-3c, using log16=2c. Since 3c<16, this implies (UP). No existence or spacing estimate for inert primes is needed. This also covers R=2, the boundary R^2=q, and nonintegral cutoffs.

## 5. Direct real-zero consequence, with the classical analytic input

Put t=log q. For 0<u<=1/4, partial summation of (UP) gives

    sum_p chi(p)log(p)/p^(1+u)
       >= -2/(Ku)-t/2-2log K-t/(K+1)-16.

The remaining Euler powers in L'/L(1+u,chi) have absolute contribution <3 by Section 2. Choose K=ceil(1/u)>=4. Then 2/(Ku)<=2, t/(K+1)<=tu, and log K<=log(1+1/u). Thus

    L'/L(1+u,chi) <= t/2+tu+2log(1+1/u)+21.

Use the classical completed-function identity for a primitive nonprincipal character with parity a in {0,1} at real s=1+u:

    sum_rho Re[1/(1+u-rho)]
      = L'/L(1+u,chi)+t/2-log(pi)/2+psi((1+u+a)/2)/2.

See the [functional-equation/Hadamard formula](https://openmaths.org/courses/NT-DIRL/NT-DIRL-05.html) and its [zero-kernel application](https://openmaths.org/courses/NT-DIRL/NT-DIRL-07.html). Every term of the real zero sum is nonnegative. For any nontrivial real zero beta in (0,1), retain its term. The digamma function is increasing on positive reals and its argument is <=9/8<2, so the gamma/conductor-constant remainder is <1 using psi(2)=1-gamma<1. Consequently

    1/(1+u-beta) <= t+tu+2log(1+1/u)+22,
    (1-beta)t >= t/[t+tu+2log(1+1/u)+22]-tu.          (3)

Choose u=1/(100t), t>1 for q>=3. The normalized denominator is 1+(22.01+2log(100t+1))/t. It decreases for positive t because t times the numerator derivative is <2 and the numerator exceeds 22. At t>=1 it is <33 (log101<19/4); at t>=20 it is <3 (log2001<8). Since q>=10^9 gives t>20, we obtain the explicit paper-level corollaries

    (1-beta) log q > 1/33-1/100 > 1/50       (q>=3),
    (1-beta) log q > 1/3-1/100 > 8/25        (q>=10^9).

As in Convergence VIII, u=t^-2 gives liminf (1-beta)log q>=1 along sequences of conductors tending to infinity with real zeros. These are bounds on putative real zeros, not numerical zero searches. They are stronger than the *particular* numerical comparisons in paper 1 Appendix F, but not a claim of the best known results: later rStation papers and other approaches have stronger large-conductor comparisons. No novelty or independent referee is claimed. The substantive theorem is the uniform determinant profile and the classical analytic transfer, not the elementary rational constants.

## 6. Controls and audit ledger

Run with assertions enabled:

    python3 research/convergence/uniform_profile.py

The log enclosures use integer fixed point 2^64 and a 24-term atanh series for log on [1,2], with tail <=3 z^49 for 0<=z<=1/3. All tested matrices and floor calculations are exact integers, including real quadratic norms. No floating log or square-root library is used.

Observed results:

- 4,158 literal rectangular layer/floor inequalities, including upper and lower exponent directions.
- 12 materialized determinants, six negative and six positive fundamental discriminants. Each checked nonzero norm modulo the selected inert prime, all inert norm divisibilities, and the two-embedding Hadamard upper. Delta=21, R=11 gives a **negative** signed norm (576-bit absolute norm), confirming the absolute-norm convention. The exact negative examples also distinguish split Frobenius and Hasse/ordinary jets.
- 12,000 directed elementary prime-bound samples.
- 640 finite uniform-profile checks across 20 signed fundamental discriminants and K=4,5,8,16: 238 large-cutoff, 402 small/no-inert, 476 with cutoff not equal to the last inert prime. Minimum observed slack >=19.541617324307. Large slack is a control, not a sharpness claim.
- Exact rational ledger and threshold checks, including exp(7/10)>2, 8/3<e<11/4, log101<19/4, log2001<8 and the two zero-gap comparisons.
- Executed local wall time 2.22 seconds, peak RSS 99,980 KiB, single run with shared log cache. No comparison to an external verifier runtime.

Source SHA256 7410a588387eb1056f155a38a4dbf7dd25a1631c5a56a64c9f8c7039599378cb; committed Git blob 1ac5f7e9793859dd998b16485e811877c9cc7a90, fetched and matched. Both the first run and timed replay completed. No failed mathematical check in this round; direct source-page retrieval failed, but the indexed Appendix C.1 text was available. The first cutoff choice was intentionally replaced by the simpler 16K^2 and R^2>q guard before testing; this is a sufficient condition, not a requirement on inert-prime spacing.

Evidence tags: the elementary derivations and UP are paper proof candidates pending mathematical review (A/H, not kernel-checked P); M attaches only to the finite controls and directed calculations. The classical quadratic and Hadamard facts are explicit mathematical dependencies. The previous dependence on accepting C1 as an unexplained uniform assertion is narrowed: there is now a full derivation available for independent checking. Do not equate the local finite tests with a proof of UP. Prior singleton Charlier review and original Lean semantic review remain open; no production Lean changes, full-root CI, merge, or human verification. Mathematical exposition review: preserve the actual signed discriminant, absolute norm, row basis and derivative convention, and the direction of each estimate. The next gate is a line-by-line adversarial proof review (especially finite-field interpolation, real embeddings, elementary uniform constants and zero-sum normalization) and a small Lean interface for the finite arithmetic/constant lemma. Stop if any hypothesis or inequality direction fails; retire the analytic conclusion until repaired. Do not optimize the numerical gap before this review.
