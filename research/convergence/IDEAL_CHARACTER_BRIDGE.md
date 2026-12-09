# Convergence VIII — all-class ideal inventory and the real-zero interface

9 December 2026. Continuation of PR #311. The main 256^4 theorem remains unchanged. This round is an arithmetic/analytic bridge, not an independent proof of a uniform zero-free region. Status: exact elementary identities, finite measurements (M), explicitly imported uniform theorem (A), conditional corollaries requiring review. No novelty or human-referee claim.

## 1. Preserve all ideal classes

For a negative fundamental discriminant -D, choose one proper reduced primitive positive form Q_C for each ideal class C. With a suitable class representative ideal a and an integral basis alpha_1,alpha_2, Q_C(x,y)=Norm(x alpha_1+y alpha_2)/Norm(a). For a nonzero alpha in a, the integral ideal (alpha)a^(-1) has class [a]^(-1). Conversely every integral ideal in this class arises this way. Two alpha give the same ideal precisely up to multiplication by a unit. Thus r_Q(n)/w, where w=#O_K^*, counts integral ideals of norm n in the inverse class. For primitive integral ideals (not contained in d O_K for any integer d>1), count only gcd(x,y)=1, since divisibility of alpha by d inside a is equivalent to rational ideal divisibility. The sign of the class label is immaterial when summing all classes but must not be discarded in a class-resolved inventory.

Let chi=chi_{-D}, and let a_chi(n) count integral ideals of norm n. The independent character formula is
    a_chi(n)=sum_{d|n} chi(d).
If b_chi(n) counts primitive integral ideals then the unique largest common integer divisor of an ideal gives
    a_chi(n)=sum_{d^2|n} b_chi(n/d^2),
    b_chi(n)=sum_{d^2|n} mu(d) a_chi(n/d^2).
At each prime power, k>=1, the local coefficient is exactly
    b_chi(p^k)=chi(p)^k+chi(p)^(k-1).
Here 0^0=1 at the ramified first power. Split primes give 2 at every positive power, inert primes give 0, and a ramified prime gives 1 at k=1 and 0 thereafter. Consequently for s>1,
    sum_{n>=1} b_chi(n)n^(-s)=zeta(s)L(s,chi)/zeta(2s).
This positivity and square-removal mechanism is classical and is used in the published [Mira Cairn paper 1](https://rstation.ai/problems/tenth_discriminant/papers/1); it is not presented as our invention.

The principal class suffices for the split inventory only under h=1. If a split prime is nonprincipal, both prime ideals are outside the identity class; treating it as inert changes the signed profile by exactly 2 log(p)/p. Thus for a principal-only pseudo-character chi_pr (ramification unchanged), and a finite x,
    C_chi(x)-C_chi_pr(x)=2 sum_{p<=x, split nonprincipal} log(p)/p.
This is an exact accounting identity, not an approximation or an estimate of infinite prime density. The numerical count controls use both classes when they are conjugate and distinct.

## 2. Finite all-class and rectangular determinant controls

[ideal_character_bridge.py](ideal_character_bridge.py) enumerates forms using |b|<=a<=c, discriminant -D, gcd(a,b,c)=1, b>=0 on the boundary |b|=a or a=c. For each form, 4a Q(x,y)=(2ax+by)^2+D y^2 gives integer-bounded exhaustive coordinate enumeration. Units w=6,4,2 are included in their proper cases. The separate character path uses prime symbols, multiplicativity, divisor sums and recursive square removal; it does not use the enumerated forms.

Both complete coefficient arrays agree at every positive norm <=20,000 for 15 fields (600,000 comparisons across the two arrays). The test set is D=3,4,15,19,23,67,163,179,211,227,251,283,307,331,10007. Examples:

| D | h from forms | split primes <=20000 | principal | nonprincipal |
|---:|---:|---:|---:|---:|
|19|1|1117|1117|0|
|163|1|1118|1118|0|
|179|5|1128|218|910|
|251|7|1104|150|954|
|307|3|1126|366|760|
|331|3|1123|360|763|
|10007|77|1118|4|1114|

Directed signed-profile corrections for D=307,331,10007 respectively are [6.072563510607,6.072563510608], [5.911079575115,5.911079575116], [8.917291082364,8.917291082365]. These are finite actual-field observations, not the conditional h=1 values used in Convergence VII.

The finite determinant control is deliberately simpler than the previous triangular Charlier route. Credit paper 1, Appendix C.1, and its Green / van Dijk / twinheterodox references. Let R be an odd inert prime with R^2>D, K>=2 an integer <=R, S=floor(R/K), W=R^2 S. Take R distinct z=u+v sqrt(-D) in the grid
    0<=u<ceil(sqrt(R sqrt(D))),
    0<=v<ceil(sqrt(R/sqrt(D))).
There are at least R grid points, both coordinate widths at most R, and the reductions modulo R are distinct in O_K/R O_K (the basis 1,sqrt(-D) is invertible there because R is odd and unramified). At each point use ordinary Z derivative orders j=0,...,S-1 with the W variable held fixed. The row support is the rectangle 0<=r<R, 0<=s<S, with RS rows and columns. Modulo R, substitution W=Z^R takes the monomials to distinct degrees 0,...,RS-1. Derivatives of Z^R of positive orders <R vanish, and all prescribed factorials are invertible. A nonzero row relation would yield a polynomial of degree <RS with R distinct roots of multiplicity >=S. Thus the determinant d is nonzero even modulo R.

For every inert prime p, including p=2, let a(r,s)=min(floor(r/p),S-1-s). The unitriangular row change to Z^(r-pa)(Z^p-W)^a W^s preserves the rectangle; every ordinary derivative of Z^p-W at a conjugate node is divisible by p in the maximal order. This includes derivative order zero by inert Frobenius, orders 1,...,p by the integer derivative factors and higher orders by vanishing. Hence the row change supplies a common p^a factor for every jet in that row. Its exact row exponent is
    E_p=sum_{k>=1} (R-kp)_+(S-k)_+.
The closed polynomial sum with kmax=min(floor((R-1)/p),S-1) is tested against 3,360 literal row sums. Taking the norm gives p^(2E_p) divisibility.

With T=2 sqrt(R sqrt(D)), both conjugate node magnitudes are <T. Factor T^(r+s) from each row and (R/T)^j from each column. Every remaining entry is bounded by 1. Hadamard gives
    log Norm(d)/W <= U,
    U=log(RS)/R+(1-1/R)log T+(S-1)log R/R.
This is a norm of a single square determinant, not a trace-Gram determinant. Define b_p=2E_p/W (0<=b_p<=1/p), and finite sums
    T_0(R)=sum_{p<=R} log(p)/p,
    Z_0(R)=sum_{p<=R, ramified} log(p)/p,
    L_0(R)=sum_{p<=R}(1/p-b_p)log(p).
Since sum_{inert} b_p log(p)<=U, the exact finite signed-profile inequality is
    C_chi(R)>=T_0(R)-Z_0(R)-2U-2L_0(R).
For x beyond an inert prime R, C_chi cannot decrease until the next inert prime; thus a bound at the last inert prime transports forward, but the code does not establish a uniform asymptotic estimate of the right-hand side. No assumption on small gaps between inert primes is needed. The numerical controls are deliberately weak finite bounds, not a claimed reconstruction of the constants in C1.

Six actual ordinary-jet determinants are materialized by exact Bareiss elimination in maximal-order coordinates: (D,R,dimension)=(3,5,10),(4,3,3),(7,3,3),(15,7,21),(19,13,39),(23,5,10). They satisfy nonvanishing mod R, every inert prime norm-divisibility check and the Hadamard upper. Additional finite signed-profile checks at 12 larger inert cutoffs pass. For D=331, R=257, S=64, the lower profile formula is in [-11.234318133576,-11.234318133575], the actual sum in [-0.700909808784,-0.700909808783]. We do not confuse this large slack with an optimal bound.

## 3. From an imported uniform profile to L(1)

For both parities, the indexed text of [paper 1, Appendix C.1](https://rstation.ai/problems/tenth_discriminant/papers/1) supplies the following uniform theorem (C1), used here as an explicit assumption, NOT independently proved by Section 2:
    C_chi(x)>=-(8/K)log x-A_K,
    A_K=t/2+2log K+t/(K+1)+30, t=log q,
    K integer >=4, x>=1.
The paper's complete verifier and full uniform proof have not been independently reviewed here. The finite determinant experiments above illustrate its mechanism but cannot prove it.

For u>0, Abel summation gives
    sum_p chi(p)log(p)/p^(1+u)
      =u integral_1^infinity C_chi(x)x^(-1-u)dx
      >=-A_K-8/(Ku).
The absolute higher Euler-power correction is at most sum_{n>=2}log n/[n(n-1)]<3. For example, its summand decreases on [2,infinity), and a sum-integral bound gives log(2)/2+2 integral_2^infinity log(x)/x^2 dx=1+3log(2)/2<3. Choosing K=ceil(1/u) for 0<u<=1/4 yields
    L'/L(1+u,chi) <= t/2+tu+2log(1+1/u)+41.
This argument uses the absolutely convergent Euler product at s>1 and does not assume a zero-free region to the left of 1.

Integrate from u=v>0 to a<=1/4. The integral has a finite limit as v decreases to zero:
    H(t,a)=ta/2+ta^2/2-2a log a+2(1+a)log(1+a)+41a.
Positivity of the primitive-ideal Dirichlet series, with b_chi(1)=1, gives
    L(1+a,chi)>=zeta(2+2a)/zeta(1+a)
               >=a zeta(2+2a)/(1+a).
For the first inequality either use the nonnegative ideal coefficients or directly compare real Euler factors. Taking v to zero using continuity of the nonprincipal L-function gives the explicit conditional bound
    L(1,chi)>=a zeta(2+2a) exp(-H(t,a))/(1+a)>0.
This is a preliminary lower bound, weaker than the source's stronger residue estimates. With a=2/(t+84), its normalized lower bound tends to 2 zeta(2)/e as t tends to infinity. The finite numerical evaluator bounds zeta from below by the first 64 terms plus the integral from 65 to infinity; it evaluates only a lower-bound formula, not the true L-value. At t=10,100,1000,10000 the directed lower endpoints for t times this preliminary bound are 0.102051226499,0.572825003274,1.082634582385,1.195075248848 respectively. The asymptotic claim refers to the exact zeta expression, not to the fixed 64-term approximation.

## 4. Direct real-zero corollary (conditional on C1)

For a primitive nonprincipal real chi, write e=0 or 1 for its parity and complete L by (q/pi)^((s+e)/2) Gamma((s+e)/2). Use the classical real-part Hadamard logarithmic derivative (Davenport; see [Dirichlet L-functions, functional equation and Hadamard formula](https://openmaths.org/courses/NT-DIRL/NT-DIRL-05.html), and [explicit zero-kernel identity](https://openmaths.org/courses/NT-DIRL/NT-DIRL-07.html)). The completed function has no Euler-product zeros to the right of 1, and the zero kernel has nonnegative real part for real s=1+u>1. For any nontrivial real zero beta,
    1/(1+u-beta) <= L'/L(1+u,chi)+t/2-log(pi)/2+psi((1+u+e)/2)/2.
Here all zeros are counted with multiplicity; retaining one is a lower bound on the zero sum. Since (1+u+e)/2<=9/8<2, the increasing digamma satisfies psi((1+u+e)/2)<=psi(2)=1-gamma<1. The last two gamma terms are <1 in total, so a safe upper is
    1/(1+u-beta) <= t+tu+2log(1+1/u)+42.
No derivative at s=1 or additional zero-gap theorem is required. Rearrangement gives
    (1-beta)t >= t/[t+tu+2log(1+1/u)+42]-tu.

For u=1/(100t), t>1, the normalized denominator is
    1+[42.01+2log(100t+1)]/t.
It decreases with t, since t times the derivative of the numerator is <2 and the numerator exceeds 42. For t>=1 it is <53 using log101<19/4. Thus the scaled gap is >1/53-1/100=47/5300>1/160. For q>=10^9, t>20, the denominator is <4 using log2001<8, and the scaled gap is >1/4-1/100=6/25. The inequalities involving e and logs are checked exactly in [zero_gap_transfer.py](zero_gap_transfer.py), using 8/3<e<11/4 and rational powers. For t>=2 the alternative u=t^-2 gives
    (1-beta)t >= 1/[1+(42+1/t+2log(t^2+1))/t]-1/t,
so the liminf along any sequence q->infinity with such zeros is >=1, **conditional on the uniform C1 input**. Directed examples of the scalar lower bound at t=100,1000,10000 are 0.613321392630,0.933900955084,0.992077527366. These are not measurements of actual zeros. The 6/25 corollary is stronger numerically than the particular 1/25 comparison in paper 1 Appendix F, but no novelty assertion is made; review whether this direct standard analytic route has already been stated. In particular the upstream C1 theorem, not these elementary comparisons, carries the substantive zero-free burden.

## 5. Reproducibility and boundaries

Run from research/convergence with assertions enabled:
    python ideal_character_bridge.py
    python zero_gap_transfer.py

Both ran in the local container. Exact arithmetic for forms, ideals, determinants, floor sums, and threshold comparisons; outward 50-digit Decimal arithmetic for illustrative log/exp/sqrt intervals, assuming correctly rounded standard-library transcendentals. The source transfer initially differed by one formatting line, then was corrected to match the executed source exactly. The literal-layer control count was corrected from an erroneous printed 3552 to the actual 3360 before publication. No failed mathematical check was silently promoted.

Executed SHA256 and Git blob:
- ideal_character_bridge.py: 503508c2c1b00e8c47ad66003c50f9959962b23ea8c447b9cf5a97d7d2a5d1df; 67ee0ae710bc81fa672d59238e1257c8e87b193e.
- zero_gap_transfer.py: 5a595863fe0247b7d7cbac829ee210162f4b4373f1a27e13e8500ec140b5481d; b81d2d94d48f83215ad5edf15a98b4eef368895b.

The form and character paths are independent algorithms but not independent authors. The six determinants and finite profiles do not establish C1 uniformly or resolve the prior Charlier theorem review. No new Lean result, full CI, merge, or independent human review. Next gate: reconstruct the uniform constants of C1 on both parities, including the small-cutoff case and passage between inert primes; separately review the Hadamard normalization and the explicit threshold comparison. Kill any claim of an independent zero-free result until the entire uniform input is justified. The principal/nonprincipal inventory gives an exact alternative lens for the primitive-ideal Mellin tail but should not be used as if the class group were known uniformly. Mathematical exposition review: preserve all prime types, correct direction of every bound, norm-vs-Gram distinction, conditional nature of the real-zero corollary, and recognizable provenance.
