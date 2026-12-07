# Phase 428 — closing the class-number-one strip and forcing real zeros

Parent 05b650ba14c8e6c5890c62bda684917c768c0156. Retain the previously kernel-verified strict 256^4 actual-field theorem (formal head 7b5cb9132a915b32b21e0b34525b1fd103685b52; CI receipt 47762480184), not a newly verified build. Public main and the lean/ tree remain unchanged. No general zero-free result, RH result, improved determinant threshold, novelty claim or independent human review.

## 1. Restricted maximum principle

Let D=-d be a negative fundamental discriminant, d>4, h(D)=1. A prime ideal of norm p is principal, but every nonrational integer in K has absolute norm at least d/4 and rational integers have square norm. Thus all primes p<d/4 are inert, including exclusion of ramified primes in that range. Complete multiplicativity gives chi_D(n)=lambda(n) for 1<=n<d/4. The classical class-number identity gives the partial-sum mean mu_D=h(D)=1 (for d>4). The Phase423 primitive normalization has P2''=A_D-mu_D almost everywhere, P2'(0)=0, and reflection symmetry.

Phase427's directed universal arc implies F_D(t)=P2(t)-P2(0)<0 on [d/(512*pi), d-d/(512*pi)]. Its hypotheses and arithmetic receipt are retained, not re-executed here. The prior 256^4 theorem puts the remaining strip below N=ceil(256^4*100000/(512*314159))=2670180, using pi>314159/100000. This strip also lies strictly below d/4. Exact Liouville prefix tests through N give A_lambda(1)=1 and A_lambda(n)<=0 for 2<=n<=N. For 0<=t<=d/(512*pi), F_D agrees with F_lambda(t)=(sum_{n<=t}lambda(n)(t-n)^2-t^2)/2. Hence F_D''<=0 and F_D(0)=F_D'(0)=0. It is strictly negative away from zero in that strip; reflection handles the other strip. More explicitly F_lambda(t)=-t^2/2 on [0,1], F_lambda(t)=-t+1/2 on [1,2], and F_lambda(t)<=-t^2/2+t-3/2 for 2<=t<=N. Small d=3,4 have positive period mean and the first-unit quadratic formula, overlapping the universal arc; they do not need the mu=h=1 formula. Therefore every class-number-one field under the prior bound has F_D<=0 throughout its period, not every quadratic character. No RH premise is used.

## 2. Analytic upper bound

For real s>0, integer T>=1, set A=A_D and F=F_D. The ordinary Dirichlet series converges for s>0 by bounded character partial sums. Starting with partial summation,
L(s)=sum_{n<=T}chi_D(n)n^-s + s*integral_T^infinity (A(t)-A(T))*t^(-s-1)dt.
Substitute A=1+F'' and integrate twice; F and F' are bounded periodic functions, so the boundary at infinity vanishes. The exact formula is
L(s)=sum_{n<=T}chi_D(n)n^-s +(1-A(T))*T^-s -s*F'(T)*T^(-s-1) -s*(s+1)*F(T)*T^(-s-2)
+s*(s+1)*(s+2)*integral_T^infinity F(t)*t^(-s-3)dt.
By the restricted maximum principle, the last integral is nonpositive. If 4T<d and T<=N, all the known quantities use the universal Liouville prefix. Call the resulting finite upper expression U(T,s). Writing A_lambda(t), F_lambda(t) and the same finite sum for real T, differentiation between integers gives dU/dT=s*(s+1)*(s+2)*F_lambda(T)*T^(-s-3)<0 on 0<T<=N; the jumps of the Dirichlet sum cancel those of the partial-sum term, so U is continuous at integers. This proves monotonicity on the tested interval, not an asymptotic theorem. A negative upper value yields a real zero beta in (s,1) by L(1)>0 and continuity. Positive upper values before the crossing do NOT establish positivity of L.

## 3. Exact directed tests and finite consequences

Run boundary_prefix.cpp using C++17 with assertions enabled: 2670180 coefficients compared across linear SPF and independent prime-power toggles; 194622 primes; 9873825 reference toggles; every prefix after 1 nonpositive, minimum -1803 first at 2110931, final -678. All 2670180 interval-extremum checks pass. Twelve exact direct weighted checkpoint comparisons. The synthetic all-positive multiplicative sequence with mean fixed to 1 fails both the concavity and maximum checks; it is not an actual character.

Run sign_scan.cpp: P=10^18, each n^(-s) lies between scaled integers l,u. Start with exact square-root bracket for n^-1/2 and division bracket for n^-1, then repeated geometric means with n^-1. Each integer square root is corrected and verified by integer inequalities; the floating-point initial guess is not trusted. Directed signed sums and nonnegative rational boundary coefficient preserve lower and upper enclosures. First strict negative integer cutoff for k=2..10: 146,321,869,2700,9202,33375,125870,486373,1906904. All preceding integer cutoffs were certified nonnegative for the U expression, with zero ambiguous comparisons. In particular U(321,7/8)<=-231920597340246/10^18. Thus h=1 and 1284<d<256^4 imply a real zero in (7/8,1). At d>7627616 under the same assumptions, a real zero lies in (1023/1024,1). On 10800<d<=7627616 the successive thresholds satisfy 4*T_(k+1)<=36*4^k for k=5..9, so a real zero can be selected with 1-beta<6/sqrt(d). This is only a finite-range deduction from the certified ladder, not extrapolated to all conductors.

Run independent_audit.py: a third coefficient construction uses lambda(n)=sum_(j^2|n) mu(n/j^2), arbitrary-precision Python integer moment sums and direct eighth roots. All 2670180 prefix inequalities, twelve checkpoints, nine endpoint boundary coefficients and power enclosures checked. The entire 7/8 crossing is independently reproduced at 321 using direct integer eighth roots, with exact bracket [-231920597340879,-231920597340530]/10^18, inside the original directed bracket. This is algorithmic independence, not independent human authorship or a formal verification of the full analytic theorem.

## 4. Scope and reproduction

The restricted maximum principle combines classical identities, the prior checked determinant theorem, Phase427's computational arc, and this finite prefix test. The sign ladder is a new paper-level implication with exact finite arithmetic; it is not itself a Lean theorem, not an unconditional reduction of the determinant bound, and not a zero-exclusion argument. If an independently established uniform exclusion of zeros on (7/8,1) is supplied for negative primitive characters, the implication excludes class-number-one fields with d>1284 inside the old determinant bound. That additional premise is not established here.

From this directory, with C++17 and Python 3:
    g++ -O3 -std=c++17 -Wall -Wextra -Werror boundary_prefix.cpp -o /tmp/boundary_prefix
    /tmp/boundary_prefix > receipt.json
    g++ -O3 -std=c++17 -Wall -Wextra -Werror sign_scan.cpp -o /tmp/sign_scan
    /tmp/sign_scan > sign_receipt.json
    python independent_audit.py > audit_receipt.json

Assertions must remain enabled. PROTOCOL.md records the boundary experiment; SIGN_PROTOCOL.md explicitly follows an exploratory floating-point scan. All source and receipt contents are matched to executed local Git blob hashes. No new CI, main write, or Lean source modification.
