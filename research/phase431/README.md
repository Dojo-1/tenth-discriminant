# Phase 431 — conditional effective class-number bounds from a uniform prime profile

14 December 2026. Parent Phase430 9efee7f7e027a747f08e5994d7672af781c99744; analytic research only. Main's consolidated 256^4 theorem is not a premise of this route. This is a separate conditional consequence of the external uniform profile C1 discussed in PR #311, research/convergence/IDEAL_CHARACTER_BRIDGE.md at 16efde5f12a850f11b78a94db1783bb380ed0ae7. The source attributes C1 to the Mira Cairn paper 1, Appendix C.1. The underlying uniform theorem has not been independently reconstructed here; we do NOT promote it to a proved theorem in our repository. No claim of novelty or independent human review.

## Protocol
Compare a fixed-strip sign premise (Phase430) against an alternative explicit uniform prime-profile premise C1. These are different hypotheses, not a head-to-head claim of superiority or a proof that one implies the other. Freeze m grid {16,24,32,40,48,56,64,80,96} and H grid {1,2,3,5,10,20,50,100}. Establish a positive exact scalar exclusion margin at the first integer and nonpositive margin at its predecessor for all 72 cells. Use only a directed lower zeta bound common to the grid. Then enumerate all fundamental negative discriminants to the class-number-two ceiling, using saturation at 3. Check against direct signed reduced-form enumeration on all fundamental discriminants <=2235. Fail on any unmatched domain, ambiguous scalar comparison, primitive-form discrepancy or unexpected survivor. This is a reconstruction of an already explored grid, not a blind experiment.

## Explicit imported hypothesis A
For a primitive real quadratic character chi of conductor d>4, t=log d, write C_chi(x)=sum_{p<=x} chi(p)log(p)/p. Assume, uniformly for every x>=1 and integer K>=4,
    C_chi(x)>=-(8/K)log x-[t/2+2log K+t/(K+1)+30].
Only negative quadratic characters are needed here. Do not infer this profile from the finite experiments in PR #311 or the original trace-Gram theorem. It is the substantive open dependency for this route.

## Paper-level implication
For 0<u<=1/4, Abel summation and the absolutely convergent Euler product imply
    sum_p chi(p)log(p)/p^(1+u) >= -8/(Ku)-t/2-2log K-t/(K+1)-30.
The absolute contribution to L'/L from prime powers k>=2 is bounded by sum_{n>=2}log n/[n(n-1)]<3. Indeed the summand is decreasing for x>=2 and the sum is <=log(2)/2+2*int_2^infty log(x)/x^2 dx=1+3log(2)/2<3. Taking K=ceil(1/u) gives
    L'/L(1+u,chi) <= t/2+tu+2log(1+1/u)+41.
Integrate from v>0 to a in (0,1/4], then send v to zero using L(1)>0 for the negative primitive character (the classical class-number identity, not an effective lower bound) and continuity:
    log L(1+a)-log L(1) <= t*(a+a^2)/2 + C(a),
    C(a)=-2a log a+2(1+a)log(1+a)+41a.
Each Euler factor is at least (1+p^(-1-a))^(-1); consequently L(1+a)>=zeta(2+2a)/zeta(1+a)>=a*zeta(2+2a)/(1+a). With h=sqrt(d)*L(1)/pi (d>4, units=2), this proves the conditional bound
    h >= [zeta(2+2a)/pi]*[a/(1+a)]*exp(-C(a))*d^((1-a-a^2)/2).
For a=1/m, m>=16, use pi<22/7, e<11/4 and zeta(2+2/m)>=zeta(17/8)>38/25. The latter follows by 256 downward-scaled eighth roots plus the decreasing-integrand tail from 257 to infinity; the executable lower sum is 1541541854661/1000000000000. The elementary e bound follows by summing the exponential series through degree 5 and bounding the rest by (1/720)/(1-1/7).
We obtain a strictly positive lower envelope
    h > [266*m^2/(550*(m+1)^3)]*(m+1)^(-2/m)*(4/11)^(41/m)*d^((m^2-m-1)/(2*m^2)).
For positive integers H and m>=16, the sufficient exclusion h>H is certified by the purely integral test
    (266*m^2)^(2*m^2)*4^(82*m)*d^(m^2-m-1)
      > [550*H*(m+1)^3]^(2*m^2)*(m+1)^(4*m)*11^(82*m).
Monotonicity in d is immediate. The exact test, not the floating-point seed, establishes the crossing. The grid optimum is only the best within these nine choices, not a global optimum. C1 is the source of the effective lower bound; no new unconditional Siegel theorem follows.

## Exact certified ceilings
| H | m | conditional upper d |
|---:|---:|---:|
| 1 | 56 | 108063 |
| 2 | 56 | 443491 |
| 3 | 56 | 1012948 |
| 5 | 56 | 2867470 |
| 10 | 56 | 11768053 |
| 20 | 56 | 48295898 |
| 50 | 64 | 310910422 |
| 100 | 64 | 1271755158 |

These are more conservative numeric ceilings than Phase430, but do not assume the fixed-strip zero exclusion. No logical comparison between the premises is claimed.

## Finite closure (M)
By classical Gauss form-class correspondence, proper primitive reduced forms give h for every negative fundamental discriminant, including d=3,4. Enumerate a>=1, 0<=b<=a<=c with d=4ac-b^2<=443491, gcd(a,b,c)=1. Interior b>0 contributes two sign choices; b=0, b=a or a=c contributes one. Since d>=3a^2, the loop is exhaustive. Saturate counts at three (sufficient to identify h=1,2). All 134805 fundamental discriminants in this bounded domain have a represented class, and 682 independent direct signed-form counts on the smaller domain match exactly. The enumerator uses no known class-number list as input.

h=1: -3, -4, -7, -8, -11, -19, -43, -67, -163.
h=2: -15, -20, -24, -35, -40, -51, -52, -88, -91, -115, -123, -148, -187, -232, -235, -267, -403, -427.

Under C1, the ceilings 108063 and 443491 close these two classifications without invoking the determinant ceiling or a pre-existing global classification theorem. Under Phase430's separate sign hypothesis the smaller domains suffice as well. This is a conditional route to established classifications, not a claim that those classifications were previously unknown. Without either analytic input, the enumeration alone says nothing about d beyond its finite bound.

## Reproduce
    node research/phase431/c1_guard.mjs
    node research/phase431/reduced_forms.mjs
The exact function bodies were executed in JS code mode, then exported with Node invocation wrappers, not separately run in Node. All 72 scalar comparisons and their predecessors passed; the finite integer enumerator traversed 14056816 primitive nonnegative-b representatives. Counts are saturated; do not report them as total class numbers for h>=3. No new Lean verification, CI dispatch, main write, or human review. Next mathematical burden: independently reconstruct the uniform C1 profile (or establish an original verified substitute), not add more conditional scalar refinements.
