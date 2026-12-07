# Phase 424: alternating primitive extrema and half-period directed certificates

Parent f06aaf3cb0c08f2d04fca1e04e76bc60023a8442. The exact previously verified determinant head 7b5cb9132a915b32b21e0b34525b1fd103685b52 is unchanged. No new CI, no public-main write. No new Lean theorem or uniform zero-exclusion claim.

## Mathematical deduction

For the Phase423 mean-zero primitives, the classical primitive odd quadratic Gauss-sum identification gives
P_(2m)(t)=(-1)^(m+1)*2*d^(2m+1/2)/(2*pi)^(2m+1)*F_m(2*pi*t/d),
where F_m(theta)=sum chi(n) cos(n*theta)/n^(2m+1). The elementary inequality 1-cos(n*theta)<=n^2*(1-cos(theta)) gives F_m(0)-F_m(theta)>=(2-zeta(2m-1))*(1-cos(theta)). For m>=2, the coefficient is >3/4 by the integral comparison zeta(3)<5/4. The alternating full-period extrema follow, but m=1 remains critical (the harmonic upper comparison diverges). These are paper-level deductions using external classical identities, not new kernel results.

At N=md or N=(m+1/2)d, odd-indexed primitives vanish by reflection. For s>0, the remainder E3 in Phase423 equals
(s+1)(s+2)(s+3)*[-P4(N) N^(-s-4)+(s+4)*integral_N^infinity P4(t)t^(-s-5)dt].
At N=md this is nonnegative, so the third-order lower certificate requires no absolute E3 penalty. At N=d/2 the exact Fourier evaluation gives P2(d/2)=(chi(2)/4-1)*P2(0), so the second boundary term is positive. P4(d/2)-P4(0)=(2-chi(2)/16)*d^(9/2)*L(5,chi)/(16*pi^5). The P4 minimum bounds E3 from below by minus this difference times (s+1)(s+2)(s+3)N^(-s-4). Use eight-coefficient directed L(3), L(5) enclosures with integral tail bounds, or exact local coefficients. In the half-period arm normalize L(s)/s by 2^s and use integer endpoint weights after multiplying the time coordinate by two; this includes the fractional last interval for odd d exactly. Take the maximum of valid previous and new lower bounds, never weaken them. No assumption of the P2 maximum conjecture is needed.

## Executed finite controls

C++ sweep d<=50000: 15193 fields, 379732226 unit intervals (the implementation checks the full period, more than the proposed half-period), no Bernstein or exact polynomial maximum failure. 2107 fields violate the stronger first-half monotonicity sufficient condition tested on complete unit intervals, first d=127. 668 independent weighted-character endpoint checks and 405436 direct character checks on the specified subset. The global P2 maximum remains a conjecture. The exact integer polynomial is V+2Ux+bx^2 with U=P1(n), V=2*(P2(n)-P2(0)), b=A(n)-mu; check endpoints and the interior vertex if b<0 and 0<-U/b<1. Class number interpretation of mu is external; integer positive mu is checked. No extrapolation.

Python matched sweep d<=5000: all 1522 fields certified on [1/2,1] with half-period third-order lower bound. First-order half-period arm passes 1506/1522, with 16 explicitly preserved sufficient-test failures. Full-period third Fourier arm 2956 nodes, 9649023 finite terms, full-period extremal 2932 nodes, 9617755 finite terms; half-period third 3802 nodes, 5366252 terms. Fourth extremal bound at half-period yields no additional node gains. Exact half-boundary arm 3794 nodes, 5362044 terms. All 1522 exact half P2 and P4 boundary controls pass. 44.4% fewer finite Abel terms in half-third than full-third, not equal per-node cost or wall-clock superiority. Character generation and higher-primitive audit costs remain separate. Earlier full run timed out; completed 2000 and 5000 receipts are separate overlapping domains. No general zero-free region; no independent mathematical review. Classical Gauss-sum, Dirichlet series and functional-equation identifications external to Lean.

Reproduce:
    g++ -O3 -std=c++17 research/phase424/primitive_max.cpp -o /tmp/primitive_max
    /tmp/primitive_max 50000
    python research/phase424/extremal_tail.py 2000
    python research/phase424/extremal_tail.py 5000

The source and receipt blob hashes are checked against the locally executed files. The empty aborted-run output is not part of this package.
