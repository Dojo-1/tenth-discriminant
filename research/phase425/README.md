# Phase 425: two-sided higher primitive extrema; P2 half-period counterexample

Parent: the completed Phase424 alternating-extrema commit. Preserve the verified determinant proof at 7b5cb9132a915b32b21e0b34525b1fd103685b52, with no change under lean/, no additional CI, no main write. This is paper-level analytic deduction plus bounded exact arithmetic, not a new Lean theorem.

## Both boundary extrema for every higher even primitive

For m>=2, F_m(theta)=sum chi(n) cos(n*theta)/n^(2m+1). The first term of F_m(0)-F_m(theta) is 1-cos(theta). Bound every remaining absolute difference by n^2*(1-cos(theta))/n^(2m+1), giving c_m=2-zeta(2m-1)>3/4. For F_m(theta)-F_m(pi), write phi=theta-pi, so cos(n*theta)=(-1)^n cos(n*phi); the first term is 1+cos(theta). Exactly the same tail bound gives F_m(theta)-F_m(pi)>=c_m*(1+cos(theta)). Thus maximum at zero and minimum at pi, unique modulo 2*pi. The sign (-1)^(m+1) in the even-primitive Fourier identity alternates the actual primitive extrema. This uses absolute convergence and the classical Gauss-sum identification from Phase423. It does not resolve m=1, where the bounding harmonic series diverges.

In particular P4(0)<=P4(t)<=P4(d/2). Its exact oscillation is W4=P4(d/2)-P4(0)=(2-chi(2)/16)*d^(9/2)*L(5,chi)/(16*pi^5). With C=(s+1)*(s+2)*(s+3)*N^(-s-4), Phase423 E3 is C times [the weighted mean of P4 over the tail, minus P4(N)]. The weight is the probability density (s+4)*N^(s+4)*t^(-s-5), t>=N. Thus for N=md, 0<=E3<=C*W4; for N=(m+1/2)d, -C*W4<=E3<=0. At an arbitrary cutoff include the extra signed P1(N) and P3(N) terms in the integrated tail identity; the weighted-mean remainder formula itself remains valid. These are two-sided analytic enclosures and do not imply uniform positivity of the finite signed sum.

## Exact adversarial test

The Phase424 source is extended to compare the minimum of each quadratic interval polynomial V+2*U*x+b*x^2=2*(P2(n+x)-P2(0)) against H4/4=2*(P2(d/2)-P2(0)). H4=sum_(1<=n<d/2) chi(n)*(d-2*n)^2-h*d^2, with h=mu. Endpoints are tested exactly; a convex interior minimum is checked when b>0 and -b<U<0, using the integer comparison (4*V-H4)*b<4*U^2. The full-period maximum instrument remains unchanged.

For 5<=d<=50000, all 15193 fields and 379732226 unit intervals were checked. Full-period maximum failures 0; first-half monotonicity failures 2107; half-period minimum failures 1799. The first minimum counterexample is d=127, n=52, U=-12, V=-5584, b=5, H4=-22400. At x=1, 2*F2(53)=-5603, whereas 2*F2(127/2)=-5600, giving P2(53)-P2(127/2)=-3/2. This also supplies an explicit endpoint rather than merely a stationary-point witness. No extrapolation beyond the bounded test for the maximum conjecture.

Reproduce:
    g++ -O3 -std=c++17 research/phase425/primitive_extrema.cpp -o /tmp/primitive_extrema
    /tmp/primitive_extrema 50000

The Phase424 half-period sign certificates through 5000 are retained, not rerun or expanded here. Higher extrema and the two-sided E3 bound are deductions conditional only on the classical identifications, not independently kernel checked. The unresolved frontier remains the global P2 maximum and the finite signed Abel contribution, not the magnitude of the higher primitive remainder. The failed half-minimum conjecture is retired, not replaced by a weaker untested statement.
