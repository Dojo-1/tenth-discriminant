# Phase 429 — Poisson compensation for principal rational rays

Paper-level analytic deduction with exact rational guard certificates; no new Lean theorem, independent review, priority claim, or unconditional zero-exclusion theorem.

## 1. Actual field and two-sided theta identity

Let K be an imaginary quadratic field of absolute fundamental discriminant d>4 and class number h. Put Y=sqrt(d)/2, x=pi/Y. For each ideal class C take the norm-normalized positive binary quadratic lattice, and let Theta_C(t) sum exp(-x*t*Q_C(v)) over its vectors including zero. The normalization has determinant-one Gaussian matrix; its dual is integrally equivalent by rotation, giving Theta_C(t)=t^(-1)*Theta_C(1/t). With the two units +/-1, the usual Epstein and ideal-class identity is, for real 0<s<1,
  Gamma(s)*x^(-s)*zeta_K(s)
    = -h/(2*s*(1-s))
      + (1/2)*sum_C integral_1^infinity (Theta_C(t)-1)*(t^(s-1)+t^(-s))dt.
This is the classical analytic identity used in Phase412. It remains an external theorem rather than a new formal bridge. In the principal class the rational vectors +/-m occur with Q=m^2. All integrands are nonnegative. Put S_x(t)=sum_{m>=1} exp(-x*m^2*t); retain these rays and discard the other positive contributions.

For 1/2<s<1 and delta=1-s, Tonelli and the gamma integral give int_0^infty S_x(t)t^(s-1)dt=Gamma(s)x^(-s)zeta(2s). Decreasing Gaussian integral comparison gives S_x(t)<=sqrt(Y/t)/2. One-dimensional Poisson summation (Jacobi transformation; see NIST DLMF 20.7(viii)) gives S_x(t)=(sqrt(Y/t)-1)/2+sqrt(Y/t)*sum_{m>=1}exp(-pi*Y*m^2/t). On 1<=t<=Y the first term is nonnegative, so integrate it as a lower bound and drop the tail after Y. For Y>=1,
  int_1^infty S_x(t)(t^(s-1)+t^(-s))dt
    >= Gamma(s)x^(-s)zeta(2s)
       -sqrt(Y)/(2*(s-1/2))
       +sqrt(Y)*(1-Y^(1/2-s))/(2*(s-1/2))
       -(Y^delta-1)/(2*delta)
    = Gamma(s)x^(-s)zeta(2s)
       -Y^delta/(2*(s-1/2))-(Y^delta-1)/(2*delta).
The leading square-root loss cancels between the Gaussian upper and Poisson lower integrals. Therefore
  Gamma(s)x^(-s)zeta_K(s) >= Gamma(s)x^(-s)zeta(2s)
       -h/(2*s*delta)-Y^delta/(2*(s-1/2))-(Y^delta-1)/(2*delta).
This is a one-sided bound on the actual Dedekind zeta function with the class count and unit factor preserved. No finite Liouville assumption, determinant ceiling, or zero hypothesis is needed. The lower bound omits nonprincipal rays; it is not an equality or a claimed optimal estimate.

## 2. Uniform rational guard

Let 1<=h<=H<=Hmax, choose rational c>0 and delta=c*H/sqrt(d)=c*H/(2Y), and set s=1-delta. Choose Y0=2^k, k>=4, and Y>=Y0. Define
  u=c/(2Y0), D=u*Hmax, ell=7k/10, E=D*ell.
Require D<1/2 and E<1. The finite Taylor sum through degree four of exp(7/10) exceeds 2, so log(Y0)<ell. Since log(Y)/Y decreases for Y>=Y0, delta log(Y)<=E and delta<=D. Also delta/H<=u, delta log(Y)/H<=u*ell.

Jensen on the exponential density gives Gamma(s)>=1 for 0<s<=1 (the function t^(s-1) is convex), and zeta(2s)>=zeta(2)=pi^2/6. As Y>=16>pi, x=pi/Y<1; x^delta=exp(-delta log(1/x))>=1-E. Thus
  (2*s*delta/H)*Gamma(s)x^(-s)zeta(2s)
    >= (c*pi_lo/6)*(1-D)*(1-E) = L,
where pi_lo=314159/100000.
Use exp(v)<=1/(1-v) and exp(v)-1<=v/(1-v) for 0<=v<1, with v=delta log Y. Multiplying the loss from section 1 by 2*s*delta/H and using s<=1 gives
  s/H * [(delta/(s-1/2))*Y^delta+(Y^delta-1)]
    <= u*[1/(1/2-D)+ell]/(1-E) = B.
The pole debt normalized by H is h/H<=1. Hence G=L-1-B>0 suffices for zeta_K(s)>0.

Since zeta(s)<0 on (0,1) and zeta_K(s)=zeta(s)L(s,chi_D), this forces L(s,chi_D)<0. The Dirichlet class-number formula implies L(1,chi_D)=pi*h/sqrt(d)>0; continuity gives a real beta in (s,1). In particular
  d>=4Y0^2, 1<=h<=H<=Hmax, G>0
    implies a real zero with 1-beta < c*H/sqrt(d).
Choose H=h for a bound in terms of actual class number. This is zero forcing, not exclusion. Antecedent fields need not exist.

## 3. Matched sufficient guards

Use the same c,Hmax,Y0,D,E and pi bounds for each:
- Uncompensated all rays: drop the complementary half, so use normalized loss at most c/(2*floor(sqrt(Y0))*(1/2-D)) and guard L-1-loss.
- Phase412 finite 16-ray comparison: A16=sum_{m=1}^16 m^-2; require 16^2*pi_hi/Y0<=1 and positive bracket. The Phase412 elementary integral estimate gives guard
  c/pi_hi*(1-D)*[A16*(1-E-D)-16*pi_hi/Y0]-1.
The bracket-positivity guard is necessary for the direction of multiplication by the lower bound on s. These compare sufficient inequalities, not exact zeta values. A negative guard cannot prove absence of a zero or impossibility of a sharper finite-ray instrument.

The new loss is logarithmic in Y before normalization as delta=O(1/Y), compared to order sqrt(Y) for the dropped-complement loss. At fixed H and large d the leading constant 6/pi was already identified asymptotically in Phase412. The present contribution is an explicit effective compensated guard approaching that constant and its matched comparison, not priority for the asymptotic or the classical theta identity.

## 4. Explicit certified examples

Exact guard arithmetic in poisson_guards.mjs:
- Hmax=100,c=2,Y0=32768, so d>=2^32: D=25/8192, E=525/16384, L=40690015994027/40265318400000, B=101875/258247956, G=2932646007321959967/288845449291366400000>0.
  At that same c and domain, the finite 16-ray and uncompensated all-ray sufficient margins are negative.
- Hmax=1,c=2,Y0=512: d>=1048576.
- Hmax=1,c=193/100,Y0=2048: d>=16777216.
- Hmax=10,c=193/100,Y0=16384: d>=1073741824.
- Hmax=100,c=39/20,Y0=65536: d>=17179869184.
These statements are conditional on classical analytic identities and the field hypotheses. The guard checks do not isolate an actual zero and do not rule one out.

References: Phase412/README.md (same normalized Epstein identity and previous finite-ray guard); NIST DLMF theta lattice-parameter transformations https://dlmf.nist.gov/20.7.viii ; standard analytic class-number and Dedekind factorization formulas. No claim that these specific inequalities are novel in the literature.
