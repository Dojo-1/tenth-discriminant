# Phase 426 — The critical P2 conjecture, a universal Liouville kernel, and a Mellin obstruction

Paper-level derivation; no claim of novelty or independent review, no new Lean proof, no claim of a proof of RH. Parent 5e6ae72268b89617c2c8fbda23a22a649300bc98. The verified 256^4 determinant theorem is separate and unchanged.

## 1. Exact universal reduction

For real completely multiplicative f:N->{-1,0,1}, f(1)=1, define
Delta_f(theta)=sum_{n>=1} f(n)*(1-cos(n*theta))/n^3.
The series converges absolutely and uniformly in theta. By the Phase423 Fourier/Gauss-sum identity, the P2 maximum conjecture for a primitive odd quadratic character is equivalent to Delta_chi>=0 for all theta. Write lambda(n)=(-1)^Omega(n) and mu for the Moebius function. The convolution identity lambda*mu^2=delta_1 is checked on prime powers. Put g_f=f*mu^2. Then f=lambda*g_f, g_f(1)=1, and
g_f(p^k)=f(p)^k+f(p)^(k-1), k>=1, with f(p)^0=1 even if f(p)=0.
The prime-power values are 2 at every positive power of a +1 prime, 0 at all positive powers of a -1 prime, and 1 at the first power and 0 thereafter for a zero prime. Thus g_f>=0. Absolute convergence (g_f<=tau) permits regrouping:
Delta_f(theta)=sum_{m>=1} g_f(m)/m^3 * Delta_lambda(m*theta).
Global nonnegativity of the Liouville kernel implies the global maximum for every such f. Strict positivity of Delta_lambda away from 2*pi*Z would imply strict positivity of Delta_f there.

Conversely, for each N, choose a prime q>max(N,4), q==3 mod 8, and for every odd prime p<=N choose q mod p such that the Legendre symbol (-q/p)=-1. The Chinese remainder theorem yields a residue coprime to 8*product_{3<=p<=N}p, and Dirichlet's theorem supplies arbitrarily large prime q in that residue. D=-q is negative fundamental. For p=2, D==5 mod 8; hence chi_D(p)=-1 for every p<=N. Complete multiplicativity gives chi_D(n)=lambda(n) for n<=N. The uniform error is <=4*sum_{n>N}n^-3<=2/N^2. Therefore global positivity for all negative prime discriminants implies global positivity of Delta_lambda. In particular:
  universal P2 maximum for negative fundamental D
  iff universal P2 maximum for negative prime D
  iff Delta_lambda(theta)>=0 for every real theta
  iff Delta_f(theta)>=0 for every real ternary completely multiplicative f.
If Delta_lambda ever has a negative value, this argument provides infinitely many actual negative prime discriminants violating the maximum (no explicit small conductor is promised). Finite-arc positivity alone cannot be passed through the convolution because m*theta may return to a small angle modulo 2*pi.

## 2. Mellin identity and Landau implication

For 0<Re z<2,
M(z)=int_0^infty Delta_lambda(theta)*theta^(-z-1)dtheta
=C(z)*zeta(6-2z)/zeta(3-z),
C(z)=pi/(2*Gamma(1+z)*sin(pi*z/2)).
Absolute convergence/Fubini follows by bounding absolute terms with sum n^(Re z-3), since the individual scaled integrals converge at both endpoints. The cosine integral can be derived by the Laplace representation of theta^(-1-z): int_0^infty e^(-t*x)*(1-cos x)dx=1/(t*(1+t^2)), followed by the beta integral. The Dirichlet series of lambda is zeta(2s)/zeta(s) for Re s>1 by the Euler product.

M has a meromorphic continuation. At z=2, C has principal part -1/[2*(z-2)] and 1/zeta(3-z) has a simple zero, so the apparent singularity is removable with M(2)=zeta(2)/2. There are no real poles in 0<z<5/2: in (2,5/2) the denominator is a real zeta value in (1/2,1), strictly negative by the eta identity; the numerator has argument >1. At z=5/2 there is a simple pole, and as real z increases to 5/2, M(z)~A/(5/2-z), with
A=C(5/2)/(2*zeta(1/2))>0.
Both factors in the quotient defining A are negative. For a hypothetical zeta zero rho with Re rho>1/2, put z_rho=3-rho. It lies in 0<Re z<5/2. zeta(2*rho) is nonzero (Euler product in Re>1) and C(z_rho) is finite and nonzero. Thus this is a genuine pole.

Suppose Delta_lambda>=0 for all 0<theta<delta, where 0<delta<=1. Split M(z)=H(z)+J(z) at delta; the tail J is holomorphic on Re z>0 by boundedness of Delta_lambda. The Mellin transform H of the nonnegative near-zero part is holomorphic on Re z<b, where b is its right abscissa of convergence; initially b>=2. If b<5/2 then H=M-J is analytic near the real point b, contradicting Landau's positivity theorem. For clarity, write theta=exp(-u): H becomes a nonnegative Laplace integral with e^(zu). At a real z0 just left of b, all Taylor coefficients are integrals of u^k against the nonnegative measure (u>=0). Analytic continuation around b allows the Taylor series at z0 to converge at a real z1>b; monotone convergence then forces the integral at z1 to be finite, a contradiction. Hence H, and M, are holomorphic in 0<Re z<5/2. The pole z_rho cannot exist. The zeta functional equation gives RH. This is a one-way implication, not a proof of the positivity premise or of RH.

Reference context for the classical Landau argument: P. Humphries, The distribution of weighted sums of the Liouville function, lemma 1.2 and corollary 1.3, https://discovery.ucl.ac.uk/id/eprint/1569441/ . The new kernel application here is a derivation within this research programme; no priority or novelty claim.

## 3. Simplicity and residue constraint

Under the same eventual nonnegative sign hypothesis, H(sigma)~A/(5/2-sigma) on the real axis, since J is regular there. For fixed real t, |H(sigma+i*t)|<=H(sigma). On RH, for any nontrivial zero rho=1/2+i*gamma, the pole at z_rho=5/2-i*gamma has exactly the multiplicity of rho: zeta(2*rho)=zeta(1+2*i*gamma) is nonzero by the classical zero-free line Re=1, and C(z_rho) is nonzero. Along the horizontal approach from the left, the inequality for H excludes pole orders greater than one. Thus eventual nonnegativity also forces simplicity of every nontrivial zero and
|C(3-rho)*zeta(2*rho)/zeta'(rho)|<=A.
No reverse implication from RH, or even RH plus simplicity, is proved. In particular the P2 maximum problem is not interchangeable with RH. This is not a new unconditional simplicity theorem.

## 4. Weaker small-angle rate equivalence (not a sign theorem)

The following weaker assertions are equivalent to RH, using the classical Mertens-function characterization of RH (Titchmarsh, The Theory of the Riemann Zeta-Function, Theorem 14.25(C)):
(a) for every 0<epsilon<1/2, |Delta_lambda(theta)|=O_epsilon(theta^(5/2-epsilon)) as theta->0+;
(b) for every such epsilon, Delta_lambda(theta)>=-C_epsilon*theta^(5/2-epsilon) for all sufficiently small theta>0.

RH implies (a). The standard Mertens bound M_mu(X)=O_epsilon(X^(1/2+epsilon)) and lambda(n)=sum_{d^2|n}mu(n/d^2) give S_lambda(X)=O_epsilon(X^(1/2+epsilon)), since sum_{d>=1}d^(-1-2*epsilon)<infinity. Partial summation and the Euler product give the convergent sum sum lambda(n)/n=0. Subtract the quadratic term from the kernel:
Delta_lambda(theta)=sum lambda(n)*w_theta(n),
w_theta(u)=[1-cos(theta*u)-(theta*u)^2/2]/u^3.
Set Y=1/theta. On 1<=u<=Y, |w'_theta(u)|<=7*theta^4/24 by Taylor bounds. On u>=Y, |w'_theta(u)|<=(19/2)*theta^2/u^2 by |1-cos x-x^2/2|<=(5/2)*x^2 and |sin x-x|<=2*x for x>=1. Abel summation (boundary at infinity vanishes) yields the bound
O_epsilon(theta^4 * Y^(3/2+epsilon) + theta^2 * Y^(-1/2+epsilon))
=O_epsilon(theta^(5/2-epsilon)).
Clearly (a) implies (b). For (b), add C_epsilon*theta^a to Delta_lambda on (0,delta), where a=5/2-epsilon, so the integrand is nonnegative. Its Mellin transform differs from H by C_epsilon*delta^(a-z)/(a-z), analytic for Re z<a. Landau's argument forces convergence/holomorphy up to Re z<a. For a zero with Re rho>1/2, choose epsilon<Re rho-1/2, so the uncancelled pole 3-rho lies strictly inside. Contradiction. Thus (b) implies RH. Neither (a) nor (b) implies the global maximum in this derivation. They permit a negative kernel and do not establish simplicity.

## 5. Fixed-conductor edge versus universal edge

For each individual negative fundamental D=-d, the primitive P2 is exactly quadratic on the first unit interval: P2(t)-P2(0)=-mu_D*t^2/2 for 0<=t<=1, since A_D=0 on (0,1) and P1(0)=0. The Fourier identity and class-number formula imply
Delta_chi(theta)=L(1,chi)*theta^2/2, 0<=theta<=2*pi/d.
For d>4, mu_D=h(D) and L(1,chi)=pi*h(D)/sqrt(d); small unit exceptions obey the corresponding class-number normalization. This explains why each fixed conductor has a strictly positive local edge, whereas the conductor-uniform limit is a different problem. The order of these limits cannot be interchanged without control.

The Liouville kernel also relates to the Bateman-Chowla cosine function: its distributional second derivative is sum lambda(n) cos(n*theta)/n, at the appropriate angular rescaling of the periodic function studied by Montgomery and Vaughan, The Bateman-Chowla functions (Ramanujan J 2026), https://doi.org/10.1007/s11139-026-01410-9 . This identifies a relevant classical literature, not a source that establishes our positivity premise.

## 6. Evidence boundary

The convolution, approximation, Mellin pole argument and rate equivalence are written deductions with explicitly invoked classical theorems, not fresh kernel-verified results. The entire chain needs independent scrutiny of the Fourier normalization, absolute convergence, residue signs, CRT conditions, analytic continuation and Landau application. Finite tests cannot establish the universal positivity premise or a theorem about all zeta zeros. No RH or simplicity claim is being asserted as an unconditional new result.
