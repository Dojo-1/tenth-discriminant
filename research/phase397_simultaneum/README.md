# Phase 397 - Continuum Simultaneum

Frozen parent b9de768221ab07037420f48a6e112dd562a0113c. No main modification, CI, or Lean theorem promotion. AI-assisted research; independent human review open.

## Arithmetic section

For actual negative fundamental discriminant D=-d, K its imaginary quadratic field, take all finite-support signed split-prime exponents, binary ramified occupations, and no inert occupations. By unique ideal factorization these index primitive integral ideals I (not divisible by a rational integer ideal (m), m>1). The simultaneous norm is N(I)=product p^|e_p|, with ramified bits in the same product. The log norm is a spectral clock; the class is the product of all prime classes. Conjugation flips split orientations, fixing the ramified bits.

If 4 X^2<d and I,J are primitive with norms <=X and equal classes, then I*conj(J)=(alpha), N(alpha)<=X^2<d/4. The integral basis norm formula forces alpha to be a rational integer. Comparing split prime valuations (signed exponents), ramified valuations (bits whose sum must be even), and inert valuations proves I=J. Thus h(K)>=sum_{n<=X} f_D(n), with f_D multiplicative, f_D(1)=1, f_D(p^k)=2 for split p,k>=1, 1 for ramified p,k=1, and 0 otherwise. Classical short-norm injectivity, not a novelty claim: Mathematics of Computation 59 (1992), Quadratic fields with special class groups, p.635. For these short norms the reduced forms have a=n, -a<b<=a and c>a. The independent enumeration of reduced forms verifies every tested shell.

An axis-only ablation uses the same norm budget and prime data but supports at most one prime. This is an information-retention control, not a speed benchmark. In D=-23, omega=(1+sqrt(-23))/2, prime ideals (p,omega-r) for (p,r)=(2,0),(3,1),(13,5) have product (8+omega), norm 78, and no proper nonempty subproduct principal. D=-15 has class group order two; split primes 2,17,23 are nonprincipal by exact principal norm exclusion. Uniform even and odd occupation ensembles have equal one- and two-body marginals and opposite class return. Real Clifford generators act on occupations, not on the commutative arithmetic product.

## Class-resolved complex-time flow

In C[Cl(K)], let A_D(s)=sum_{I primitive} [I] N(I)^(-s) for Re(s)>1. Every integral ideal uniquely decomposes as (m)I with I primitive; its class is unchanged and norm multiplies by m^2. Hence A_D(s)=Z_D(s)/zeta(2s), with Z_D the vector of partial ideal-class zeta functions. Its augmentation is zeta_K(s), its finite class-group Fourier components are ideal-class Hecke L-functions. Via their classical continuations, coefficientwise A_D(1/2)=0 and A_D'(1/2)=2 Z_D(1/2), since zeta(2s) has residue 1/2 at s=1/2. This is not a termwise evaluation of the divergent primitive series. Finite occupation fibers have diagonal log-norm Hamiltonian H=sum log(p)N_p, damping and phase evolution exp(-(sigma+it)H), nested frames B=A(t)S(t,u), and a jointly transported class projector and Clifford algebra. The tested frames are flat rational orthogonal gauges, not nontrivial gerbes or physical quantum dynamics. The frozen observer yields 9/25 principal weight instead of 1 after the tested coordinate rotation.

## Moving analytic frame (paper-level)

Use Phase396's classical Epstein normalization, d>=200, w=2, 7/8<=s<1, eps=1-s, y=sqrt(d)/a>=sqrt(3). A reduced form contributes F_Q(s)=d^(-s/2)(A*y^s-C*y^(1-s)+y^s*R_Q), A=zeta(2s)>3/2, C=2^(2s-1)B(s-1/2,1/2)|zeta(2s-1)|<4/eps. Indeed beta<=B(3/8,1/2)<4 and Euler summation zeta(t)=t/(t-1)-t integral_1^infty {x}x^(-t-1) dx implies |zeta(t)|<=1/(1-t) for 0<t<1. The minimum main term is -((2s-1)/s)C(eps*C/(s*A))^(eps/(2s-1)), of magnitude <16/(3eps) because eps*C/(s*A)<32/7 and (32/7)^(1/6)<4/3. Uniform weighted Bessel remainder <26 r/(1-r)^2<1/6 with r=exp(-pi*y)<1/200, from K_(s-1/2)<=K_(1/2), Gamma(s)>1/2 and the Phase396 derivation. Thus F_Q(s)>-(6/eps)d^(-s/2). At principal a=1, r<10^-8 and |R_Q|<10^-6. For h(K)<=H:
 
zeta_K(s)>3/2-10^-6 - (4/eps)d^(-1/2+eps) - 6(H-1)d^(-1/2+eps/2)/eps.

At s_d=1-c/log(d) in [7/8,1), this is

zeta_K(s_d)>3/2-10^-6 - [4 exp(c)+6(H-1)exp(c/2)] log(d)/(c sqrt(d)).

If RHS>0, zeta(s_d)<0 implies L(s_d,chi_D)<0; L(1)>0 implies an interior real zero (s_d,1). A zero-free assumption on that interval for the actual primitive character yields the conditional ceiling, not a new unconditional zero-free theorem. Real lower envelope increases for d>e^2; cutoff certificates are sufficient, not optimal. Classical analytic identities and primitive-character bridge remain external to Lean. No priority claim.

## Reproduce

    python research/phase397_simultaneum/simultaneum.py
    python research/phase397_simultaneum/moving_spin.py

Python 3.13.5, standard library only; uses sibling phase396_tao/phase396.py. Initial test scope: all negative fundamental discriminants d<=20000, compare exact short-shell counts against reduced forms and axis-only ablation, test orientation and prime order; exact rational constants and 12 moving thresholds; D=-23 proper subproducts. Later exploratory controls: D=-15 parity/Clifford and rational moving observer. They were not part of the initial preregistration. Stop and demote on any shell disagreement, failed exact constant or transport mismatch. Correlated AI-authored controls do not establish independent human review. No physical spin, cognitive superiority, novel classification, nontrivial gerbe realization or general Siegel-zero exclusion.
