# Phase 399 — Spectral breathing, short-norm sign correction

Parent af90bd4792705e9af397db464e0ddaf90aff8e90. AI-assisted research only. Main and existing theorem branches unchanged. No new Lean build, CI, independent human review, priority claim or general zero-exclusion proof.

## Paper derivation
For actual negative fundamental discriminant D=-d, d>=200, take one reduced primitive positive form Q=(a,b,c_Q) per ideal class. Classical Epstein/Chowla-Selberg and Dedekind zeta identities imply at 7/8<=s<1, eps=1-s, y=sqrt(d)/a:
 
F_Q=E_Q/2=d^(-s/2)[A(s)y^s-C(s)y^eps+Rtilde_Q], A(s)=zeta(2s), C(s)=2^(2s-1)B(s-1/2,1/2)|zeta(2s-1)|.

Phase397 Bessel estimate: |Rtilde_Q|<1/6; principal a=1 unweighted remainder <10^-6. Put A0=41/25, C0=13/4. Integral-test zeta floor proves A(s)>A0. Euler summation |zeta(t)|<=1/(1-t) for 0<t<1 gives eps*C(s)<=2^(-2eps)B(1/2-eps,1/2). Log convexity interpolates between pi and 2^(-1/4)B(3/8,1/2), both <C0 by exact rational checks. The stationary minimum over y>0 of A(s)y^s-C(s)y^eps is -C(s) r (eps*C(s)/(s*A(s)))^(eps/(1-2eps)), r=(1-2eps)/(1-eps). With k=C0/((7/8)*A0)<exp(6/7), log r<=-eps/(1-eps) and r>=6/7 show the factor after C(s) is <=1. Hence F_Q>-(C0/eps+1/6)d^(-s/2), refining 6/eps.

At s_d=1-c/log(d), with c>0 and log(d)>=8c, G=log(d)/sqrt(d), P=C0 exp(c)G/c, E=exp(c/2)/(6 sqrt(d)), N=C0 exp(c/2)G/c+E. Principal F_Q>A0-10^-6-P; each nonprincipal F_Q>max(-N,A0/a-P-E). The gain above -N is bounded below by

    Delta_d(a)=max(0,A0/a-C0*(exp(c)-exp(c/2))*G/c).

Because (exp(c)-exp(c/2))/c>=1/2 and log(d)>4*A0/C0 for d>=200, Delta_d(a)=0 whenever 4*a*a>=d. Phase397's exact primitive shell multiplicities f_D(n) therefore recover all positive gains without full class enumeration. If h<=H,

    zeta_K(s_d)>A0-10^-6-P-(H-1)*N+sum_{n>=2,4*n*n<d} f_D(n)*Delta_d(n).

The correction may be restricted to any known primitive occupations. Positive RHS and zeta(s_d)<0 imply L(s_d,chi_D)<0; endpoint positivity and continuity force an interior real zero (s_d,1). The corresponding zero-free hypothesis is external to this derivation. For fixed c,H and fixed known norm multiset the real lower envelope increases with d beyond the short-norm guard: G and E decrease and each gain increases. Thus exact rational acceptance at a threshold establishes a sufficient cutoff (not optimality). A fixed unramified signature at 2,3,5,7 determines the multiplicities of the supported 77 smooth norms <=256, yielding a branchwise contradiction if their total exceeds H, otherwise a conditional sign cutoff. Ramified branches not tested in this experiment.

## Reproduce
From repository root:

    python research/phase399_spectral/spectral.py
    python research/phase399_spectral/controls.py

Standard library exact acceptance; controls require mpmath 1.3.0. Both AI-authored paths share authorship. Local execution summary records exact finite checks and displayed decimal margins; numerical comparisons are not interval proof. Initial weaker 157/(48 eps) cap superseded; no added sign exclusions through d=20000 under the tested H,c after packing. Source hashes in summary; full raw results and initial cap controls in local reproduction archive. Audit manifest validated with one warning (round-trip documentation coverage). No new Lean build or independent review.

Correction to Phase397 prose: augmentation of Z_D is zeta_K; augmentation of A_D=Z_D/zeta(2s) is zeta_K/zeta(2s) and its Fourier components are Hecke L divided by zeta(2s). The central derivative identity A_D'(1/2)=2 Z_D(1/2) remains.

Prior art: Tao's challenge (2026-10-20) and discussion include stronger reported endpoints; https://terrytao.wordpress.com/2026/10/20/an-experimental-ai-math-challenge-using-tenth-discriminant-bounds-to-explore-arguments-ruling-out-siegel-zeroes/ . Classical Epstein decomposition and discussion: https://www.math.uwaterloo.ca/~mrubinst/publications/163.pdf . Banks arXiv:2610.15483 reports a gap 0.003 at q>=10^10 and combines it with an external finite computation at smaller q; only the abstract was checked, not the proof. The c=0.003 controls are conditional comparisons, not a local replay or new unconditional result. Remaining actual-field analytic formal seams and independent review #50 stay open. Next gate: elementary gain and monotonicity Lean proof, then source-matched analytic identities; no further architecture without a discriminating mathematical gain.
