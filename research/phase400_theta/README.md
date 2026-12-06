# Phase 400 - Class-resolved theta breathing

Frozen parent 71d65cc203be1020266dd093d49af1a852d68014 (Phase399). AI-assisted paper derivation and exact rational certificates, not a new Lean theorem, independent peer review, or general zero-free result. No changes to main. The five user-supplied Hecke Dust/Cosmos/Life and L37 files are external inputs, not committed. Replayed Phase398's pure worker/source arithmetic and Python Hecke controls byte-for-byte; see source replay scope in Phase398. No browser rendering or full artificial-life replay.

## Classical identities and new bound

Let D=-d be the actual fundamental discriminant, d>4, of K. Let Q run through reduced primitive positive binary forms representing ideal classes (the inverse convention is harmless if used consistently), w=2. Put G=2/sqrt(d)*[[a,b/2],[b/2,c_Q]] and x=2*pi/sqrt(d). G is positive definite with determinant one. In dimension two its inverse is J^T G J for an integral unimodular quarter-turn J. Poisson summation therefore gives theta_Q(t)=t^(-1) theta_Q(1/t), where theta_Q(t)=sum_{v in Z^2} exp(-pi*t*v^T G v).

For Re(s)>1 the partial ideal-class zeta is Z_Q(s)=E_Q(s)/2. Split the Mellin integral at T>0, apply Poisson to the lower portion, and continue the resulting expression to 0<s<1:

    2 Gamma(s) x^(-s) Z_Q(s)
      = integral_T^infty (theta_Q(t)-1)t^(s-1) dt
        + integral_(1/T)^infty (theta_Q(t)-1)t^(-s) dt
        - T^s/s - T^(s-1)/(1-s).

For A_Q selected distinct integral ideals in class Q, the first integral is at least 2 Gamma(s) x^(-s) sum_I N(I)^(-s) - 2 A_Q T^s/s, since each missing lower integral is at most T^s/s. The second integral is strictly positive. Write eps=1-s. The total subtraction is minimized at T=(1+2 A_Q)^(-1): derivative T^(s-2)((1+2 A_Q)T-1). This proves the paper inequality

    Z_Q(s) > sum_I N(I)^(-s)
               - x^s (1+2 A_Q)^eps/(2 Gamma(s) s eps).

Class-dependent scales weakly beat a common optimal scale: sum_Q (1+2 A_Q)^eps <= h(1+2 sum_Q A_Q/h)^eps by concavity. Equality if all A_Q equal; no claim that extra dimensions alone improve complexity. Jensen for X~Exp(1), E[X]=1 gives Gamma(s)=E[X^(s-1)]>=1 on 0<s<1.

Take P known distinct ideal classes represented by primitive ideals of norms n_j. The Phase397 short-norm injectivity lemma supplies these whenever 4*max(n_j)^2<d. Rational multiples (m)I_j for 1<=m<=M give M distinct ideals in each selected class, norms m^2 n_j. For h(K)<=H set S=sum_j 1/n_j and R_M=sum_{m<=M} 1/m^2. The principal-only special case P=S=1 needs no short-norm guard. For 0<s<1,

    zeta_K(s) > R_M S - (pi/(s eps)) d^(-s/2)
                                [H-P+P(1+2M)^eps].

Here n^(-s)>=1/n and (2*pi)^s/(2*Gamma(s))<=pi. At s=1-c/log(d), the prefactor is pi*exp(c/2)*log(d)/(c*s*sqrt(d)). At s=1-k*H/sqrt(d), it is pi*exp(eps*log(d)/2)/(k*H*s). For fixed H,c or k, M,P,S and d>=200 with eps<=1/2, each positive penalty factor is nonincreasing beyond the certified threshold: log(d)/sqrt(d) decreases for d>e^2, eps decreases, and eps*log(d) decreases in the sqrt schedule. Thus a single exact positive certificate at an integer threshold proves a sufficient sign condition for every larger d (subject to the fixed signature and h<=H). We do not assume monotonicity of the numerical rounding or claim a smallest possible threshold.

Since zeta(s)<0 on (0,1), zeta_K(s)>0 implies L(s,chi_D)<0 for the actual primitive quadratic character. Its real value at 1 is positive by continuity, nonvanishing on [1,2], and the positive anchor L(2)>=1/4. The intermediate value theorem forces a real zero in (s,1). This is a class-number-dependent zero-forcing implication, not zero exclusion. Under a corresponding zero-free hypothesis, the same cutoff bounds d. Classical ideal-class/form correspondence, Poisson/Mellin continuation, factorization, and actual-field primitive-character identification remain external mathematical dependencies, not Lean-checked here.

## Reproduce

    python research/phase400_theta/theta_breath.py > phase400_results.json
    python research/phase400_theta/controls.py > phase400_controls.json

Python 3.13.5, SciPy 1.17.0, mpmath 1.3.0. All acceptance margins in theta_breath.py are exact Fraction arithmetic, using outward rational logarithm/root/exponential bounds (pi<22/7). Display decimals are not used in acceptance. M-grid fixed before testing: 4,8,16,32,64,128,256,512,1024. The two analytic schedules require eps<=1/2 in the instrument, though the underlying inequality holds for 0<s<1. The Phase399 comparator had a more restrictive s>=7/8 domain; the H=1,c=1 improvement partly exploits the larger valid range. Compare identical zero-free assumptions, not speed or computational parity. Preserve all three weaker rows at c=1 and H=10,100,1000; use the minimum of the two independently sufficient ceilings if desired. Of sixteen comparisons, thirteen improve and three worsen. Principal-only k=2, H=1 threshold 399084 at M=256, positive margin about 2.60e-8. Twelve sqrt-schedule thresholds and sixteen uniform log-schedule thresholds. All 81 ternary signatures at 2,3,5,7, including ramification, yield 243 H-branch entries, 59 short-norm packing contradictions and 184 conditional sign thresholds for d>=16385. At H=1000,c=1/10 the all-split branch gives ceiling 2372264638 versus universal 283010210722. No coverage beyond the specified fixed signatures is implied by any individual branch.

Independent representations (not independent authorship): all 81 signatures witnessed by actual negative fundamental discriminants, 2916 exact reduced-form shell checks; 144 local theta/Chowla-Selberg comparisons and 54 global theta/Hurwitz-Dirichlet comparisons, 96 change-of-T invariance checks, 192 strict local-envelope comparisons, n<=1024, float64 theta computation and 35-digit mpmath reference. Maximum observed local discrepancy 2.49e-14, global 1.43e-14, smallest observed lower-bound gap 0.02958. Numerical controls are not certified interval arithmetic. The Phase398 fresh replay reproduces 45 extracted Dust prime cases, 15 volcano levels, 714 Life neighbourhoods, 13726 images, 23 conductors, 1419 forms, 3498 parent extensions and 3426 commuting ascents. No independent review of the user-supplied browser visualization, life ecology or Lean source execution.

## Source correction and prior art

L37 uses Fin n -> R with its ordinary Pi norm, not EuclideanSpace R (Fin n). Orthogonal mean-zero projection is not a sup-norm contraction: (1,-1,-1) -> (4/3,-2/3,-2/3). An idempotent globally isometric projection is identity by injectivity; the theorem's hcp is much stronger than local step success. Its final stratum_lifting_conjecture concludes True. Keep the candidate Phase398 companion uncompiled. Horizontal Hecke extinction at inert primes is not extinction of the conductor tower; ramified p=31 is separate. Chebotarev gives marginal densities, not independent successive-prime events. These are source/model boundaries, not claims about physical spin or subjective cognition.

Tao's challenge and discussion: https://terrytao.wordpress.com/2026/10/20/an-experimental-ai-math-challenge-using-tenth-discriminant-bounds-to-explore-arguments-ruling-out-siegel-zeroes/ (already reports a theta-integral zero-forcing argument with k=2 at d>=49000000, plus much stronger tenth-discriminant approaches). This is a comparison with that particular reported threshold, not a priority or state-of-the-art claim. The actual field determinant theorem on main, draft 301^4, and uncompiled 288^4 remain unchanged. Issue #50 independent review open. No external comment posted. Next bounded gate: source-level formalization of the determinant-one theta/Mellin identity and optimized local cost, then compare to direct all-class Chowla-Selberg under matched hypotheses. Stop rather than promote if any source normalization or field-character bridge fails.
