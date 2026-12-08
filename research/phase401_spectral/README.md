# Phase 401 — full arithmetic rays and Fourier positivity

Research parent: 45ff7e1bd8c2efdd3ab703ac2d4db2d241cdea9d. AI-assisted paper derivation, exact rational certificates, bounded numerical controls; no new Lean theorem, independent peer review, or general zero-free result.

Let D=-d be the actual negative fundamental discriminant, d>4, of K. Use the Phase400 partial ideal-class zeta Z_C and determinant-one theta function; x=2*pi/sqrt(d), 1/2<s<1, eps=1-s. A selected integral ideal I of norm n supplies the distinct ideals (m)I for every m>=1, of norm m^2*n, all in the same class. Their theta contribution 2*sum_m exp(-x*n*m^2*t) is <=sqrt(pi/(x*n*t)) by Gaussian integral comparison. Tonelli and s>1/2 justify the full ray Mellin integral. From the Phase400 splitting identity, retaining the ray and bounding the missing integral yields

    Z_C(s) > n^(-s)*zeta(2s) - x^s/(2*Gamma(s)) *
      [T^s/s + T^(-eps)/eps + sqrt(pi/(x*n))*T^(s-1/2)/(s-1/2)].

Choosing T=2*n/sqrt(d), not claimed optimal, gives

    Z_C(s) > n^(-s)*zeta(2s) - pi/(sqrt(d)*Gamma(s)*eps) *
      (d/(4*pi*n))^eps * [1 + eps/(s-1/2) + eps*T/s].

Unselected classes use T=1, with lower bound -pi/(sqrt(d)*Gamma(s)*eps*s)*(sqrt(d)/(2*pi))^eps. Use exactly one ray per distinct class; primitive short-norm injectivity from Phase397 ensures distinct classes for max(n)<=64, d>4*64^2. The same norm may occur in multiple distinct classes. Set eps=kH/sqrt(d), h<=H. Jensen gives Gamma(1-eps)>=exp(gamma*eps); use gamma>0.577 and exact Machin alternating pi bounds. The lower envelope tends to pi^2*S/6-pi/k for fixed H,k, selected norms, S=sum 1/n. If k>6/(pi*S), a positive sufficient threshold exists. Its real penalty decreases beyond the guards log(d/(4*pi*n))-0.577>2 and (for unselected classes) log(sqrt(d)/(2*pi))-0.577>1; all other penalty factors decrease. Exact rational brackets certify signs at tested thresholds; no optimality. Classical factorization and zeta(s)<0 imply L(s,chi_D)<0, and L(1)>0 forces an interior real zero. No zero-free hypothesis in this implication; exclusion requires a separate result.

Prior art: Bateman and Grosswald (1962), doi:10.1215/ijm/1255631820 already obtain the 6/pi scale with a sharper class-one logarithmic correction. Bhowmik and Halupczok, Conditional bounds on Siegel zeros, discuss the classical asymptotic formula involving reciprocal leading coefficients. No priority claim or external method ranking; source text checked, PDF screenshot endpoints unavailable.

At common T define B=x^s/(2 Gamma(s))*(T^s/s+T^(s-1)/eps), b_C=Z_C+B>0, residual r_C=b_C-ell_C>=0 for known lower vector ell. For finite abelian G, hat r(chi)=sum_C r_C chi(C), M[chi,psi]=hat r(chi*conj(psi)) is PSD with eigenvalues |G|r_C. Centered inverse transform v_C=r_C-(sum r)/|G|, using all nontrivial moments. The sharp mass floor is -|G|min v, attained on the abstract positive cone by r-min r. Constant shifts leave nontrivial moments unchanged. Thus zeta_K(s)>=sum ell-|G|B-|G|min v with independently known moments. Without independent moments no extra arithmetic strength follows from Fourier re-expression alone. V4 witness (1,1,1,0): nontrivial moments (1,1,-1), joint floor 3 vs each individual bound 1.

Reproduce with Python 3.13.5:

    python research/phase401_spectral/full_ray.py
    python research/phase401_spectral/fourier_cone.py

Requires scipy, numpy and mpmath for numerical control, and sibling Phase396/397/399/400 modules. Exact arithmetic 16 universal successful thresholds, 4 asymptotic guard rejections at k=1.90, 14 signature successes and 14 guard rejections, plus 592 exact residual states and 8832 eigenvector component identities. H=100 all-split impossible under short-norm guard (P=127), skipped. Numeric 36 common-scale comparisons and 39 ray inequalities, norm cutoff 2048; observed max local discrepancy 2.220446049250313e-14. No interval proof of these numerical controls, independent authorship, or independent analytic moment inputs. Initial empty max() error repaired before final successful run, including exact complex squared norm comparisons. Local audit manifest validator 0 errors, 0 warnings. Main and CI untouched.

Next: independently certify genus-character moments via Dirichlet L-factorizations, use outward intervals for partial moment cone constraints and compare to matched direct theta costs. Stop if no useful independent improvement. Actual-field primitive character, classical analytic bridges, and independent human review #50 remain open.
