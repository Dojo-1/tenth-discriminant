# Phase 410 — anchor-resolved robust genus clocks

Research branch isolated from the determinant CI. Base 3d8a1496e69f4dfc0d40915b0d7f6bb4167032a2; executable control e6f937311f96dc32d3fe424870f8f9ce361b68f3. No Work, no main merge.

## Typed bound and discriminator
For negative fundamental discriminant -d, d>4, let g be the number of genera and assume h<=H. Each genus has at most m=floor(H/g) classes. Pick distinct primitive anchor ideals known to occupy distinct classes using the strict short-product obstruction. If distinct primitive integral I,A have 4*N(I)*N(A)<d, they cannot lie in the same class: otherwise I*conj(A) is principal with a generator whose norm is below d/4, hence rational; rational proportionality and primitive content force I=A. The strict inequality and primitive restriction are essential.

For each anchor choose its own Mellin clock T_A, and choose T_0 for unanchored class slots. With c=x^s/(2 Gamma(s)), x=2*pi/sqrt(d), define b(T)=c*(T^s/s+T^(s-1)/(1-s)). For a primitive ray of norm n, delta_T(n) is the maximum of zero, the finite-ray Mellin lower contribution n^(-s)*sum_{k=1}^M k^(-2s)-c*2*M*T^s/s, and the full-ray contribution n^(-s)*zeta(2s)-c*sqrt(pi/(x*n))*T^(s-1/2)/(s-1/2). Distinct primitive ideals have disjoint rational-multiple rays. All selected rays in one actual class can therefore contribute independently at that class's clock.

If E(I) is the set of anchor slots not excluded by the short-product test, together with a free slot when m>a (#anchors), every actual class assignment is eligible. A valid genus lower bound is
    -sum_A b(T_A) -(m-a)*b(T_0)
    +sum_A delta_{T_A}(N(A))
    +sum_{I not anchor} min_{u in E(I)} delta_{T_u}(N(I)).
Padding unused class slots only weakens the lower bound. If E(I) is empty for some actual primitive ideal, h<=H is contradicted. No actual class assignment or class number is used to calculate this bound. Taking the maximum over any finite set of clocks and componentwise max with prior valid bounds is safe. The theoretical supremum is valid; the implemented coordinate search is not a global optimizer. Classical theta, genus and character factorization remain external mathematical dependencies.

Discriminator: compare to Phase404 selected individually resolved anchors and Phase406 common-clock certificate on the identical bounded data; keep a no-exclusion variant and fixed-clock paired comparisons. Kill the claimed improvement for this regime if no matched envelope improves or if any valid bound exceeds the independent global interval lower endpoint. This tests lower-envelope strength rather than a new representation's appearance.

## Executed directed-integer experiment
    node research/phase410/anchor_clocks.js

s=7/8, negative fundamental discriminants d=5..1000, primitive norm cap 64, fixed-point scale 10^14. 23 clocks T=1/den, with den in {1,2,3,4,8,9,16,32,33,64,128,129,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144}. Finite rays M=1,4,16,64; full rays with a rigorous zeta lower sum/tail. Two fixed starting schedules per search, at most three coordinate sweeps, including no-exclusion control. Actual form counts used only to add/check independent H test cases and validate packing, not to choose ray assignments. Arithmetic gains and comparisons use outward integer brackets, not floating-point acceptance.

303 fields; 901 pre-existing arithmetic packing contradictions; zero new packing contradictions; 1454 envelopes; 1450 valid independent global interval comparisons, all pass. 1,867,912 score evaluations; 16,958 local sweeps; 3183 fixed-clock exclusion monotonicity checks. Zero strict fixed-clock exclusion gains, zero raw anchor improvements, zero combined gains, zero positive envelopes. Minimum gap to the global interval lower endpoint 0.36831744205712 (decimal display). Baseline wins or ties all 1454 envelopes. The candidate improves no tested result. No proof of global optimality, no near-one asymptotic conclusion, no independent human authorship. Retire this fixed regime improvement claim (R); preserve the inequality as a paper derivation, and reopen only with an explicitly new discriminator, e.g. near-one clock scaling for large d or a sharper actual-class allocation bound. No real-zero exclusion.

## CI separation
The determinant candidate's PR #309 uses a separate research branch; the analytic experiment is not included in that verification head. The four first integrated compiler diagnostics are recorded and patched in the proof branch's Phase410 CI_REPAIR.md. No workflow changes or CI trigger on this analytic branch.
