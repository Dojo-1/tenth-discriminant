# Phase 433 — recover the same-Gram radial and factorial remainder

14 December 2026. Frozen main 7e3964a93f1e7beff98df01c9f030f730e814ff6. Separate from the in-progress Phase432 Lean composition at 3c3999600fbca8327a44b0d0fb2040cbb065b297. This is a new paper-level candidate derivation using existing source identities plus exact rational arithmetic; not a new kernel-checked field theorem or a priority claim. No C1, GRH, zero-free premise, global class-number-one classification or selected-minor transfer is used. Independent human review #50 remains open.

## 0. Protocol and scope
Keep R=floor(D/4), S=floor(R/25), rho=ceil(0.405 D^(3/4)), Q=ellipsePairs D rho, all original ordinary Z jets at fixed W, integer trace metric, and the same radial row operator with center a=floor(rho^2/2). Re-establish source guards on D>=252^4; compare the old one-band radial loss and crude derivative upper against disjoint 1/16 aspect-ratio bands and exact falling-factorial decay. Replace (do not add to) the old ten-prime log estimate by individually certified logs. Stop if either source changes, any uniform guard fails, any exact finite control fails, or the scalar margin is nonpositive. Evaluate 251^4 only as a below-domain scalar negative control. This write-up records an exploratory design after initial evaluation, not blind preregistration. Budget: local code-mode BigInt and no new CI. Main remains unchanged.

## 1. Uniform domain re-established on paper

Let t=D^(1/4)>=252, R=floor(D/4), S=floor(R/25)=floor(D/100), C=|Q|. Put S0=40000000, R0=1000000000, K=25.000001, A=0.405001. Direct floors give R>=R0, S>=S0, 25S<=R<=25S+24<=K*S, D<=4R+3, D<=100S+99. These imply the weaker dimension guards of Phase408RowLower256 and the generic rawPrimeMassLower_aspect_ratio theorem (R>=1e8, S>=500000, R<=25.0001S, log R>=2). The strict inertness cut R<(D+1)/4 is used in the odd maximal-order chart D=3 mod 4.

Radius: 0.405t^3<=rho<=A*t^3 since 1/t^3<=1/252^3<0.000001. R>=62.999t^3 follows from R>=D/4-3/4 and t>=252. Thus 10<=rho<R, log D/R<=4/(62.999t^2)<=1e-6 (log t<=t), and rho<=S/6 by S>=t^4/100-1 and 6A+1/252^3<252/100. The half-radius center bound is h=0.500001: for every |z|<=rho, |z*conj(z)-a|<=(rho^2+1)/2<=h*rho^2.

Geometry: the existing ellipsePairs_cell_area_bound gives C*t^2>=pi*(rho-delta)^2, delta=(1+t^2)/2. Here delta/t^3<=(1+252^2)/(2*252^3). Hence C>0.51D>=2R+S, since (157/50)*(0.405-(1+252^2)/(2*252^3))^2>0.51. The generic ellipseIntegerTraceGram_det_pos_of_count applies, proving positivity of this actual Gram. The padded upper count is pi*rho^2/t^2 +2rho+2 floor(rho/t^2)+1, at most D*((22/7)*A^2+2A/252+2A/252^3+1/252^4)<0.519D. Since D<=100S+99, C<=52S. In particular R<=C, and RS<=CS as required for the exact folded selection cost. These inequalities are uniform by monotonicity of the displayed reciprocal powers. All endpoint comparisons are in guards_receipt.json. Use the same maximal-order/odd-even field return as Threshold256; the even case with h=1 has radicand 1 or 2.

## 2. New geometric bound: two non-overlapping savings in one row estimate

Let (r,s) range over 0<=r<R, 0<=s<S, and ordinary derivative j over 0<=j<S. The inherited radial polynomial is
    P_rs(Z,W) = Z^(r-min(r,s)) W^(s-min(r,s)) (ZW-a)^min(r,s).
It is a unitriangular integer change of the original monomials (RadialOperator.gram_det). Its evaluation/ordinary jets give the identical determinant, including trace weights. The inherited RadialJetMajorant.leibniz_jet, norm_le_coefficient and coefficient_bound imply, for r>=s, j<=r,
    |jet| <= r_desc(j) rho^(r+s-j) (h+j/(r-j+1))^s.
Here r_desc(j)=r(r-1)...(r-j+1). For j>r the jet vanishes; otherwise the generic ordinary_jet_no_loss provides the bound without the parenthesized factor for all rows, including r<s.

**Band A.** For integers i=49,...,399 define a band by ceil(i*S/16)<=r<ceil((i+1)*S/16). They are disjoint and lie inside 0<=r<25S<=R. In band i, r>=i*S/16, s,j<S, hence j/(r-j+1)<=16/(i-16). Set b_i=h+16/(i-16)<1. Each such row has uniform radial saving b_i^s, and each band contains at least S/16-1 rows. Outside use factor 1. Upon squaring and summing log diagonal bounds over s, sum 2s=S(S-1); the normalized radial penalty is therefore at least
    B = ((1/16-1/S0)*(1-1/S0)/K^2) * sum_i log(1/b_i).
The log sum is rounded down termwise at 1e-8 using the exact atanh certificate. The resulting directed B lower floor at 1e-9 is 17522593.

**Band B (factorial decay).** Set m=ceil(7S/6). For r>=m, r-j+1>=rho for the relevant derivatives because rho<=S/6. Thus r_desc(j)/rho^j is nondecreasing over 0<=j<S, with maximum at J=S-1. Retaining the exact falling factorial instead of replacing it by r^J, use log(1-x)<=-x-x^2/2 for 0<=x<1:
    2 log(r_desc(J)/r^J) <= -(S-1)(S-2)/r
      -(S-1)(S-2)(2S-3)/(6r^2).
These are nonpositive corrections to the **same** squared-jet upper. The uniform b_i^s factor applies to every j, so it remains valid at the derivative maximum; combining the two factors does not assume a simultaneous maximizer or count the same estimate twice. For r<m use the old crude derivative upper. Since m<=1.17S and R>=25S,
    sum_{r=m}^{R-1} 1/r >= integral_m^R dx/x >= log(2500/117),
    sum_{r=m}^{R-1} 1/r^2 >= 1/m-1/R >= (100/117-1/25)/S.
The first normalized penalty is at least (1-1/S0)(1-2/S0)*log(2500/117)/K^2. The second is at least (1-1/S0)(1-2/S0)(2-3/S0)*(100/117-1/25)/(6*K^2). Directed lower floors at 1e-9 are 4898994, 434507. These elementary integral comparisons follow from decreasing integrands.

Apply the same trace row-norm summation, positive definiteness and Hadamard proof as SharpRadialDetBound.integer_log_upper. The new row log estimates replace the old rowPenalty; the old 0.0115 is **not** added. In the exact upperB_normalized identity take n=4D, use log D/R<=1e-6 and log(2nS)/R<=(2log D+3)/R<=3e-6. The endpoint term is <=(2/25)*(A/62.999+1e-6)<0.00052. Also log rho<=.75 log D-.90386 and log R<=log D-1.3862. Writing x=S/R<=1/25, the coefficient multiplying x after expansion is 1.25log D-3.86854>0. The baseline upper constant is at most -.90386+(.90386-4.7724)/25+.000523=-1.0580786 <=-1.05807.
Therefore, with total directed saving G=B+F1+F2>=2857/125000=0.022856, the paper-level strengthened geometric inequality is
    log(det Gram)/(R^2 S) <= .8 log D -1.05807 -.022856.

## 3. Arithmetic lower: same replacement product, sharper coefficient

Use the generic Phase408.joint_selection_log_of_pos with Q,C,R,S and the uniform source guards above. The proof uses the one replacement prime factor, not a sum of unrelated divisibility claims. The existing generic lower mass estimates apply: raw normalized bound from rawPrimeMassLower_aspect_ratio with aspect 25.0001 and log R>=log D-1.3863 gives .999997 log D-5.8004; phase200_raw_normalized_add_gain_322 recovers .0901, and recovered_mass_le_exact_odd_256's proof uses only positive S, R<=10000S and the fixed tail bound. Thus the recovered coefficient is .999997 log D-5.7103. The vertical binary quarter, 3/5 horizontal and new binary bounds are generic and retain their Phase408 constants/debts.

For the ten additional odd primes P={7,11,13,17,19,23,29,31,37,41}, use Phase331.jointOddMass_eq_enhanced_plus_ten. The summand is 2R*floorMass(p^2,S)*log p. The already proved floorMass_lower implies
    2R*floorMass(p^2,S)/(R^2 S) >= S/(p^2 R)-2/R
      >= 1/(K*p^2)-2/R0 > 0.
Multiply by individually directed positive log p lower bounds and sum. The entire ten-prime term is >=111/25000=.00444; this **replaces** .003494988-40/R. No extra prime, overlapping row divisor or new observation is introduced.
For the column term, normalized_selection_cost gives at each selected prime >=(S/C)*sum_{e=2}^6 p^-e-5/R. Since C<=52S and R>=R0, the existing finite column argument applies with identical 13 primes; the directed sum is at least .01386 (receipt floor at 1e-9: 13867989). The full lower is
    log(det Gram)/(R^2 S) >= .999997 log D-5.7103+log(2)/4
      +.0074544-16895455/(625000 D)+.006931-2/R
      +.00444+.01386.
This rederives the Phase408 chain on the new domain; no call to a theorem whose hypothesis is D>=256^4 is permitted in the new proof.

## 4. Scalar collision and field return
The lower minus upper is an increasing function of D>=D0, since the log coefficient .199997 is positive and the reciprocal debts decrease. At D0=252^4, the directed margin is strictly positive, at least 75103/1e9. The 251^4 diagnostic is negative even using the same hypothetical scalar formulas, and does not lie in the proved guard domain. Thus the paper-level candidate determinant cutoff is D<252^4=4032758016, under the original class-number-one hypotheses, rather than a new CRT-only consequence or an analytic assumption. The independently checked finite Phase269 CRT certificate would contract any such certified cutoff to the same nine fields as Phase432. This is a proposed alternative route to the known result; not a new classification or verified zero-free theorem.

## 5. Evidence and reproduction
    node research/phase433/guards.mjs
    node research/phase433/ordinary_controls.mjs

Exact rational logs use z=(x-1)/(x+1) after reducing x into [1,2], 24 odd terms and upper tail 2*z^49/(49*(1-z^2)). All rounded terms are directed. The two exported function bodies were executed in JS code mode, not a separate Node process. Receipts record 20 uniform guard comparisons, 351 band logs, ten-prime and column arithmetic, and endpoint enclosures; exact bounded Gaussian ordinary-jet controls: 2912 evaluations, 1248 band checks, 1872 derivative-max checks, 5145 factorial ratios, 35100 integer band-count checks. The hostile derivative case (r=2,rho=4) demonstrates why its monotonicity guard is necessary. No production-size Gram is materialized. M: these exact executed bounded checks. H: new banded source-level Lean theorem and 252^4 actual-field theorem; paper argument awaits review and formal reconstruction. P (inherited only): generic radial and arithmetic source lemmas on the checked main. Separate Phase432 whole-root CI not rerun or cancelled. New work should first formalize the generic uniform band+factorial row bound (including log integrals), then the domain and lower replacement coefficient; only then promote 252^4 if the exact-head source and permitted-axiom gates pass.
