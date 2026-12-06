# Phase392 — source-locked column filtration and research consolidation

2026-12-01 · AI-assisted research · paper deduction and bounded exact controls; no new kernel-checked field theorem or independent human review.

## 0. Scope and evidence ledger

Frozen original source: the Phase364 same-original-Gram 301 candidate in [#275](https://github.com/Dojo-1/tenth-discriminant/pull/275), head c86f31b24296d36ad921079690702238daf21530. The original source is the thin integral ellipse, R=floor(D/4), S=J=floor(R/25), ordinary Z derivatives with W held fixed, both integer channels, and original trace weights 2 and 2D. No replacement determinant, Hasse-jet substitution, padded observation source, or class-number hypothesis on a computational sample.

Public main still exposes the 322^4 determinant-route field theorem [#126](https://github.com/Dojo-1/tenth-discriminant/pull/126); 302^4 was research-merged [#268](https://github.com/Dojo-1/tenth-discriminant/pull/268). The 301^4 integrated declaration was actually built and its transitive dependencies audited in [run 44719166666](https://github.com/Dojo-1/tenth-discriminant/actions/runs/44719166666): synthetic merge 8b3dd6d of c86f31b24296d36ad921079690702238daf21530 into 952deb8bec921d4b832e2ca64258bc971d3b87ff; GitHub compare reports zero file differences between head and tested merge. The root audit checked 8,330 logical declarations and 7,328 theorems; source, allowed-axiom and negative-control steps passed. The independent mathematical review [#50](https://github.com/Dojo-1/tenth-discriminant/issues/50) stays open. Do not equate root-checking with independent semantic reconstruction. Main has a separate existing class-number-one classification; this work investigates the determinant proof mechanism, not a new classification or priority claim.

### Research integration and remaining lines

| Line | Current evidence and disposition |
|---|---|
| E30/E31 | [#271](https://github.com/Dojo-1/tenth-discriminant/pull/271) merged into research/e29-local-unit-and-kernel-tower at 07598ab684cbc7d401fb72c89e78088a9d023bef. Root [run 44713605093](https://github.com/Dojo-1/tenth-discriminant/actions/runs/44713605093) explicitly checked all five focused declarations, source correspondence and negative controls; tested synthetic merge, original head and resulting merge have identical file contents. Separate push-only focused receipt not observed. Historical duplicate #233 closed without merging; its two mathematical artifacts are byte-identical to #271. Old branch/workflow retained. E41 #246 general integer cancellation remains a distinct draft. |
| 301 field route | #272/#274/#275 retained pending independent review; root receipt above; no public promotion. |
| Maximal-order audit | [#303](https://github.com/Dojo-1/tenth-discriminant/pull/303): original full Gram identity compiled with three standard axioms; separate audit failed on missing import for 302 theorem. Harness corrected at 661112323f83206b3f5c3e7865619640016a0e76; repaired head not rerun. |
| Frobenius/Smith | #296–299: preserve source-specific residue and sparse-row counterexamples, p=3 cubic formal result and non-double-counting. #299 focused and root workflows succeeded on recorded head. New paper bridge below. |
| Analytic zero exclusion | #288–293 and #300–302 remain conditional drafts; #302 reflection module and inherited root checks green on recorded head; analytic source and field-character identification not closed. Endpoint positivity paper deduction in section 5. |
| Observation clocks | #276–278: source-exact PSD and evaluation-factorization, no new field bound. |
| Governance | #279–287: #287 root [run 44901870478](https://github.com/Dojo-1/tenth-discriminant/actions/runs/44901870478) passed imported Phase371–376 coverage and axiom checks; dedicated preflight receipt not established here. Retain draft; no inferred bandit advantage. |
| Other spectral/conductor lines | Preserve Masullo/Hecke angular-uniform zero-count and Weil positivity, Conductor–Zero and Selberg–Ihara negative-index/positive-generator boundaries. Not independently re-audited this round; no status promotion or cross-object transfer. |

## 1. Lifted ordinary derivation in the actual combined row frame

For an odd inert prime p let A=Z[beta], beta^2=-D. Use the actual Phase228 combined polynomial
\[
P_{r,s}=Z^{r-pk}W^{s-p^2\ell}(Z^p-W)^k(W^{p^2}-W)^\ell,
\quad k=\min(\lfloor r/p\rfloor,S-1-s),\quad\ell=\lfloor s/p^2\rfloor.
\]
The Phase228 matrix is integral unimodular and its compact jet identity is already in Phase228CombinedBasis.lean; Phase260/323/331 count both row exponents once. At the original source z, w=star(z), both q=(z^p-w)/p and h=(w^{p^2}-w)/p are integral in A, since reduction at an inert prime is the field F_(p^2).

On the FREE integer polynomial ring Z[Z,W,q,h], define the derivation
\[
\delta=\partial_Z+Z^{p-1}\partial_q,\quad
\delta W=\delta h=0.
\]
Substitution into the rational polynomial ring q=(Z^p-W)/p, h=(W^{p^2}-W)/p intertwines delta with the ordinary derivative holding W fixed. The evaluation of delta^j of the lifted monomial H=Z^(r-pk) W^(s-p^2 ell) q^k h^ell is exactly the original ordinary row jet divided by p^(k+ell). This is an equality before reduction, not an assumption that all rational polynomials are integral at every point. Integrality uses the original inert source.

Modulo p, delta^p is a derivation by the iterated Leibniz rule; its action on Z,W,h is zero and on q is (p-1)!=-1 mod p. Hence
\[
\delta^p=-\partial_q,\qquad \delta^{p^2}=0\pmod p.
\]
The latter follows because the p-th derivative of any monomial in q is zero in characteristic p. For p=3 this supplies the missing abstract-to-ordinary normalized third-jet interface of #299 at paper level. It does NOT transport the particular nine sparse combinations or the rank90 certificate to changed D or Q; the cubic three-sample law still has its k<=3 scope.

## 2. Stronger integral column weights, after BOTH row factors

For an integer polynomial H(Z,W,q,h), its Taylor coefficient after Z->Z+T is computed by
\[
q\mapsto q+\sum_{i=1}^{p-1}\frac{\binom pi}{p}Z^{p-i}T^i+T^p/p
\]
with W,h fixed. All coefficients except the last are integral at the source. In the coefficient of T^j, at most floor(j/p) factors T^p/p can occur. Multiplication by j! restores the ordinary jet (not a different observation). By Legendre's formula the **normalized ordinary** j-th jet in BOTH integer channels is divisible by
\[
p^{w_p(j)},\qquad w_p(j)=v_p(j!)-\lfloor j/p\rfloor
=\sum_{a\ge2}\lfloor j/p^a\rfloor.
\]
The bound is sharp at j=p^2 for H=q^p: the jet is (p^2)!/p^p and its p-adic valuation is exactly one. This simultaneously respects the previously counted horizontal factor because h is constant during the ordinary Z derivative.

Let E be the complete original integer evaluation matrix; U_p the Phase228 row frame; Delta diagonal p^(k+ell). Then U_p E = Delta F with F integral and each scalar column of F at derivative order j divisible by p^w_p(j). Thus every n=R*S maximal minor of F has at least the sum of its n column weights. With C=2|Q| scalar columns per derivative depth, the minimum possible total weight is
\[
I_p=C\sum_{j=0}^{k_0-1}w_p(j)+r_0w_p(k_0),\quad
k_0=\lfloor n/C\rfloor,\quad r_0=n\bmod C.
\]
If r_0=0 the last summand is zero; if there are fewer than n columns then full rank is impossible, so the positive-Gram premise excludes that case. Cauchy-Binet with the original integer diagonal B doubles this index:
\[
v_p(\det G)\ge 2\sum_{r,s}(k+\ell)+2I_p.
\]
This is a simultaneous source factorization, not multiplication of two independently known p-adic determinant divisors. Relative to the exact Phase331/363 row-only budget at p=3 and p=5, the new column term is additional **by construction**. Do not also add independent older factorial/primitive/Smith or Phase387 floors without proving non-overlap; use the larger bound on the same residual or a joint filtration. No historical novelty asserted.

For Phase387 residue counts, a stronger layer estimate is immediate on this same normalized matrix: modulo p^m, only derivative orders with w_p(j)<m can contribute, and fixed j/channel is constant on occupied source classes modulo p^(m+1). For the combined frame h also loses at most one digit under division by p. Thus the number of active generators is bounded by 2*C_m(Q)*#{j<J : w_p(j)<m}. Aggregate layers once; compare with the column-minor bound rather than adding them. Weighted Gram-active classes cannot replace occupied evaluation classes.

## 3. Uniform additional arithmetic budget at the 300 domain

This is a paper-level proof conditional on the source frame, inertness and positive original Gram. Set t=D^(1/4)>=300, rhoThin=ceil(11*t^3/25). The full physical ellipse is contained in the integer rectangle of side counts at most (2*rhoThin+1) and (2*rhoThin/t^2+1). Since t>=300,
\[
2\rho_{\rm thin}+1\le 0.9t^3,\quad
2\rho_{\rm thin}/t^2+1\le 0.9t.
\]
Thus |Q|<=0.81D<=13R/4, using D<=4R+3 and R>=243; C<=13R/2. For every set of n scalar columns, ordered derivative labels j_i (i=0,...,n-1) satisfy j_i>=floor(i/C). Hence sum j_i >= n(n-1)/(2C)-n. For p=3 use w_3(j)>=4j/27-2; for p=5 use w_5(j)>=j/25-1. Write these as a_p j-b_p. Then
\[
\frac{2I_p}{R^2 S}\ge
a_p\frac{RS-1}{CR}-\frac{2(a_p+b_p)}{R}
\ge \frac{2a_p}{13}\frac{S-1}{R}-\frac{2(a_p+b_p)}{R}.
\]
The exact production floor gives (S-1)/R>=399/10000 at R>=10^8. Use the already certified conservative log 3>=1098/1000 and log 5>=1609/1000, and note both lower estimates positive. The resulting exact rational sum is
\[
\frac{33966899387}{24375000000000}>\frac{13}{10000}.
\]
This is a uniform arithmetic increment relative to the combined Phase331 row budget, not just a single finite determinant experiment. It requires both primes inert (from hypothetical class number one and strict small-prime condition at the production domain), and no Gram substitution.

### Conditional 300^4 scalar collision — H as a new field bound

Use the Phase361/363 arithmetic lower L(D) and Phase362 thin-Gram upper U(D)=0.8 log D-4821/5000, ONLY IF re-established on D>=300^4. The new same-Gram gain 13/10000 would suffice: log 300>=5707/1000-1/300 by the existing log301 lower and log(301/300)<=1/300. Thus log D>=4(5707/1000-1/300). With log2>=6931/10000 and the same conservative aggregate rounding debts 1/100000 and 1/1000000, exact rational evaluation gives
\[
L(D)+13/10000-U(D)\ \ge\ 78479/375000000>0.
\]
This is the conditional scalar margin, **not** an already checked 300 field theorem. Reprove every analytic/radius/dimension/lower/log and odd/even field-return statement on the new domain. In particular the 75*t^3 lower guard on R fails at D=300^4+1; use 74*t^3<=R from D<=4R+3 and t>=300. The weaker guard still has 521/74000+1/9000<1/100, with exact spare budget 1897/666000. Do not import the 301-domain theorem at 300 or equate the old padded and thin Grams.

## 4. Executed finite controls and limits

[exact_controls.js](phase392/exact_controls.js) is the same BigInt algorithm executed in this round; reproduce with node research/phase392/exact_controls.js. Initial checker run failed at a malformed fraction-addition call; corrected run passed before the script was committed at 8b0961e434c7eea06a80dd4835a85e5ef8ed634c.

* 2,110 direct expanded ordinary derivatives compared to independent lifted-derivation evaluation, across p=3,5,7 and six inert (p,D) choices, five signed source pairs and four monomial families.
* 120 checks of the p-th derivative identity; 30 sharp j=p^2 cases; explicit split D19/p5 nonintegrality rejected.
* Recomputed source radius and 283 y-slices at D=322^4+15: rhoThin=14,689,950, |Q|=6,538,432,431, n=288,926,236,423,151,306. At p=3, the column index lower is 531970273119810229251132; doubled Gram floor 1063940546239620458502264, scale 776516120992640685982464902. Approximate normalized log contribution 0.00150526. This sample is not assumed class-number-one; it is not a full determinant computation, nor is p=5 inert for this D.
* Exact rational uniform-gain and conditional scalar certificates, and exact 75-cube counterexample, passed. No fresh Lean build, new CI run, or independent referee.

Kill conditions: mismatch of either ordinary-jet oracle, loss of a source coordinate, invalid inert integrality, nonuniform geometry/rounding estimate, or evidence that the extra column term was already used in the exact Phase331 row budget. Any of these requires correction before formal promotion. Re-run independent arithmetic tests and source-to-field review before claiming a new bound.

## 5. Separate analytic advance: endpoint positivity on the real axis

For a nontrivial quadratic Dirichlet character chi, the pinned Mathlib [Nonvanishing.lean](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/NumberTheory/LSeries/Nonvanishing.lean) contains zetaMul_nonneg, LSeriesSummable_zetaMul and LFunction_ne_zero_of_one_le_re. Phase388 proves real-axis reality, and Phase386 supplies continuity. For real s>1 the classical absolutely convergent product zeta(s)L(s,chi) has coefficients a(n)=sum_(d|n)chi(d). These are multiplicative, with a(1)=1 and a(p^k)>=0 from chi(p) in {-1,0,1}; hence the product is positive. Since zeta(s)>0, L(s,chi)>0 for s>1. Continuity yields L(1,chi)>=0; nonvanishing at 1 upgrades to strict positivity. This closes the missing hone premise of Phase388 at paper level using known mathematics, not a new analytic theorem. It does not construct the primitive field-character map, actual Dedekind zeta factorization or Epstein central positivity. Formalize using pinned API rather than adding an axiom. No claim of GRH, Siegel-zero exclusion, or unconditional d<=199.

## 6. Next formal gates

1. Formalize the free-polynomial derivation and exact combined-source Taylor denominator filtration; supply coefficient divisibility in both actual channels.
2. Prove a column-weighted maximal-minor determinant lemma, then specialize on the already existing combined frame. Reuse Phase331 coprime product with updated per-prime exponents, not an independent divisor multiplication.
3. Reprove thin-count upper, uniform gain and conditional scalar margin in Lean, then rederive 300 analytic and field transport guards. Preserve #50 independent review.
4. Instantiate quadratic endpoint positivity on Phase388; leave the separate field and Epstein hypotheses explicit.
5. Keep research branches/drafts with genuine source or analytic review gaps; no branch deletion or CI bypass. This round used skip-ci commits to conserve resources; existing logs inspected, not new exact-head Lean runs.
