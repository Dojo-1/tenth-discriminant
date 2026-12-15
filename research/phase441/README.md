# Phase 441 — sharper coefficient transport and the short derivative sector

2026-12-15. Frozen parent 7c39086833be65d1e5244c61a3c1053f18dda7b0. The exact-head focused CI [49475771100](https://github.com/Dojo-1/tenth-discriminant/actions/runs/49475771100), job 152306841601, completed SUCCESS, including Lake build, all five namespace audits (178 logical declarations, 161 theorems) and exact Phase433/435 Node receipt replays. The 252^4 actual-field theorem and its separate CRT contraction to 163 have passed the clean build gate on this research branch. The printed endpoint axioms are propext, Classical.choice, Quot.sound. Main is not changed; independent human review and cross-method alignment remain open. No new whole-root audit is claimed.

## Protocol
Freeze the original source G, R=floor(D/4), S=floor(R/25), rho=ceil(.405 D^(3/4)), integer center floor(rho^2/2), all ordinary jets, full trace metric and the same arithmetic replacement factor. Seek a stronger coefficient estimate and a disjoint short-row factorial correction; use q=64 for all row blocks and derivative subbands. Require both exact scalar positivity at 250^4 and the uniform source guards. Retain 249^4 only as a below-domain scalar negative control. The design is exploratory (the initial scalar estimates informed the target), not a blind experiment. Do not promote the new cutoff until the source transport is independently checked in Lean. No new CI in this round.

## 1. Better radial coefficient via a finite sampling identity

For 0<=s,j<=r, r>0, 0<=h<=1, write the existing RadialJetMajorant.coefficient as
  C(r,s,j,h) = j! [x^j] (h+x)^s (1+x)^(r-s).
This follows termwise from choose/falling-factorial identities in the ordinary Leibniz expansion. Rewrite h+x = h(1+x)+(1-h)x, giving
  C/(r)_j = sum_{k=0}^s binom(s,k) h^(s-k)(1-h)^k binom(r-k,j-k)/binom(r,j),
with the binomial ratio zero when k>j (then also no contribution). For k<=j, the ratio is (j)_k/(r)_k <= (j/r)^k, since (j-l)/(r-l)<=j/r for 0<=l<k. Therefore
  C(r,s,j,h) <= (r)_j * (h+(1-h)*j/r)^s.
This is the actual coefficient of the existing radial polynomial, not a surrogate norm or an appeal to independence of samples. Equivalently, it is the elementary positive expansion of a hypergeometric probability-generating function. It replaces h+j/(r-j+1) by the tighter h+(1-h)j/r. The ordinary-jet norm transport already established in Phase434 then gives this stronger factor times rho^(r+s-j).

With h=.500001 and q=64, on block i=q,...,25q-1, iS<=q*r<(i+1)S, we have r>=S>s and j<S, so the valid uniform factor is b_i=h+(1-h)q/i. Use b_i=1 at i=q. Unselected rows retain the existing no-loss estimate. Select floor(S/q) original rows per band using Phase435's injective map. Each -log b_i lower uses four terms of the positive odd-log prefix. The radial saving is at least
  ((1/q-1/S0)*(1-1/S0)/K^2) * sum_i (-log b_i)_lower,
S0=39000000, K=25.000001. The receipt floors the logarithms to 10^-12 before summing.

## 2. Short derivative sector — recover a previously discarded penalty

Write J=S-1. For all 0<=j<=min(J,r), r>=rho>0,
  ((r)_j/rho^j)/(r/rho)^J = ((r)_j/r^j)*(rho/r)^(J-j).
The squared log loss relative to the old crude row maximum is at least
  2(J-j) log(r/rho) + j(j-1)/r + j(j-1)(2j-1)/(6r^2).
The latter two terms follow from the checked Phase435 quadratic log inequality (j=0 contributes zero). High derivatives j>r vanish. For short blocks i=11,...,74, r>=11S/64>S/6>=rho. With k=floor(q*j/S), x=k/q, v=(i+1)/q, use the lower
  S * [ 2 max(0,1-(k+1)/q-1/S0) log(6i/q)_lower
         + x(x-1/S0)/v
         + x(x-1/S0)(2x-1/S0)/(6v^2) ],
with the last two terms zero at k=0. Indeed j/S>=x, (j-1)/S>=x-1/S0, r/S<v, and (J-j)/S>=max(0,1-(k+1)/q-1/S0); for k>=1 all polynomial factors are nonnegative. This bound holds uniformly over every derivative in its band. Take the MINIMUM over all 64 derivative bands for each i, including bands that may be empty; this is conservative. No derivative maximizer need be assumed. The selected short-row contribution is at least (1/q-1/S0)/K^2 times the sum of these 64 minima. All logarithms use eight-term odd-log prefixes with binary range reduction. This is a new row-envelope proof target, not a checked Lean theorem.

The old two factorial corrections on the long sector i=75,...,1599 remain unchanged except for the weaker S0. Short and long selected rows are DISJOINT. The radial factor is independent of j and valid for the same squared-jet comparison, so its saving may be combined with either derivative correction without counting a derivative penalty twice. No selected determinant; the full row sum is still the original Gram.

## 3. Uniform source extension at 250^4 (paper level)
With t=D^(1/4)>=250, choose R0=975000000, S0=39000000, K=25.000001, A=.405001. The floor/aspect and center guards follow as before. The earlier pi>3.14 is insufficient for the interpolation count at this endpoint; replace it by the classical pi>3.14159 and use the exact cell bound (1+t^2)/(2t^3). The exact endpoint lower exceeds .51. The upper padded count remains below .519D and hence C<=52S. R>=62.499t^3, rho<=A t^3, 6rho<=S, rho>=1000. Improve the old log t<=t to log t<=t/2: log t=2log sqrt(t)<=2(sqrt(t)-1)<=t/2 by (sqrt(t)-2)^2>=0. Thus log D/R<=2/(62.499t^2)<1e-6 (the old looser log guard fails at 250). The count-log and endpoint debts .000003 and .00052 survive, as do the radius log and raw prime mass bounds. All exact endpoint comparisons are recorded; uniformity follows from the same monotone reciprocal bounds. The classical pi inequality still needs Lean transport. Recompute the same ten-prime and column floor sums with R0=975000000 rather than using the previous 10^9 domain: the original lower .00444 and .01386 remain valid as scalar comparisons. This is a paper-level extension of the earlier source argument, not an invocation of a 252-domain theorem outside its hypothesis.

## 4. Directed exact budget

| Component | Lower floor in billionths |
|---|---:|
| Radial replacement | 22044689 |
| Long first factorial | 4886281 |
| Long second factorial | 430763 |
| Short factorial replacement | 2172256 |

Total conservative saving 29533/1000000; replace the old .022839, do not add it. Keep the existing baseline .8 log D-1.05807 and arithmetic lower constants. The scalar gap is monotone on the new domain.

| n | n^4 | lower margin / 10^9 | upper margin / 10^9 |
|---:|---:|---:|---:|
| 252 | 4032758016 | 6752103 | 6752104 |
| 251 | 3969126001 | 3571232 | 3571233 |
| 250 | 3906250000 | 377662 | 377663 |
| 249 | 3844124001 | -2828707 | -2828706 |

Thus 250^4 is a new paper-level same-source candidate. The negative 249 scalar diagnostic is outside the proposed source domain. This is not a new actual-field theorem. Existing 252^4 is verified on the frozen parent. The candidate must re-establish every actual source guard and both envelopes in Lean before promotion.

## 5. Reproduction
    node research/phase441/guard.mjs
    node research/phase441/controls.mjs

The identical JS function bodies were executed in code mode and exported with Node invocation wrappers, not run in a separate Node process. Exact finite controls: 12528 generating coefficient identities and upper inequalities, 163624 inner coefficient-loop checks (ratios tested when k<=j), 1280 short-row endpoints and 1430 derivative endpoints. A negative control r=s=j=1 shows that h^s cannot be retained after all derivatives hit radial factors. All these checks are M; the new universal source transport and 250^4 are H. No work mode, main write or additional CI. The frozen successful 252^4 parent remains untouched. Next step: formalize the coefficient identity and the short-row minimum lemma, then the smaller uniform domain. Preserve the determinant/CRT distinction and human reconstruction map for Tao's objectives.
