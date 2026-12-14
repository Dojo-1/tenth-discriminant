# Phase 435 — discrete summation instead of integration

14 December 2026. Parent Phase434 bd303bb9874a7635eed73b528df063899a1563ad. This branch is staged separately while Phase434's focused CI is running; no second CI is dispatched. Do not promote the new Lean source before a successful exact-head build. This is a simplification of the existing 252^4 proof target, not a smaller cutoff or new theorem about fields.

## Protocol
Freeze the Phase433 source, radius, aspect ratio, endpoint D0=252^4, R0=10^9, S0=40,000,000, K=25.000001. Retain the Phase434 actual squared-jet row factor. Replace the analytic summation of its factorial corrections with explicit disjoint original-row blocks. Retain a four-term positive odd-log prefix for each radial band. Require positive endpoint margin after these deliberately weaker estimates. Kill this replacement if integer arithmetic differs from its rational interpretation, any selected block leaves its original band, or the margin is nonpositive.

## Algebraic log decay
For 0<=x<1, put z=x/(2-x). The inherited oddLogPrefix_le with N=1 and log_transform_identity give
    -log(1-x) >= 2z >= x+x^2/2.
The last inequality follows by multiplying by the positive 2-x; the remaining numerator is x^3/2>=0. Thus no new differentiation or integration lemma is required. The exact factorial ratio has
    log((r)_J/r^J) = sum_{k=0}^{J-1} log(1-k/r), J<=r.
Use ordinary falling-factorial factorization and finite linear/square sum identities. This yields exactly the Phase433 two corrections. Phase435DiscreteSums.lean stages both lemmas.

## Disjoint finite blocks
For each q>0 and i, select exactly floor(S/q) original rows
    r(i,k)=ceil(i*S/q)+k, 0<=k<floor(S/q).
Since i*S <= q*ceil(i*S/q) <= i*S+q-1 and q*floor(S/q)<=S, all selected rows satisfy
    i*S <= q*r(i,k) < (i+1)*S.
Consequently floor(q*r(i,k)/S)=i, and the block map is injective across (i,k). For all i<25q the selected rows lie below 25S<=R. No measure-theoretic integral or approximation of cardinality is needed. The candidate Lean module includes the explicit block bounds, band identity, and injectivity. The unused rows retain their nonnegative savings.

For radial savings use q=16, i=49,...,399, same as Phase434. The band b_i=0.500001+16/(i-16) lies strictly between 0 and 1. Set z_i=(1-b_i)/(1+b_i). Lower-bound -log b_i by 2*(z_i+z_i^3/3+z_i^5/5+z_i^7/7), via the inherited oddLogPrefix_le. With u_i=499999(i-16)-16000000 and v_i=1500001(i-16)+16000000, z_i=u_i/v_i. Each scaled floor is the exact natural quotient
    floor(10^12*2*(105*u*v^6+35*u^3*v^4+21*u^5*v^2+15*u^7)/(105*v^7)).
Sum floors before normalization. The total is 175225390992815.

For factorial savings use q=64, i=75,...,1599. Every selected row r>=75S/64>7S/6, so rho+S<=r holds under Phase433 rho<=S/6. Also r<(i+1)S/q. Thus
    sum selected 1/r >= (1-q/S0) sum_i 1/(i+1),
    sum selected 1/r^2 >= (1-q/S0)/S * sum_i q/(i+1)^2.
Round each summand down to 10^-12. The two exact scaled sums are 3053931409349 and 807682224140. The new Lean module stages pure natural finite-sum certificates; the source-to-log identification and aggregation remain separate proof obligations. The proof does not use arbitrary numerical upper bounds on a selected determinant.

## Exact retained gain
| Component | Directed lower floor / 10^9 |
|---|---:|
| Radial | 17522530 |
| Linear factorial | 4886281 |
| Quadratic factorial | 430763 |

Combined conservative floor is 0.022839, replacing Phase433's 0.022856, at a cost of only 0.000017. The earlier directed endpoint margin 75103/10^9 becomes at least 58103/10^9, still strictly positive. All other source and arithmetic guards are unchanged. This is a genuine proof-simplification candidate: the entire logarithmic summation budget can use integer sums and explicit injections of actual rows.

## Reproduction and evidence
    node research/phase435/discrete_guard.mjs
The identical JS function body was executed in code mode. A separate Python Fraction computation verified all 351 natural-prefix floors and the three total integer sums; the tested block endpoints covered 866676 cases across S=1..512 and four large S, q=16 and 64 (empty blocks skipped). No discrepancy. The natural formula is checked independently of the rational-prefix formula, and the endpoint margin is exact. These are M finite certificates, not a Lean theorem about a field. The new Lean file contains candidate proofs with no admitted placeholders, but it has not been compiled. In the next formalization round use the Phase434 exact row determinant upper, the Phase435 block injection and finite integer sums, then complete the uniform domain and arithmetic replacement. No new CI, no Work, no main write.
