# Phase 434 — actual ordinary-jet row transport

14 December 2026. Parent Phase433 a72ceb7e68994bd923b422e304bfa0b69744456d. Evidence floor: the separate Phase432 exact head 3c3999600fbca8327a44b0d0fb2040cbb065b297 has now completed the full Lean build, import coverage (508 modules), compiled namespace audit (10076 logical declarations, 8445 theorems) and negative controls. Run 49231469519 and its two focused companion runs succeeded. In particular the 256^4-to-163 same-Gram/CRT composition is kernel-checked on that branch, with permitted axioms propext, Classical.choice, Quot.sound. Main is not changed. Independent human semantic review #50 is still open.

## Frozen proof target and kill conditions
No new numerical cutoff is promoted here. Formalize the exact source-level step that Phase433 needs: all ordinary jets, both factors in one bound, and the original determinant through the existing integral unitriangular radial operator. No C1, no zero-free premise, no field-classification theorem, no selected minor, no Hasse-column substitution. Fail the promotion if any compile, transitive axiom audit, exact receipt replay or guard control fails. The candidate source is staged in the root but this round runs only the narrow module job; do not describe it as a new whole-library audit.

The same-file addition to RadialJetMajorant exposes the already proved private coefficient-to-norm transport with a tighter integer-center constant. Every inherited declaration remains byte-for-byte unchanged before the appended section. The new center bound 0.500001 includes the odd-radius rounding debt, for rho>=1000.

## Exact row statement
For i=floor(16r/S), define b=0.500001+16/(i-16) on 49<=i<400, else b=1. For 0<=s,j<S and j<=r, the original ordinary jet satisfies
    |jet| <= b^s*(r)_j*rho^(r+s-j).
In band, i*S<=16*r and j<=S imply j*i<=16*r, hence j/(r-j+1)<=16/(i-16). Outside use the inherited no-loss estimate. All j>r vanish.

The falling ratio F_j=(r)_j/rho^j is monotone from j to J provided 0<rho and rho+J<=r+1, by the exact descending-factorial factorization and (r-j)_({J-j}) >= rho^(J-j). This is stronger than just a numerical comparison. In the actual row estimate use J=S-1 when rho+S<=r; outside use the old max(1,r/rho) bound. This safe factorial domain includes Phase433's r>=ceil(7S/6) when rho<=S/6.

The full squared row factor is
    B_rs = b_r^(2s)*rho^(2(r+s))*F_r,
    F_r = ((r)_(S-1)/rho^(S-1))^2  if rho+S<=r,
          max(1,r/rho)^(2(S-1))    otherwise.
The proof bounds every column by B_rs, so the two effects are jointly valid and no simultaneous maximizer assumption is made. Apply the original diagonal identity, positivity, Hadamard, and the determinant-preserving radial operator to get
    log det(original integer trace Gram) <= sum_{r<R,s<S} log(2*n*S*B_rs).
The theorem requires the actual interpolation cardinality and point norm bound; it does not assert them for the new cutoff.

## Promotion boundary
The new Lean file is a candidate until its exact-head CI succeeds. This closes the pointwise-to-determinant portion, not the remaining uniform summation and field return. Phase433's paper derivation and scalar receipt remain as earlier: positive margin at 252^4, negative diagnostic at 251^4. The next precise formal target is to bound the actual finite row log sum by .8 log D-1.05807-.022856, using disjoint band cardinalities, log/falling-factorial inequalities and the uniform 252 domain, then tighten the existing ten-prime term and replay the field transport.

The focused workflow uses one Ubuntu runner, 30-minute cap, inherited pinned Mathlib and exact receipt replays. No Work mode, no PR-triggered fanout, no new whole-root CI, no assumption about the remaining enterprise CI allowance.
