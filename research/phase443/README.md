# Phase 443 — affine tangent compression of short derivative loss

2026-12-15. Frozen parent 5eda1a75a1001abd0fa31d88e87758bad8c0cbaf. Live run 49502050858, job 152394702635, succeeded. Phase442 RadialJetMajorant.Phase442 audit: 17 declarations/17 theorems; Phase442 local namespace: 16 declarations/15 theorems, standard three permitted axioms. The Phase441 guard and controls and Phase442 subset controls all replayed. The stronger coefficient identity, actual ordinary-jet transport and local short factorial log inequality are P at the frozen head. Phase440's verified 252^4 remains untouched.

## Target and failure rule
Freeze the original Gram and Phase442 local inequalities; preserve 250^4 as the candidate cutoff. Replace the derivative-depth grid by a universal affine minorant on x=j/S in [0,1]. Require exact rational positivity, kernel-checked local transport and both finite sums; no statement of a new field bound in this round. On failure retain H; no weakening of the actual determinant source. One focused capped job, no Work mode, no main write. This is exploratory proof simplification, not a blind test. The remaining enterprise balance is unverified.

## 1. Uniform affine lower without enumerating derivative bands
Let a=1/S, e=1/39000000, x=j/S, u=r/S, v=(i+1)/64 and L a nonnegative rational lower for log(6i/64). In a short row iS<=64r<(i+1)S with 11<=i<75 and rho<=S/6, we have r>=rho, u<=v and ell=log(r/rho)>=L. Because j is an integer, x(x-a) and x(x-a)(2x-a) are nonnegative (zero if j=0). Also j<S implies 1-x-a>=0. Hence the exact Phase442 logarithmic loss divided by S is
    P=2(1-x-a)ell+x(x-a)/u+x(x-a)(2x-a)/(6u^2)
      >= 2(1-x-e)L+x^2/v-e/v+(2x^3-3e)/(6v^2).
Indeed xa<=e and ax^2<=e. The positive ax^2 and the a^2 x term are handled explicitly; no sign assumption on x-e is needed. This is important for huge S and tiny positive x.

For t>=0, x^2>=2tx-t^2 and x^3>=3t^2 x-2t^3 by (x-t)^2>=0 and (x-t)^2(x+2t)>=0. Consequently
    P >= A+B x,
    A=2L-t^2/v-2t^3/(3v^2)-e(2L+1/v+1/(2v^2)),
    B=-2L+2t/v+t^2/v^2.
If a rational m<=A and m<=A+B, then m<=A+Bx for ALL x in [0,1]. These are two endpoint inequalities for an affine minorant, not endpoint sampling of the actual loss. No assumption of the location of the minimum or maximum of the original derivative ratio. The candidate Lean theorem affine_tangent_loss states this universal lemma, and short_row_log transports it to the original ordinary derivatives with j<=r. High derivatives still vanish and are not logged.

## 2. Finite rational witnesses
For each of 64 short bands choose t=k/1024 with k in [0,1024]. Directed eight-term odd-log prefixes with binary range reduction certify L, rounded down to 10^-12. Search uses the sign of B to locate two nearby choices (a heuristic, not a proof premise); then take the better exact lower of A and A+B, rounded down. The proof checks the selected witnesses regardless of how they were found. Exact scaled short mass is 89172696988771. The radial natural prefix formula agrees with the 1536 original Phase441 directed rational floors, sum 881789125992839. Both sums are staged for kernel evaluation with decide +kernel. The new radial and shortLoss row sums reuse the checked injective block_sum_lower. Existing long first and second totals remain 3053931409349 and 807682224140.

The scalar short normalized lower becomes 2229313/10^9, versus 2172256/10^9 before. The combined conservative floor becomes 29591/10^6 and the directed endpoint margin at 250^4 is at least 435662/10^9. This improves the margin while replacing 4096 derivative subband checks by 64 log witnesses and 128 affine endpoint inequalities. No requirement to use the stronger total in the eventual field theorem: the old .029533 remains a valid conservative target if the transport succeeds.

## 3. Correction guard against double counting
The old Phase436 invActive tests only rho+S<=r. For a smaller rho/S this can be true even in short rows i<75. Therefore do NOT aggregate old invActive over all rows and add shortLoss. Define longInv and longInvSq with an explicit rowIndex>=75 mask in addition to the old active guard. Phase443.short_long_disjoint states that they vanish throughout the short sector. Radial loss may coexist with either because it is a separate uniform factor in the same pointwise inequality. The next aggregate must use the MASKED long sums, reapply the existing q=64 block injection, and combine them with the short penalty. The remaining determinant aggregation, domain guards and arithmetic source return are not yet proved for 250^4.

## Evidence and reproduction
    node research/phase443/tangent.mjs
The identical JavaScript function body executed in code mode; the exported wrapper is staged for CI, not a separately executed Node run. Exact checks of rational floors, log upper guard and radial numerator/denominator agreement all passed. The new Lean module is H until exact-head compilation, namespace audit and all receipt replays succeed. The numerical certificate is M. Independent human semantic review remains open.
