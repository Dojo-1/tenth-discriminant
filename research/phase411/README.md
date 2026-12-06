# Phase 411 — norm obstruction and sampled class transport

Research continuation from the Phase410 repaired determinant head 14ac0c2d406261d60dd314cbe5b810bcca4c2ba2. This branch is separate from PR #309 and its active integrated CI. No Work mode, main merge, audit exemptions or new workflow changes. Freeze the determinant target at 256^4; no fresh proof receipt is claimed here.

## Arithmetic discriminator and proof

Let D=-d be a negative fundamental discriminant, d>4. For distinct primitive integral ideals I,J in the same class, I*conj(J) is principal with an integral generator alpha whose norm is N(I)*N(J). If alpha were rational, I=(alpha/N(J))*J would give rational proportionality of primitive integral ideals, forcing I=J: in prime ideal factorizations, a nonzero rational valuation shifts both split valuations equally, and likewise shifts inert and ramified rational-prime valuations; primitivity forbids a nontrivial shift between primitive ideals. Thus distinct I,J in the same class require a nonrational generator, equivalently a solution x^2+d*y^2=4*N(I)*N(J), y nonzero, x congruent to D*y modulo 2. Failure of this equation certifies class distinctness. A represented norm alone does NOT certify equality. This contains the strict short-product obstruction and is stronger on some products beyond its boundary.

Within a genus, vertices are primitive ideal copies. A pair whose norm product lacks a nonrational representation is a certified compatibility edge. All ideals in a witnessed clique represent distinct classes; h>=g*max_genus clique_size, with g the number of genera. Norm groups with repeated ideals can be compressed into a vertex with full multiplicity if their square norm is nonrepresented, or conservatively one copy otherwise. The existing split-prime order floor is retained by max. Exact weighted search uses independent-color upper bounds and a 4000-node per-search cap; a truncated search returns only a witnessed feasible clique, never an optimum assertion. Count and reciprocal-norm objectives remain distinct.

Predeclared control: retain the Phase404 prefix and order floors at the same d and norm domain, require no false class distinction and no decrease in the bound. Verify primitive norm multiplicities and class comparisons against reduced-form calculations, which are not inputs to the certificate.

## Exact bounded experiment: norm graph

Source f01287947705ab3fd67ed7035b0fdf82a970f84f, research/phase411/norm_graph.js.
d<=20000, primitive norm<=64, 6077 actual fundamental discriminants.
388928 shell multiplicity checks; 1093011 norm-pair checks; 140819 new compatibility edges beyond the strict guard; 6660217 independently checked distinct-class pairs. 35368 completed searches and 2 capped searches returning valid witnesses; 257846 search visits. Capacity improvements in 761 fields; improved selected ray count in 2463 and reciprocal-norm mass in 2458. Additional arithmetic exclusions under h<=H for H=1,2,5,10,20,50,100 respectively 0,0,0,10,16,21,15. Largest capacity gain: d=13919, g=2, old floor 152, new floor 162, independent h=162. These are bounded arithmetic results [M], not a new uniform discriminant bound.

Correction retained: the initial hostile example incorrectly claimed norm 6 was nonrepresented at D=-20; 1+sqrt(-5) has norm 6. The first run stopped at the assertion before recording or committing results. Corrected controls explicitly require norm 5 and 6 represented and norm 7 nonrepresented at d=20, and run before the field sweep. All reported measurements are from the corrected run.

## Directed analytic transport

Source 07741bdf387ee218a7eef7b995d6fa3385775bb1, research/phase411/norm_graph_mellin.js.
Use the same Phase406 directed fixed-point arithmetic and genus moment intervals at s=7/8, d<=1000, N=64, scale 10^14. Instead of proxy reciprocal mass, maximize the actual nonnegative single-ray lower gain above the no-ray class penalty. Keep previous individually resolved prefix and common-clock bounds by componentwise maximum; compare identical surviving H hypotheses. H in {1,2,5,10,20,50,100}, plus actual h only as an independent diagnostic cap. Require exact witnessed clique and independent class validation. Kill claimed analytic improvement if no matched envelope improves or any valid bound exceeds the independent global interval lower endpoint.

303 fields; 901 prior arithmetic contradictions; 4 additional graph contradictions; 1450 surviving envelopes, all with valid h<=H. 1326 searches, no capped search, 20126 visits, all selected cliques validated. 179 raw gain comparisons, 57 strict final envelope improvements across 16 fields, zero positive envelopes. All 1450 independent global interval comparisons passed. Largest gain at d=359,H=20,h=19: -36.20319295524821 to -35.82365723728099, gain 0.37953571796722. Two norm-eleven rays added to the old prefix. Minimum gap to the global interval lower endpoint 0.36831744205712. Evidence [M] conditional on external classical ideal, genus and analytic identities. No sign exclusion.

## Exact sampled class equivalence, beyond norm compatibility

Source da4c7260070a9f9201d514011b5f8c89c60fea4a, research/phase411/sampled_class_mellin.js.
Take theta=(eps+sqrt(D))/2, eps=D mod 2 in {0,1}, c=(d+eps^2)/4, theta^2=eps*theta-c. Primitive norm-n ideals are generated by n and theta-r for roots r modulo n, equivalently primitive form roots b with r=(eps+b)/2 and b^2+d divisible by 4n. This uses ideal-root arithmetic, not reduced class labels. For I=(n,theta-r), conjugate J=(m,theta-s), the product lattice has integer generators (nm,0),(-ns,n),(-mr,m),(rs-c,eps-r-s). Its index nm follows from ideal norm multiplicativity and is independently checked by the gcd of its two-by-two minors. An integer vector u lies in this lattice iff every determinant det(v_i,u) is divisible by nm: the gcd of the augmented lattice minors is then unchanged, and the inclusion of equal finite-index lattices is equality. For distinct primitive ideals rational generators are impossible by the first lemma, so enumerate all nonrational elements of norm nm using the exact bounded norm equation. If one lies in the product lattice, its principal ideal lies in that product with equal norm, hence is the product. This is equivalent to class equality. Both signs of the imaginary coordinate are tested with the real coordinate nonnegative, which covers all solutions up to simultaneous sign. Union-find returns exact sampled class partitions; pairwise transitivity and all independent reduced-form labels are checked.

This is a finite partial class-group computation, not a certificate independent of class identification in the literal sense: it computes its own sampled equivalence relation, rather than consuming external class labels or a full class-group enumeration. Classical ideal-theory bridges remain external to Lean. No novelty or complexity advantage claim.

At d<=1000, N=64: 438746 ideal pairs and independent reduced-form comparisons, 566777 norm-candidate membership tests, 62909 same-class pairs, 188624 pairs with represented norm but no generator in the actual product lattice, 663 bucket partitions. No disagreements. No extra capacity gain over the graph in this domain. At s=7/8 use best single ray per resolved class, then compare the resolved multi-ray clock with the best single-ray lower bound using the same dyadic grid and directed arithmetic. 17 additional final envelopes improved in five fields over the graph baseline; 0 additional improvements from class-resolved multi-ray clocks. 1450/1450 independent interval checks pass; 0 positive envelopes. Largest extra gain 0.03377642478250 at d=359,H=20, final -35.78988081249849. Matched negative clock result survives after eliminating class-assignment uncertainty. Minimum global interval gap unchanged. Keep one-ray resolved partition as bounded evidence [M]; retire the claimed multiray improvement on this grid/domain [R]. No general impossibility result.

## Reproduce

    node research/phase411/norm_graph.js
    node research/phase411/norm_graph_mellin.js
    node research/phase411/sampled_class_mellin.js

The scripts were executed in Chat code mode. Exact bounded integer arithmetic and directed interval comparisons, not independently authored or formally verified Lean theorems. All three are research-only and have no fresh integrated CI receipt.

## Verification frontier and other fibres

PR #309 exact head 14ac0c2 remains unchanged; source correspondence passed; at the latest inspection 12 of 28 workflows successful, 16 running, including integrated Lean run 47691586905/job 146215091528. No new compiler diagnostics available. The previously failed root and four targeted repairs are retained in Phase410 CI_REPAIR.md. No promotion of the 256^4 actual-field candidate. Prior primitive-character, Epstein/Dedekind, Hecke/Ihara/conductor/Smith and real-zero exclusion lines remain at their prior evidence levels; improved sampled occupation is an input for future analytic work, not a solution of those bridges. Do not interrupt the active CI or merge this research branch into its head. Independent review #50 remains required.
