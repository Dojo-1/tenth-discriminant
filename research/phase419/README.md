# Phase 419: quotient occupancy without orbit completion

Formal threshold frozen at 256^4. See CI_REPAIR.md for the separate uncompiled Lean repair. No new analytic endpoint or zero-free theorem.

## Pre-registered discriminator and proof-level floor

Let G be the actual ideal class group, g=[G:G^2], and B a certified cyclic subgroup of G^2 of order e. Distinct e-th powers certify distinct B-cosets: equality of cosets implies x^e=y^e. Within a genus the obstruction is G^2[e]/B; the converse is false in general (Z/4 x Z/4, B=< (2,0)>). If G^2 is cyclic the kernel equals B. For k_C verified distinct cosets in genus C, h>=g*e*max_C k_C. No full class-group enumeration in the certificate. Enumeration of the selected subgroup itself is shared and charged separately.

Test all negative fundamental discriminants 5<=d<=20000, sample primitive roots through N=4,8,16,32, select the largest exact cyclic subgroup from squares of oriented split primes <=19 with first-return cap 64. Compare to optimized classical coset saturation with identical seeds and subgroup setup. Prediction: sparse fingerprints may save group products while preserving the bound; kill any universal superiority or injectivity claim on a single contrary case. Complete reduced forms used after certificates for reference-label and bound validation. Product count is not bit complexity or measured wall-time superiority; membership/hash, gcd, reductions, and preprocessing cost are not separately timed. Correlated code authorship; classical ideal/form/genus correspondences are external to Lean.

## Results and stronger control

6077 fields; 264454 reference forms; 418260 shared setup products; 5817 nontrivial selected subgroups. 24308 field/cap comparisons, 2061176 reference label checks, 280 synthetic cyclic kernel controls and an explicit noncyclic collision. No invalid lower bounds. At N=4, 41752 vs 76440 local products, but 10 weaker bounds; d=2379 already gives a real collision. At N=8/16/32 the fingerprint is more expensive in aggregate. Thus the power map is a sound one-sided certificate, not an exact quotient representation.

Stronger classical baseline: classify observed seeds by x*y^(-1) in B, using a hash of the same certified B, with one representative per discovered coset, no saturation. Also compare power buckets refined by relative membership. Corrected initial control to handle e=1 at zero product cost; do not credit trivial-subgroup quadratic scanning as a gain. Static schedule chooses the smaller of the two known worst-case costs (direct sum_C binom(m_C,2), saturation (e-1)*sum_C m_C, with m_C counting observed seeds outside B). It is selected using input data only, not measured outcomes. Both exact algorithms compute the same observed quotient equivalence relation; all 48616 pairwise partition-equivalence controls pass. Static local-product counts at N=4/8/16/32 are 4042/16526/39051/83166 vs saturation 76440/109915/125973/132619. At N=4 including shared subgroup setup, 422302 vs 494700 products. The exact direct method already dominates aggregate power-fingerprint work on all caps. The power-bucket hybrid has isolated wins over direct, not an overall advantage and not a novel algebraic result. Preserve the negative result [R] for a uniquely spectral advantage. Class bounds are identical for direct and saturation. Direct membership does not supply the unobserved reduced-class rays needed for Phase418's analytic weight gains; no new analytic envelope claim.

Reproduce from repository root:
    python research/phase419/power_fingerprint.py 20000
    python research/phase419/relative_membership.py 20000

Sources transferred from executed Python files; receipt JSON contains the local experiment values. Source hashes must match the executed files before claiming an exact source receipt. No new research-branch CI; public main unchanged. Independent human review outstanding.
