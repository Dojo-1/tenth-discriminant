# Section interactions in the active ordinary jets

This calculation concerns the selected rows of Phase 511. The determinant estimate and this stability calculation use different normalizations.

Write m = S − 1 and d = r − s. Every term in the active row is indexed by (r − t, s − t), with 0 ≤ t ≤ s. The selected condition gives r ≥ m + s, so subtraction preserves d exactly. Consequently b = floor((d − m)/(2S)) and the selected predicate are constant on the entire chain. The center may vary along that chain. The draft Lean lemma uses Phase498.targetFin_labels.

## Weighted bound

Fix a chain and take W(r,s) = (r descending m) (2 S ρ²)^s. For the actual active jet matrix A, conjugate by W to form B = W⁻¹ A W. The two descending factorials cancel exactly. At offset t the magnitude is

    choose(s,t) (|a(r,s)| / (2 S ρ²))^t ≤ 1/(2^t t!).

The center is the ceiling of (1 − 0.756 C(k))ρ², between zero and the integer ρ². The inequality uses s < S. It remains valid for arbitrary changes of center within that interval. Both row and column sums of |B − I| are bounded by 3/4, using 1/t! ≤ 1/2 for t ≥ 2. Thus the Euclidean operator norm of B − I is at most 3/4 and the inverse norm of B is at most 4. In finite dimensions the inverse series terminates.

For two cells on a chain separated by at least g ≥ 1 offsets, the direct block norm is at most 2^(1−g)/g! by the same row and column estimates. Across scales n this is summable if the number of partners M_n and the gaps g_n satisfy Σ M_n 2^(1−g_n)/g_n! < ∞. In particular g_n ≥ n for n ≥ 1 suffices for any fixed exponential growth of M_n. Adjacent partitions have no such guarantee.

## What survives in the Gram matrix

For a partition of the selected rows by d, the active transformation is block diagonal with determinant one in every block. Hence for a positive definite principal Gram matrix G on those rows, the quantity

    log(∏ det(G_dd) / det(G))

is exactly invariant under the active congruence. This also follows for arbitrary unions of complete chains. Cross-chain correlations can persist. The weighted bound on B alone gives no uniform estimate for the unweighted Gram correlations or for the conditioning of W. No infinite Gram limit or summability of the actual cross-chain Gram blocks is asserted.
