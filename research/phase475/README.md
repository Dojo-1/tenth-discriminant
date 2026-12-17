# Phase 475 • A smaller reciprocal prime tail

Paper result with rational controls. For every natural R,

    largeReciprocalTail R 10000 ≤ 41/171325 < 0.000240.

Let f(x) = log(x)/(x(x−1)). For x ≥ 2 it is positive and decreasing.
Indeed the derivative has numerator x−1−(2x−1)log(x), negative since
log(x) ≥ (x−1)/x by log(1/x) ≤ 1/x−1.

Partition the integers above 10000 into consecutive blocks
B_j = (10000+210j, 10000+210(j+1)] for j ≥ 0. Include B_{−1}
as a comparison block. Each block contains a complete residue system
modulo 210 = 2·3·5·7. At most 48 = 1·2·4·6 elements can be prime.
Every term in the preceding block dominates every term in the current
block. Thus the sum over retained primes of B_j is at most 48/210
times the full integer sum on B_{j−1}, even for a partial last block.

If R ≤ 10000 the prime sum is empty. Otherwise take J = floor((R−10001)/210).
The comparison blocks for j = 0,…,J are disjoint and cover
(9790,10000+210J]. Applying integer_reciprocal_tail_le in PrimeTail.lean
with P = 9790 bounds the sum by

    (48/210) [log(9791)/9790 + log(1+1/9790)]
    ≤ (48/210) (37/4 + 1)/9790 = 41/171325.

Here exp(1) > 271/100 by its series through degree five and
exp(1/4) ≥ 5/4, so exp(37/4) > 9791. Use log(1+t) ≤ t for the other term.

Run `python3 research/phase475/check.py` to reproduce receipt.json.
The script checks the residue counts and rational comparisons only.
This estimate bounds the prime sum directly. It cannot replace a bound
on enderTailIntegral 10000 itself. Apply enderPrimeMassLower_le_exact_of_tail
with the new budget, then recheck all downstream numerical inequalities.
No Lean verification of this step or new discriminant cutoff is claimed.
