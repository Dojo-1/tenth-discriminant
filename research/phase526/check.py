"""Phase 526: exact integer block enclosure; not a Lean field theorem.

Human insight: radius and discriminant move together, but monotonicity
in each separately gives rigorous rectangular enclosures. Subdivide until
both dimension and upper-count constraints survive. No floating point.
Baseline: ca094b558b7f68e9e56fa2f1e7202ce05e6f672f.
"""
from math import isqrt

Q = 10**6
A = 402460

def radius(d):
    n = A**4 * d**3
    r = isqrt(isqrt(n)) // Q
    return r + (r**4 * Q**4 < n)

def count(r, d):
    return sum((1 if j == 0 else 2) * (2*isqrt(r*r-d*j*j)+1)
               for j in range(isqrt(r*r//d)+1))

def sweep(lo, hi, step):
    slack, ratio = None, 0
    failures = 0
    for l in range(lo, hi, step):
        h = min(l+step-1, hi-1)
        lower = count(radius(l), h)
        upper = count(radius(h), l)
        s = lower - 2*(h//4) - h//112
        slack = s if slack is None else min(slack, s)
        ratio = max(ratio, (upper*10**9+l-1)//l)
        failures += s <= 0
    return slack, ratio, failures

if __name__ == "__main__":
    # Independent BigInt sweep gave (5282, 508990914, 0).
    # Every integer D in this interval is covered, not merely sampled.
    result = sweep(835000000, 841000000, 1000)
    print("minimum dimension slack, upper ratio (1e-9), failures:", result)
    assert result == (5282, 508990914, 0)
    assert result[1] <= 509000000
    # Negative control: coarser blocks lose the dimension certificate.
    coarse = sweep(837000000, 841000000, 10000)
    print("coarse negative control:", coarse)
    assert coarse[2] > 0
    # M <= .509 D, D <= 112 S + 111, S >= floor(835e6/112).
    # Therefore M <= 57.009 S (check the rounding allowance).
    assert 509*111 <= (57009-509*112)*(835000000//112)
    # No new field cutoff: arithmetic, geometric and Lean bridges pending.
