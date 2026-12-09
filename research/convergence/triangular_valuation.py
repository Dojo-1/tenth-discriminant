"""One-layer Frobenius selected-minor floor on the production triangle.
Conditional on inertness; no full external price or determinant certificate.
"""
from fractions import Fraction
from itertools import combinations, permutations
from math import comb, log


def row_count(K, T):
    if T <= 0:
        return 0
    h = (T+K-1)//K
    return h*T-K*h*(h-1)//2


def sum_rows(K, R, p, a, b):
    """Sum row_count(K,R-p*k), grouping by k mod K."""
    result = 0
    for i in range(K):
        start = a+i
        if start > b:
            break
        N = (b-start)//K+1
        f0 = row_count(K, R-p*start)
        result += N*f0
        if N >= 2:
            f1 = row_count(K, R-p*(start+K))
            result += comb(N, 2)*(f1-f0)
        if N >= 3:
            f2 = row_count(K, R-p*(start+2*K))
            result += comb(N, 3)*(f2-2*f1+f0)
    return result


def floor(K, R, J, n, p):
    assert 1 <= J <= R and K < p and row_count(K, R) <= n*J
    end = (R-1)//p
    def deficit(k):
        return row_count(K, R-p*k)-n*max(0, J-p*k)
    if not end or deficit(end) <= 0:
        return 0, None
    # Before J/p the deficit is convex and starts nonpositive;
    # after J/p it is positive through the last nonempty row layer.
    lo, hi = 0, end
    while hi-lo > 1:
        m = (lo+hi)//2
        if deficit(m) > 0:
            hi = m
        else:
            lo = m
    a = hi
    t = min(end, (J-1)//p)
    cols = n*((t-a+1)*J-p*(a+t)*(t-a+1)//2) if a <= t else 0
    ans = sum_rows(K, R, p, a, end)-cols
    assert ans > 0
    return ans, a


def brute(K, R, J, n, p):
    rows = [r//p for s in range((R-1)//K+1) for r in range(R-K*s)]
    cols = [j//p for _ in range(n) for j in range(J)]
    # Match the largest available capacities to the ordered row depths.
    a = sorted(rows, reverse=True)
    b = sorted(cols, reverse=True)[:len(rows)]
    return sum(max(0,x-y) for x,y in zip(a,b))


def main():
    checks = 0
    for K in (2,3,5,7):
        for R in range(1,60):
            for J in range(1,R+1):
                n = (row_count(K,R)+J-1)//J
                for p in (11,13,17):
                    e, _ = floor(K,R,J,n,p)
                    assert e == brute(K,R,J,n,p)
                    assert e == sum(max(0,row_count(K,R-p*k)-n*max(0,J-p*k))
                                    for k in range(1,(R-1)//p+1))
                    checks += 1
    # Exhaustive assignments independently validate the layer-floor identity.
    rows, cols = (0,2,3), (0,1,1,2)
    actual = min(sum(max(0,x-y) for x,y in zip(rows,c))
                 for ids in combinations(range(len(cols)),len(rows))
                 for c in permutations([cols[i] for i in ids]))
    layers = sum(max(0,sum(x>=k for x in rows)-sum(y>=k for y in cols))
                 for k in range(1,max(rows)+1))
    assert actual == layers
    K, R, J, n = 17, 15599999986, 1996799998, 3594221600
    S = R//K
    W = Fraction(R*R*S,3)
    terms = []
    for p in (19,23,29,31,37,41,43,47,53,59,61,67,71,73,79):
        e, a = floor(K,R,J,n,p)
        terms.append(float(Fraction(e,1)/W)*log(p))
        print(f'p={p} exponent={e} first_positive_layer={a}')
    print(f'PASS: {checks} exact small controls; illustrative normalized log-modulus floor {sum(terms):.12f}')
    print('All production primes are conditional h=1 inert inputs, not actual inertness claims.')
    print('No directed log enclosure or complete external lower/upper comparison.')


if __name__ == '__main__':
    main()
