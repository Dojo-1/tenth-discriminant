"""Run with python3 research/phase517/replay.py from the repository root."""
from math import isqrt
from fractions import Fraction

def points(d, square):
    if square < 0:
        return 0
    Y = isqrt(square // d)
    return sum(2 * isqrt(square - d*y*y) + 1 for y in range(-Y, Y+1))

def check(d):
    s = d // 112
    m = s - 1
    r = m + 2*s
    z = 402500**4 * d**3
    rho = isqrt(isqrt(z // 10**24))
    rho += int(rho**4 * 10**24 < z)
    assert (rho-1)**4 * 10**24 < z <= rho**4 * 10**24
    L = d.bit_length()
    delta = (rho*rho*L + s-1)//s
    # log D < L since D < 2^L and log 2 < 1.
    assert d < 2**L and s*delta >= rho*rho*L
    assert 64*rho <= 17*s and r-m == 2*s
    assert 1000*rho**2 <= 18*(r-m+1)**2
    excluded = points(d, rho*rho-delta)
    H = points(d, rho*rho)-excluded
    assert excluded <= d and H > 0
    # At minimum degree gap, select every 172nd row over 2S degrees.
    N = (2*s+171)//172
    assert r+(N-1)*172 < r+2*s <= r+N*172
    return H, N, Fraction(981,1000)**2*N/(2*H)-1

if __name__ == "__main__":
    lo, hi = 873600000, 173**4
    samples = {v*v+k for v in range(isqrt(lo),173**2+1)
               for k in (-1,0,1) if lo <= v*v+k < hi} | {lo,lo+1,hi-1}
    rows = [(d,*check(d)) for d in sorted(samples)]
    print("sample count",len(rows))
    print("lower endpoint",rows[0])
    print("largest shell",max(rows,key=lambda a:a[1]))
    print("least conditional mean bound",min(rows,key=lambda a:a[3]))
    assert check(873600265)[:2] == (1812,90698)
    print("full scan witness",check(873600265))
