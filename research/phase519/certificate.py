"""Uniform shell bound. Python 3.8+, exact integers only."""
from math import isqrt

lo, hi = 873600000, 173**4 - 1
# rho = ceil((161/400) D^(3/4)). First bound the unrounded square / D.
assert 4788**2 * 400**4 <= 161**4 * lo
assert 161**4 * hi <= 4849**2 * 400**4
assert 4849 * hi < 2100000**2
assert 2 * 2100000 + 1 <= lo
# S >= (D-111)/112. T dominates 21 rho^2/S throughout.
T = 11407202
assert 21 * 4850 * 112 * lo <= T * (lo - 111)
assert T < lo and 69**2 < 4787 and 4850 < 70**2
assert 139 * (2 * 2100000 + 1) <= lo

def width(u):
    b = (4787-u*u)*lo
    w = 1 + isqrt((T*T-1)//(4*b))
    assert 4*b*(w-1)**2 < T*T <= 4*b*w*w
    return w

H = sum((2 if u == 0 else 4)*width(u) for u in range(70))
N = (2*(lo//112)+171)//172
print(T,H,N,981**2*N//(2*H*1000**2)-1)
assert H == 1374 and N == 90698
assert 981**2 * N > 31 * 2 * H * 1000**2
# Negative control: these constants alone cannot force a strict 31.
assert 981**2 * N < 32 * 2 * H * 1000**2
