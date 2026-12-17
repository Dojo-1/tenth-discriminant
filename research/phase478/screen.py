"""Conditional scalar screen using the Phase461 scalar_collision_198 envelopes."""
from fractions import Fraction as F
import json

def log_interval(x):
    assert 1 <= x <= 2
    z = (x-1)/(x+1)
    n = 16
    low = 2*sum(z**(2*j+1)/(2*j+1) for j in range(n))
    return low, low + 2*z**(2*n+1)/((2*n+1)*(1-z*z))

def margin(u):
    lower = F(999997,1000000)*u - F(5933,1000) + F(9189+22793+1681+1243,100000) + F(693147,4000000)
    upper = F(89,112)*u - F(10435,10000) - F(2438,100000)
    return lower + F(8075,1000000) - upper

assert F(999997,1000000) > F(89,112)
rows = []
for k in range(195,199):
    lo, hi = [margin(4*(7*a+b)) for a,b in zip(log_interval(F(2)),log_interval(F(k,128)))]
    assert lo <= hi and (hi < 0 if k == 195 else lo > 0)
    rows.append(dict(k=k, lower_nano=int(lo*10**9//1), upper_nano=int(-((-hi*10**9)//1)),
                     R=k**4//4, old_R_guard=k**4//4 >= 384238404))
print(json.dumps(rows,indent=2))
