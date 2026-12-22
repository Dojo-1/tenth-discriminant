"""Independent exact strip and scalar checks for the 191^4 interval."""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import re

source = Path("TenthDiscriminant/Phase503Domain.lean").read_text(encoding="utf-8")
a,b = 191**2,192**2
assert a*a == 1330863361 and b*b == 1358954496
totals = []
for k,v in enumerate((a,b)):
    widths = [isqrt(403000**2*v-10**12*y*y) for y in range(-76,77)]
    data = source.split(f"def table{k} : List ℕ := [")[1].split("]")[0]
    assert widths == list(map(int,re.findall(r"\d+",data)))
    totals.append(sum(widths))
    assert 2*v*sum(widths)-153*10**6 > 508929*v*v
# The difference from the target quadratic is concave in sqrt(D).
assert 2*(totals[1]-totals[0]) < 508929*(b-a)
assert F(508929,10**6) > F(57,112)
assert (F(191,112)-F(403001,10**6))*191**3 > F(111,112)
assert a*a//112 >= 10000000 and a*a//4 >= 330000000
margin = ((F(999997,10**6)-F(89,112))*F(21009,1000)-F(5931,1000)
          + F(9189+22793,100000)+F(693147,4000000)+F(8370,10**6)
          + F(1045,1000)+F(83843,10**6))
assert margin > F(13,1000)
print("191^4 strip sums",totals,"scalar margin",margin)

# Recheck both retained savings at the lower dimension limit.
s0 = 10**7
aspect = F(28000004,10**6)
assert 2*F(s0-1,s0)*F(25026561,10**6)/aspect**2 >= F(63843,10**6)
assert (F(1,64)-F(1,s0))*F(s0-1,s0)*F(1007750212450037,10**12)/aspect**2 >= F(2,100)
# Sample both sides of each square boundary and the appearance of y = ±77.
def check(d):
    r,s = d//4,d//112
    z = 403**4*d**3
    rho = isqrt(isqrt(z//10**12))
    rho += int(rho**4*10**12 < z)
    assert (rho-1)**4*10**12 < z <= rho**4*10**12
    y = isqrt(rho*rho//d)
    card = sum(2*isqrt(rho*rho-d*j*j)+1 for j in range(-y,y+1))
    assert 2*r+s < card and rho <= s and 28*s <= r and 10**6*r <= 28000004*s
    return y,card-2*r-s
samples = {v*v+k for v in range(a,b+1) for k in (-1,0,1) if a*a <= v*v+k < b*b}
lo,hi = a*a,b*b-1
while lo+1 < hi:
    mid = (lo+hi)//2
    if check(mid)[0] >= 77:
        hi = mid
    else:
        lo = mid
samples.update((lo,hi))
values = [check(d) for d in samples]
assert {y for y,_ in values} == {76,77}
print("Boundary samples",len(values),"minimum sampled surplus",min(n for _,n in values))
