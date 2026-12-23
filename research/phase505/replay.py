"""Independent exact strip and scalar checks for the 188^4 interval."""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import re

source = Path("TenthDiscriminant/Phase505Domain.lean").read_text(encoding="utf-8")
a,b = 188**2,190**2
assert a*a == 1249198336 and b*b == 1303210000
totals = []
for k,v in enumerate((a,b)):
    widths = [isqrt(403000**2*v-10**12*y*y) for y in range(-75,76)]
    data = source.split(f"def table{k} : List ℕ := [")[1].split("]")[0]
    assert widths == list(map(int,re.findall(r"\d+",data)))
    totals.append(sum(widths))
    assert 2*v*sum(widths)-151*10**6 > 508929*v*v + 405000*10**6
# The difference from the target quadratic is concave in sqrt(D).
assert 2*(totals[1]-totals[0]) < 508929*(b-a)
assert F(508929,10**6) > F(57,112)
assert (F(188,112)-F(403001,10**6))*188**3 > F(111,112)
assert a*a//112 >= 10000000 and a*a//4 >= 312000000
margin = ((F(999997,10**6)-F(89,112))*F(209457,10000)-F(5931,1000)
          + F(9189+22793,100000)+F(693147,4000000)+F(8370,10**6)
          + F(10461,10000)+F(83843,10**6))
assert F(403001,46999)*1000 < 8575 and F(8576,14) < 613
assert F(90880,100000)+F(386360,2800000)-F(616,10**6) >= F(10461,10000)
assert margin > F(17,10000)
print("188^4 strip sums",totals,"scalar margin",margin)

# Recheck both retained savings at the lower dimension limit.
s0 = 10**7
aspect = F(28000004,10**6)
assert 2*F(s0-1,s0)*F(25026561,10**6)/aspect**2 >= F(63843,10**6)
assert (F(1,64)-F(1,s0))*F(s0-1,s0)*F(1007750212450037,10**12)/aspect**2 >= F(2,100)
# Sample both sides of each square boundary and verify the 151 retained rows.
def check(d):
    r,s = d//4,d//112
    z = 403**4*d**3
    rho = isqrt(isqrt(z//10**12))
    rho += int(rho**4*10**12 < z)
    assert (rho-1)**4*10**12 < z <= rho**4*10**12
    y = isqrt(rho*rho//d)
    card = sum(2*isqrt(rho*rho-d*j*j)+1 for j in range(-y,y+1))
    assert 2*r+s < card and rho <= s and 28*s <= r and 10**6*r <= 28000004*s
    retained = sum(2*isqrt(rho*rho-d*j*j)+1 for j in range(-75,76))
    assert 2*r+s+405000 < retained <= card
    return y,retained-2*r-s
samples = {v*v+k for v in range(a,b+1) for k in (-1,0,1) if a*a <= v*v+k < b*b}
values = [check(d) for d in samples]
assert {y for y,_ in values} == {75,76}
print("Boundary samples",len(values),"minimum sampled 151-row surplus",min(n for _,n in values))
