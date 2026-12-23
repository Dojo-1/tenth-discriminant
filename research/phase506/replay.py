"""Independent exact strip and scalar checks for the 183^4 interval."""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import re

source = Path("TenthDiscriminant/Phase506Domain.lean").read_text(encoding="utf-8")
a,b = 183**2,188**2
assert a*a == 1121513121 and b*b == 1249198336
totals = []
for k,v in enumerate((a,b)):
    widths = [isqrt(404100**2*v-10**12*y*y) for y in range(-73,74)]
    data = source.split(f"def table{k} : List ℕ := [")[1].split("]")[0]
    assert widths == list(map(int,re.findall(r"\d+",data)))
    totals.append(sum(widths))
    assert 2*v*sum(widths)-147*10**6 > 508929*v*v + 600000*10**6
# The difference from the target quadratic is concave in sqrt(D).
assert 2*(totals[1]-totals[0]) < 508929*(b-a)
assert F(508929,10**6) > F(57,112)
assert (F(183,112)-F(404101,10**6))*183**3 > F(111,112)
assert a*a//112 >= 10000000 and a*a//4 >= 280000000
margin = ((F(999997,10**6)-F(89,112))*F(208379,10000)-F(5931,1000)
          + F(9189+22793,100000)+F(693147,4000000)+F(8370,10**6)+F(1681+1191,100000)
          + F(10434,10000)+F(83843,10**6))
assert F(404101,45749)*1000 < 8834 and F(8835,14) < 632
assert F(90600,100000)+F(386640,2800000)-F(635,10**6) >= F(10434,10000)
assert margin > F(5,1000)
print("183^4 strip sums",totals,"scalar margin",margin)

# Recheck both retained savings at the lower dimension limit.
s0 = 10**7
aspect = F(28000004,10**6)
assert 2*F(s0-1,s0)*F(25026561,10**6)/aspect**2 >= F(63843,10**6)
assert (F(1,64)-F(1,s0))*F(s0-1,s0)*F(1007750212450037,10**12)/aspect**2 >= F(2,100)
# Verify every prime certificate against a rational lower bound on log(p).
arith = Path("TenthDiscriminant/Phase506Arithmetic.lean").read_text(encoding="utf-8")
def numerators(name):
    table = arith.split("def " + name + " (")[1].split("| _ =>")[0]
    return {int(p): int(n) for p,n in re.findall(r"\| (\d+) => (\d+)", table)}
column = numerators("primeMassNumerator")
horizontal = numerators("horizontalNum")
assert set(column) == set(horizontal) == {2,3,5,7,11,13,17,19,23,29,31,37,41}
def log_lower(x):
    z = (x-1)/(x+1)
    assert 0 <= z < 1
    return 2*sum(z**i/i for i in range(1,33,2))
for p in column:
    k = p.bit_length()-1
    ell = k*log_lower(F(2)) + log_lower(F(p,2**k))
    layers = sum(F(1,p**i) for i in range(2,7))
    assert F(column[p],10**9) <= ell*(layers/60-F(18,10**9))
    assert F(horizontal[p],10**9) <= ell*(1/(aspect*p*p)-F(2,280000000))
assert sum(column.values()) >= 11910000 and sum(horizontal.values()) >= 16810000
print("Column and horizontal numerators",sum(column.values()),sum(horizontal.values()))
# Sample both sides of each square boundary and verify the 147 retained rows.
def check(d):
    r,s = d//4,d//112
    z = 4041**4*d**3
    rho = isqrt(isqrt(z//10**16))
    rho += int(rho**4*10**16 < z)
    assert (rho-1)**4*10**16 < z <= rho**4*10**16
    y = isqrt(rho*rho//d)
    card = sum(2*isqrt(rho*rho-d*j*j)+1 for j in range(-y,y+1))
    assert card <= 60*s and 2*r+s < card and rho <= s and 28*s <= r and 10**6*r <= 28000004*s
    retained = sum(2*isqrt(rho*rho-d*j*j)+1 for j in range(-73,74))
    assert 2*r+s+600000 < retained <= card
    return y,retained-2*r-s
samples = {v*v+k for v in range(a,b+1) for k in (-1,0,1) if a*a <= v*v+k < b*b}
values = [check(d) for d in samples]
assert {y for y,_ in values} == {73,74,75}
print("Boundary samples",len(values),"minimum sampled 147-row surplus",min(n for _,n in values))
