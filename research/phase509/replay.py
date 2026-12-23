"""Independent exact strip and scalar checks for the 179^4 interval."""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import re

source = Path("TenthDiscriminant/Phase509Domain.lean").read_text(encoding="utf-8")
a,b = 179**2,180**2
assert a*a == 1026625681 and b*b == 1049760000
totals = []
for k,v in enumerate((a,b)):
    widths = [isqrt(402600**2*v-10**12*y*y) for y in range(-72,73)]
    data = source.split(f"def table{k} : List ℕ := [")[1].split("]")[0]
    assert widths == list(map(int,re.findall(r"\d+",data)))
    totals.append(sum(widths))
    stated = re.findall(r"width " + str(v) + r" i[^\n]*?\) = (\d+)", source)
    assert stated == [str(totals[-1])]*2, (v, stated, totals[-1])
    assert 2*v*sum(widths)-145*10**6 > 508929*v*v + 40000*10**6
# In v=sqrt(D) the surplus is convex here. Its left derivative is positive.
slope = F(totals[1]-totals[0], b-a)
assert 2*slope > 508929
assert 2*totals[0]+2*a*slope-2*508929*a > 0
assert F(508929,10**6) > F(57,112)
assert (F(179,112)-F(402601,10**6))*179**3 > F(111,112)
assert a*a//112 >= 9000000 and a*a//4 >= 256000000
margin = ((F(999997,10**6)-F(89,112))*F(207495,10000)-F(593066,100000)
          + F(9189+22793,100000)+F(693147,4000000)+F(8370,10**6)+F(1681+1239,100000)
          + F(104709,100000)+F(92003,10**6))
assert F(402601,44749)*1000 < 8997 and F(8998,14) < 643
assert F(90980,100000)+F(386260,2800000)-F(646,10**6) >= F(104709,100000)
assert margin > F(1,10000)
print("179^4 strip sums",totals,"scalar margin",margin)

# Recheck both retained savings at the lower dimension limit.
s0 = 9000000
aspect = F(28000004,10**6)
assert 2*F(s0-1,s0)*F(25026561,10**6)/aspect**2 >= F(63843,10**6)
assert (F(1,64)-F(1,s0))*F(s0-1,s0)*F(1007750212450037,10**12)/aspect**2 >= F(20080,10**6)
def section(b):
    return F(b,b+1)**b/(b+1)
for b0 in range(1,13):
    assert section(2*b0) <= F(16,27)*section(b0)
assert F(693147,10**6)-F(5,27)>F(1,2)
assert 12*F(499999,10**6)**2/aspect**2 >= F(3820,10**6)
assert 63843+3820+24340 == 92003
m1=sum(10**12//i for i in range(82,1793))
m2=sum(64*10**12//(i*i) for i in range(82,1793))
assert (m1,m2)==(3090757291619,749561898619)
A,B,C,E=F(s0-1,s0),F(s0-2,s0),F(2*s0-3,s0),F(s0-64,s0)
assert (A*(F(1,64)-F(1,s0))*F(1007750212450037,10**12)+A*B*E*(m1+C*m2/6)/10**12)/aspect**2 >= F(2434,100000)
# Verify every prime certificate against a rational lower bound on log(p).
arith = Path("TenthDiscriminant/Phase509Arithmetic.lean").read_text(encoding="utf-8")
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
# The scalar margin is small, so check both log brackets by exact series.
def log_bounds(x, k):
    y = x / 2**k
    assert 1 <= y <= 2
    lo = k*log_lower(F(2)) + log_lower(y)
    return lo, lo + (k+1)*F(2,33*3**33)*F(9,8)
for x,k,lower,upper in [(F(a*a),29,F(207495,10000),F(207510,10000)),
                        (F(10**6,402601),1,F(90980,100000),F(90990,100000))]:
    lo,hi = log_bounds(x,k)
    assert lower < lo <= hi < upper
assert F(999997,10**6)*F(13863,10000)+F(329107,10**5)+F(134281,3000000)*aspect < F(593066,100000)
u = F(402601,10**6)
assert F(3141593,10**6)*u*u + 2*u/179 + 2*u/179**3 + F(1,179**4) < F(517,1000)
assert 517*(112*s0+111) <= 58000*s0
assert F(5,256000000) < F(20,10**9)
print("Log brackets, ellipse upper bound and arithmetic rounding passed")
for p in column:
    k = p.bit_length()-1
    ell = k*log_lower(F(2)) + log_lower(F(p,2**k))
    layers = sum(F(1,p**i) for i in range(2,7))
    assert F(column[p],10**9) <= ell*(layers/58-F(20,10**9))
    assert F(horizontal[p],10**9) <= ell*(1/(aspect*p*p)-F(2,256000000))
assert sum(column.values()) >= 12390000 and sum(horizontal.values()) >= 16810000
print("Column and horizontal numerators",sum(column.values()),sum(horizontal.values()))
# Sample both sides of each square boundary and verify the 145 retained rows.
def check(d):
    r,s = d//4,d//112
    z = 40260**4*d**3
    rho = isqrt(isqrt(z//10**20))
    rho += int(rho**4*10**20 < z)
    assert (rho-1)**4*10**20 < z <= rho**4*10**20
    y = isqrt(rho*rho//d)
    card = sum(2*isqrt(rho*rho-d*j*j)+1 for j in range(-y,y+1))
    assert card <= 58*s and 2*r+s < card and 64*rho <= 17*s and 28*s <= r and 10**6*r <= 28000004*s
    retained = sum(2*isqrt(rho*rho-d*j*j)+1 for j in range(-72,73))
    assert 2*r+s+40000 < retained <= card
    return y,retained-2*r-s
samples = {v*v+k for v in range(a,b+1) for k in (-1,0,1) if a*a <= v*v+k < b*b}
values = [check(d) for d in samples]
assert {y for y,_ in values} == {72}
print("Boundary samples",len(values),"minimum sampled 145-row surplus",min(n for _,n in values))
