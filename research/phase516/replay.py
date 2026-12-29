"""Independent exact strip and scalar checks for the 873600000 interval."""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import re

source = Path("TenthDiscriminant/Phase516Domain.lean").read_text(encoding="utf-8")
a,b = 29556,173**2
D0 = 873600000
t0 = F(17192,100)
assert t0**4 <= D0
assert a*a <= D0 < (a+1)**2 and b*b == 895745041
totals = []
for k,v in enumerate((a,b)):
    widths = [isqrt(402500**2*v-10**12*y*y) for y in range(-69,70)]
    data = source.split(f"def table{k} : List ℕ := [")[1].split("]")[0]
    assert widths == list(map(int,re.findall(r"\d+",data)))
    totals.append(sum(widths))
    stated = re.findall(r"width " + str(v) + r" i[^\n]*?\) = (\d+)", source)
    assert stated == [str(totals[-1])]*2, (v, stated, totals[-1])
    assert 2*v*sum(widths)-139*10**6 > 508929*v*v + 30000*10**6
# The chord surplus is concave, so both endpoints suffice.
slope = F(totals[1]-totals[0], b-a)
assert 2*slope < 508929
assert F(508929,10**6) > F(57,112)
assert ((t0/112)-F(402501,10**6))*t0**3 > F(111,112)
assert D0//112 >= 7800000 and D0//4 >= 218000000
margin = ((F(999997,10**6)-F(89,112))*F(2058813,100000)-F(593066,100000)
          + F(9189+22793,100000)+F(693147,4000000)+F(8370,10**6)+F(1681+1239,100000)
          + F(104732,100000)+F(124820,10**6))
assert F(402501,42979)*1000 < 9366 and F(9367,14) < 670
assert F(910057,1000000)+F(3862343,28000000)-F(673,10**6) >= F(104732,100000)
assert margin > F(1,100000)
print("873600000 strip sums",totals,"scalar margin",margin)

# Recheck both retained savings at the lower dimension limit.
s0 = 7800000
aspect = F(28000004,10**6)
assert 2*F(s0-1,s0)*F(25026561,10**6)/aspect**2 >= F(63843,10**6)
assert (F(1,64)-F(1,s0))*F(s0-1,s0)*F(1007750212450037,10**12)/aspect**2 >= F(20080,10**6)
def section(b):
    return F(b,b+1)**b/(b+1)
for b0 in range(1,37):
    c = section(b0)
    if b0 <= 12: assert 2*section(2*b0+1)/c <= (1-F(1,128*(4*b0+2)))**128
for k in range(2,37):
    assert section(2*k+1)/section(2*k-1)<=(1-F(100,128*(100*k+26)))**128
gain=2*sum((F(693,1000)+F(1,4*b0+2)+F(1,2*b0+5))*F(999999,10**6)**2+
    sum(F(100,100*k+26)*(F(b0,k)-F(1,10**6))**2 for k in range(b0+1,3*b0+1))
    for b0 in range(1,13))/aspect**2
assert gain>=F(35170,10**6)
assert 63843+35170+1480+24340-13 == 124820
m1=sum(10**12//i for i in range(82,1793))
m2=sum(64*10**12//(i*i) for i in range(82,1793))
assert (m1,m2)==(3090757291619,749561898619)
A,B,C,E=F(s0-1,s0),F(s0-2,s0),F(2*s0-3,s0),F(s0-64,s0)
assert (A*(F(1,64)-F(1,s0))*F(1007750212450037,10**12)+A*B*E*(m1+C*m2/6)/10**12)/aspect**2 >= F(2434,100000)
# Verify every prime certificate against a rational lower bound on log(p).
arith = Path("TenthDiscriminant/Phase515Arithmetic.lean").read_text(encoding="utf-8")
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
assert 2*section(12)<=F(5,84)
assert F(35,10)*(1-F(1,s0**2))/(3*aspect**2)>=F(1480,10**6)
for x,k,lower,upper in [(F(84,5),4,F(2821,1000),F(2822,1000)),(F(27000,12096),1,F(802,1000),F(804,1000)),(F(64000,20412),1,F(1139,1000),F(1144,1000)),(F(D0),29,F(2058813,100000),F(205882,10000)),
                        (F(10**6,402501),1,F(910057,1000000),F(91006,100000))]:
    lo,hi = log_bounds(x,k)
    assert lower < lo <= hi < upper
assert F(999997,10**6)*F(13863,10000)+F(329107,10**5)+F(134281,3000000)*aspect < F(593066,100000)
u = F(402501,10**6)
assert F(3141593,10**6)*u*u + 2*u/t0 + 2*u/t0**3 + 1/t0**4 < F(517,1000)
assert 517*(112*s0+111) <= 58000*s0
assert F(5,218000000) <= F(23,10**9)
print("Log brackets, ellipse upper bound and arithmetic rounding passed")
for p in column:
    k = p.bit_length()-1
    ell = k*log_lower(F(2)) + log_lower(F(p,2**k))
    layers = sum(F(1,p**i) for i in range(2,7))
    assert F(column[p],10**9) <= ell*(layers/58-F(23,10**9))
    assert F(horizontal[p],10**9) <= ell*(1/(aspect*p*p)-F(2,218000000))
assert sum(column.values()) >= 12390000 and sum(horizontal.values()) >= 16810000
print("Column and horizontal numerators",sum(column.values()),sum(horizontal.values()))
# Sample both sides of each square boundary and verify the 139 retained rows.
def check(d):
    r,s = d//4,d//112
    z = 40250**4*d**3
    rho = isqrt(isqrt(z//10**20))
    rho += int(rho**4*10**20 < z)
    assert (rho-1)**4*10**20 < z <= rho**4*10**20
    y = isqrt(rho*rho//d)
    card = sum(2*isqrt(rho*rho-d*j*j)+1 for j in range(-y,y+1))
    assert card <= 58*s and 2*r+s < card and 64*rho <= 17*s and 28*s <= r and 10**6*r <= 28000004*s
    retained = sum(2*isqrt(rho*rho-d*j*j)+1 for j in range(-69,70))
    assert 2*r+s+30000 < retained <= card
    return y,retained-2*r-s
samples = {v*v+k for v in range(a,b+1) for k in (-1,0,1) if D0 <= v*v+k < b*b}
samples.update((D0,D0+1,b*b-1))
values = [check(d) for d in samples]
assert {y for y,_ in values} == {69}
print("Boundary samples",len(values),"minimum sampled 139-row surplus",min(n for _,n in values))

# Recheck the concentration budget on the same ellipse as the determinant.
for d in sorted(samples):
    S = d//112
    z = 40250**4*d**3
    r = isqrt(isqrt(z//10**20))
    r += int(r**4*10**20 < z)
    assert 1000*r*r <= 18*(2*S+1)**2
    L = d.bit_length()
    delta = (r*r*L+S-1)//S
    assert S*delta >= r*r*L and d < 2**L
assert 1-F(18,1000)-F(1,1000) == F(981,1000)
print("Derivative ratio and shell thickness checks passed")
