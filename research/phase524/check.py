"""Recompute the finite certificates from rational data, without Lean."""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import re

root = Path(__file__).resolve().parents[2] / "lean/TenthDiscriminant"
domain = (root / "Phase524Domain.lean").read_text()
arith = (root / "Phase524Arithmetic.lean").read_text()
for i, v in enumerate([29000, 29530]):
    table = domain.split(f"def table{i} : List ℕ := [")[1].split("]")[0]
    widths = [isqrt(402740**2*v - 10**12*j*j) for j in range(-68, 69)]
    assert widths == list(map(int, re.findall(r"\d+", table)))
    slack = 2*v*sum(widths) - 137*10**6 - 508929*v*v
    assert slack > 30000*10**6
    print(v, sum(widths), F(slack, 10**6))
assert 29000**2 == 841000000 and 29530**2 >= 872000000
assert 841000000//4 >= 210000000 and 841000000//112 >= 7500000
assert F(5,210000000) <= F(24,10**9)
logs = (root / 'Phase408UniformColumnGain.lean').read_text().split('def primeLogFloor')[1]
primes = [(int(p), F(int(l),10**6)) for p,l in re.findall(r'\| (\d+) => (\d+)/1000000',logs)[:13]]
assert len(primes) == 13
for name, minimum in [('primeMassNumerator',12432),('horizontalNum',16812)]:
    table = arith.split('def '+name+' ')[1].split('| _ =>')[0]
    actual = [(int(p),int(n)) for p,n in re.findall(r'\| (\d+) => (\d+)',table)]
    expected = []
    for p,l in primes:
        column = sum(F(1,p**i) for i in range(2,7))/58-F(24,10**9)
        horizontal = F(10**6,28000004*p*p)-F(2,210000000)
        expected.append((p,int((column if name=='primeMassNumerator' else horizontal)*l*10**9)))
    assert actual == expected
    total = sum(n for _,n in actual)
    assert total >= minimum*1000
    print(name,total)
x = F(2055,100)
gap = (F(999997,10**6)-F(89,112))*x + F(-593066+9189+22793+104674,100000) + F(693147,4000000)+F(16812+12432+8370+133250,10**6)
assert gap > F(7,100000) and gap < F(843,100000)
print("gap",gap,float(gap))
