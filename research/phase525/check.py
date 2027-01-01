"""Recompute the finite certificates from rational data, without Lean."""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import re

root = Path(__file__).resolve().parents[2] / "lean/TenthDiscriminant"
domain = (root / "Phase525Domain.lean").read_text()
arith = (root / "Phase525Arithmetic.lean").read_text()
for i, v in enumerate([28930, 29000]):
    table = domain.split(f"def table{i} : List ℕ := [")[1].split("]")[0]
    widths = [isqrt(402460**2*v - 10**12*j*j) for j in range(-68, 69)]
    assert widths == list(map(int, re.findall(r"\d+", table)))
    slack = 2*v*sum(widths) - 137*10**6 - 508929*v*v
    assert slack > 4000*10**6
    print(v, sum(widths), F(slack, 10**6))
assert 28930**2 <= 837000000 and 29000**2 == 841000000
assert 837000000//4 >= 209000000 and 837000000//112 >= 7470000
assert F(5,209000000) <= F(24,10**9)
logs = (root / 'Phase408UniformColumnGain.lean').read_text().split('def primeLogFloor')[1]
primes = [(int(p), F(int(l),10**6)) for p,l in re.findall(r'\| (\d+) => (\d+)/1000000',logs)[:13]]
assert len(primes) == 13
for name, minimum in [('primeMassNumerator',12519),('horizontalNum',16812)]:
    table = arith.split('def '+name+' ')[1].split('| _ =>')[0]
    actual = [(int(p),int(n)) for p,n in re.findall(r'\| (\d+) => (\d+)',table)]
    expected = []
    for p,l in primes:
        column = sum(F(1,p**i) for i in range(2,7))*F(5,288)-F(24,10**9)
        horizontal = F(10**6,28000004*p*p)-F(2,209000000)
        expected.append((p,int((column if name=='primeMassNumerator' else horizontal)*l*10**9)))
    assert actual == expected
    total = sum(n for _,n in actual)
    assert total >= minimum*1000
    print(name,total)
x = F(205453,10000)
gap = (F(999997,10**6)-F(89,112))*x + F(-593066+9189+22793+104741,100000) + F(693147,4000000)+F(16812+12519+8370+133430,10**6)
assert gap > F(5,100000) and gap < F(18,100000)
print("gap",gap,float(gap))
# Check both extreme S values and a complete set of rounding residues.
assert F(1736,1000)*F(389,100)/F(28000004,1000000)**2 > F(861,100000)
for start in (7470000, 837000000//112, 841000000//112-144):
    for s in range(start, start+145):
        k, m = 25*s//144, 288*s//5
        net = 20*s*s*k - m*k*(k+1)
        assert 1000*net >= 1736*s**3
        assert net > 20*s*s*(s//6)-m*(s//6)*(s//6+1)
