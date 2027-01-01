"""Recompute both inward-rounded endpoint tables and the affine gap."""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import re

source = (Path(__file__).resolve().parents[2] / "lean/TenthDiscriminant/Phase523Domain.lean").read_text()
for i, v in enumerate([29529, 29929]):
    table = source.split(f"def table{i} : List ℕ := [")[1].split("]")[0]
    widths = [isqrt(402500**2*v - 10**12*j*j) for j in range(-69, 70)]
    assert widths == list(map(int, re.findall(r"\d+", table)))
    slack = 2*v*sum(widths) - 139*10**6 - 508929*v*v
    assert slack > 30000*10**6
    print(v, sum(widths), F(slack, 10**6))
assert 29529**2 <= 872000000 and 29929**2 == 173**4
assert 872000000//4 == 218000000 and 872000000//112 >= 7785000
x = F(2058620,100000)
gap = (F(999997,10**6)-F(89,112))*x + F(-593066+9189+22793+1681+1239+104732,100000) + F(693147,4000000)+F(8370+133250,10**6)
assert gap > F(8,1000) and gap < F(843,100000)
print("gap",gap)
