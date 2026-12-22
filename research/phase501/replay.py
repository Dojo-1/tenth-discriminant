"""Independent exact strip and scalar checks for the 193^4 interval."""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import re

source = Path("TenthDiscriminant/Phase501Domain.lean").read_text()
a,b = 193**2,37616
assert a*a == 1387488001 and b*b == 1414963456
totals = []
for k,v in enumerate((a,b)):
    widths = [isqrt(403000**2*v-10**12*y*y) for y in range(-77,78)]
    data = source.split(f"def table{k} : List ℕ := [")[1].split("]")[0]
    assert widths == list(map(int,re.findall(r"\d+",data)))
    totals.append(sum(widths))
    assert 2*v*sum(widths)-155*10**6 > 508929*v*v
# The difference from the target quadratic is concave in sqrt(D).
assert 2*(totals[1]-totals[0]) < 508929*(b-a)
assert F(508929,10**6) > F(57,112)
assert (F(15*193,112)-64*F(403001,10**6))*193**3 > F(15*111,112)
assert a*a//112 >= 12000000 and a*a//4 >= 340000000
margin = ((F(999997,10**6)-F(89,112))*F(2105,100)-F(5931,1000)
          + F(9189+22793,100000)+F(693147,4000000)+F(8370,10**6)
          + F(1045,1000)+F(89292,10**6))
assert margin > F(27,1000)
print("193^4 strip sums",totals,"scalar margin",margin)
