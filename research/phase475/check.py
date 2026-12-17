"""Exact arithmetic checks for the Phase 475 paper bound."""
from fractions import Fraction as F
from math import gcd, factorial
import json

P, width = 10000, 210
start = P - width
counts = [sum(gcd(i+j, width) == 1 for j in range(1, width+1))
          for i in range(width)]
assert set(counts) == {48}
assert sum(F(1, factorial(k)) for k in range(6)) > F(271, 100)
assert F(271, 100)**9 * F(5, 4) > start + 1
upper = F(counts[0], width) * (F(37, 4) + 1) / start
assert upper < F(24, 100000)
print(json.dumps(dict(width=width, offsets_checked=len(counts),
                      eligible=counts[0], start=start, upper=str(upper),
                      target="24/100000"), indent=2))
