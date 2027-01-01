"""Research-only analytic certificate, based on Phase 528.

Let v=sqrt(D), 28924 <= v <= 29000, and assume rho <= .402461*v^(3/2).
For integer j, |j| >= 69 is impossible by the support check below.
For each remaining row, the number of integer x is at most
2*v*sqrt(a*a*v-j*j)+1 whenever that row is nonempty.
For u>0, sqrt(z) <= (z+u*u)/(2*u), by completing the square.
Our u values are scaled by Q. The resulting bound on M/D is
a quadratic in 1/v with positive quadratic coefficient 137.
Convexity reduces its maximum to two endpoints.
No floating point is used in the certificate. No new field theorem.
"""
from fractions import Fraction as F
from math import isqrt

A, Q = 402461, 10**6
lo, hi, mid = 28924, 29000, 28962
js = range(-68, 69)
assert A*A*hi < 69**2*Q**2
assert A*A*lo > 68**2*Q**2
u = [isqrt(A*A*mid-Q*Q*j*j)+1 for j in js]

def envelope(v):
    t = sum(F(A*A*v-Q*Q*j*j+w*w,2*w)
            for j,w in zip(js,u))
    return 2*t/(Q*v)+F(137,v*v)

for v in (lo,hi):
    b = envelope(v)
    assert b < F(509,1000)
    print(v, "upper ratio in billionths:", -(-b.numerator*10**9//b.denominator))

# Negative control: the same certificate cannot establish .5089.
assert envelope(lo) > F(5089,10000)
# Cover the proposed discriminant interval.
assert lo**2 <= 836640000 and 841000000 <= hi**2
# Transfer to S=floor(D/112), retaining the integer remainder.
assert 509*111 <= (57009-509*112)*(836640000//112)
