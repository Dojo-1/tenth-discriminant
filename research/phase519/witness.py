"""Recount the measured peak by subtracting two complete ellipse counts."""
from math import isqrt
D = 874021204
target = 161**4 * D**3
rho = 1 + isqrt(isqrt((target - 1)//400**4))
assert (400*(rho-1))**4 < target <= (400*rho)**4
S = D//112
delta = (21*rho*rho+S-1)//S

def count(limit):
    h = isqrt(limit//D)
    return sum(2*isqrt(limit-D*y*y)+1 for y in range(-h,h+1))

outer = count(rho*rho)
inner = count(rho*rho-delta)
print(rho,S,delta,outer,inner,outer-inner)
assert outer-inner == 1282 and (2*S+171)//172 == 90742
assert 981**2 * 90742 > 34 * 2 * 1282 * 1000**2
