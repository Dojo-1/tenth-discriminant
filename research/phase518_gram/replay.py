"""Exact coordinate check. Run with python3 research/phase518_gram/replay.py."""
from fractions import Fraction
from math import perm

def multiply(z, w):
    a,b = z
    c,d = w
    return a*c-b*d, a*d+b*c

def coordinates(z, r, h):
    # Differentiate first, then evaluate by repeated Gaussian multiplication.
    value = (perm(r,h),0)
    for _ in range(r-h):
        value = multiply(value,z)
    return value

def dot(a,b):
    return sum(x*y for x,y in zip(a,b,strict=True))

def run(m):
    points = [(0,0), (3,4), (-4,3), (0,-5), (1,1)]
    shell = {1,2,3}
    rows, totals, shares = [], [], []
    for r in range(m,m+16):
        row = []
        total = mass = 0
        for h in range(m,-1,-1):
            for i,(x,y) in enumerate(points):
                row.extend(coordinates((x,y),r,h))
                scalar = perm(r,h)**2 * (x*x+y*y)**(r-h)
                total += scalar
                if h == m and i in shell:
                    mass += scalar
        selected = [row[2*i+b] for i in sorted(shell) for b in (0,1)]
        assert dot(row,row) == total > 0
        assert dot(selected,selected) == mass
        rows.append(row)
        totals.append(total)
        shares.append(Fraction(mass,total))
    # Square each normalized correlation before dividing to stay rational.
    n = len(rows)
    off = sum(Fraction(dot(a,b)**2,totals[i]*totals[j])
              for i,a in enumerate(rows) for j,b in enumerate(rows) if i != j)
    assert (n*min(shares))**2 <= 2*len(shell)*(n+off)
    return n

if __name__ == "__main__":
    print(sum(run(m) for m in (0,1,2,5,8)), "exact rows verified")
