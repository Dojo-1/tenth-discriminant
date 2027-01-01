"""Exact controls for Phase 531. Run with Python 3."""
from fractions import Fraction as Q


def transpose(a):
    return list(map(list, zip(*a)))


def mul(a, b):
    return [[sum(x*y for x,y in zip(r,c)) for c in transpose(b)] for r in a]


def left(a,b,c,d):
    return [[a,-b,-c,-d],[b,a,-d,c],[c,d,a,-b],[d,-c,b,a]]


def blocks(rows):
    return [sum(r, []) for row in rows for r in zip(*row)]


def det(a):
    # Positive pivots also certify positive definiteness on symmetric inputs.
    a = [list(map(Q,r)) for r in a]
    out = 1
    for i,r in enumerate(a):
        assert r[i] > 0
        out *= r[i]
        for j in range(i+1,len(a)):
            t = a[j][i]/r[i]
            a[j] = [x-t*y for x,y in zip(a[j],r)]
    return out


def right(u):
    # Column j is e_j times u.
    return transpose([[sum(x*y for x,y in zip(r,u)) for r in left(*e)]
                      for e in identity])


def project(g):
    orbit = []
    for u in identity:
        h = right(u)
        f = blocks([[h if i==j else zero for j in range(3)] for i in range(3)])
        orbit.append(mul(transpose(f),mul(g,f)))
    return [[Q(sum(v),4) for v in zip(*rows)] for rows in zip(*orbit)]


identity = left(1,0,0,0)
zero = left(0,0,0,0)
i,j,k = map(lambda e:left(*e),identity[1:])
d = left(3,0,0,0)
assert mul(i,j) == k and mul(j,i) == transpose(k)
for a,b,volume in [(i,j,16),(j,i,20)]:
    g = blocks([[d,a,transpose(k)],[transpose(a),d,b],[k,transpose(b),d]])
    assert project(g) == g
    for p,q in [(0,1),(1,2),(2,0)]:
        ids = [4*t+s for t in (p,q) for s in range(4)]
        assert det([[g[x][y] for y in ids] for x in ids]) == 8**4
    assert det(g) == volume**4
    f = blocks([[identity,zero,zero],[zero,i,zero],[zero,zero,j]])
    moved = mul(transpose(f),mul(g,f))
    assert moved != g and project(moved) == moved and det(moved) == det(g)
    g[0][0] += 1
    assert det(g) < det(project(g))
    print(3**4,8**4,volume**4,det(g),det(project(g)))
