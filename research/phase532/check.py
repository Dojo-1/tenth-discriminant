"""Run from the repository root with Python 3, assertions enabled."""
import ast
import math
from fractions import Fraction as Q
from pathlib import Path


def functions(path, names):
    # Reuse the exact pure Python kernels without loading optional dependencies.
    tree = ast.parse(Path(path).read_text())
    scope = dict(math=math, Q=Q)
    for node in tree.body:
        if isinstance(node, ast.FunctionDef) and node.name in names:
            exec(compile(ast.Module([node], []), path, "exec"), scope)
    return scope


v = functions("tools/verify_exact.py", {"ellipse", "mul", "powers", "gram"})
h = functions("research/phase531/check.py",
              {"det", "left", "right", "blocks", "transpose", "mul", "project"})
h.update(identity=h["left"](1,0,0,0), zero=h["left"](0,0,0,0))
det = h["det"]


def sub(g, ids):
    return [[g[i][j] for j in ids] for i in ids]


def conditional(g, start):
    last = list(range(start,start+4))
    m = sub(g,[i for i in range(12) if i not in last] + last)
    # Exact successive Schur complements, retaining the third quartet.
    for _ in range(8):
        pivot = m[0][0]
        assert pivot > 0
        m = [[row[j] - Q(row[0]*m[0][j],pivot) for j in range(1,len(m))]
             for row in m[1:]]
    return det(sub(g,last)), m


def examine(g):
    # Balance unequal monomial sizes and account for the exact Jacobian.
    scales = [math.isqrt(10**12 * row[i]) for i,row in enumerate(g)]
    m = [[Q(x, scales[i]*scales[j]) for j,x in enumerate(row)]
         for i,row in enumerate(g)]
    p = h["project"](m)
    x,y,z = [p[i][i] for i in (0,4,8)]
    a,b,c = [[[p[i+r][j+s] for s in range(4)] for r in range(4)]
             for i,j in [(0,4),(4,8),(8,0)]]
    u,w,t = [sum(q*q for q in edge[0]) for edge in (a,b,c)]
    mul = h["mul"]
    loop = mul(mul(a,b),c)[0][0]
    reverse = mul(mul(b,a),c)[0][0]
    root = x*y*z - z*u - x*w - y*t + 2*loop
    assert root > 0 and root**4 == det(p)
    jac = math.prod(scales)**2
    upper = root**4 * jac
    had = math.prod(row[i] for i,row in enumerate(g))
    pair = min(det(sub(g, list(range(i,i+4)))) *
               det(sub(g, [j for j in range(12) if not i <= j < i+4]))
               for i in (0,4,8))
    assert det(g) <= min(upper,pair) and pair <= had
    assert loop != reverse and loop**2 < u*w*t
    ratios = []
    for i in (0,4,8):
        dc, residual = conditional(g,i)
        base = det(sub(g,[j for j in range(12) if not i <= j < i+4]))
        assert base*det(residual) == det(g)
        # Compare residual to the original quartet in its own metric.
        original = sub(g,range(i,i+4))
        aug = [a+b for a,b in zip(original,residual)]
        for j in range(4):
            aug[j] = [Q(x,aug[j][j]) for x in aug[j]]
            for k in range(4):
                if k != j:
                    aug[k] = [x-aug[k][j]*y for x,y in zip(aug[k],aug[j])]
        trace = sum(row[4+j] for j,row in enumerate(aug))
        assert 0 < trace < 4
        ratios.append(base*dc*(trace/4)**4)
    assert det(g) <= min(ratios) < pair < upper < had
    assert 10**5*min(ratios) > pair and 200*min(ratios) < 43*pair
    assert upper > 7500000*pair
    return (float(min(ratios)/pair),float(upper/had),float(upper/pair),loop**2 < u*w*t,loop != reverse)


for D in (7,11,19,43,67,163):
    for radius in (1,2,3):
        points = v["ellipse"](D,radius)
        g = v["gram"](points,6,4,2,D)
        even,odd = [[i for i in range(24) if (i//4+i%4)%2 == parity]
                    for parity in (0,1)]
        assert all(g[i][j] == 0 for i in even for j in odd)
        for ids in (even,odd):
            print(D,radius,ids[0],*examine(sub(g,ids)))
