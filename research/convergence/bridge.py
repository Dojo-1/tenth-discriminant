"""Finite, exact same-inventory comparison; not a uniform discriminant proof."""
from itertools import combinations, permutations
from math import comb, factorial, prod

D = 19
ZERO, ONE = (0, 0), (1, 0)
NODES = ((1, 0), (-1, 0), (0, 1), (0, -1))
SLOTS = tuple((z, j) for z in NODES for j in range(3))
RECT = tuple((r, s) for r in range(4) for s in range(2))
TRI = tuple((r, s) for r, s in RECT if r + 2*s < 4)


def add(x, y): return x[0]+y[0], x[1]+y[1]
def sub(x, y): return x[0]-y[0], x[1]-y[1]
def scale(k, x): return k*x[0], k*x[1]
def conj(x): return x[0], -x[1]
def mul(x, y): return x[0]*y[0]-D*x[1]*y[1], x[0]*y[1]+x[1]*y[0]
def norm(x): return x[0]**2+D*x[1]**2

def power(x, n):
    a = ONE
    for _ in range(n): a = mul(a, x)
    return a


def exact_div(x, y):
    a, b = mul(x, conj(y))
    n = norm(y)
    assert n and a % n == b % n == 0
    return a//n, b//n


def det(a):
    """Fraction-free Bareiss in Z[sqrt(-D)], exact pivot divisions."""
    a = [list(row) for row in a]
    n = len(a)
    previous, sign = ONE, 1
    for k in range(n-1):
        pivot = next((i for i in range(k, n) if a[i][k] != ZERO), None)
        if pivot is None: return ZERO
        if pivot != k:
            a[k], a[pivot] = a[pivot], a[k]
            sign = -sign
        for i in range(k+1, n):
            for j in range(k+1, n):
                a[i][j] = exact_div(sub(mul(a[k][k], a[i][j]), mul(a[i][k], a[k][j])), previous)
            a[i][k] = ZERO
        previous = a[k][k]
    return scale(sign, a[-1][-1]) if n else ONE


def det_leibniz(a):
    """Independent, slow oracle for one pivot minor in each experiment."""
    n = len(a)
    total = ZERO
    for p in permutations(range(n)):
        term = ONE
        for i,j in enumerate(p):
            term = mul(term, a[i][j])
            if term == ZERO: break
        parity = sum(p[i] > p[j] for i in range(n) for j in range(i+1,n)) % 2
        total = add(total, scale(1-2*parity, term))
    return total


def jet(r, s, z, j, ordinary):
    if j > r: return ZERO
    k = comb(r, j) * (factorial(j) if ordinary else 1)
    return scale(k, mul(power(z, r-j), power(conj(z), s)))


def matrix(rows, slots, ordinary):
    return [[jet(r, s, z, j, ordinary) for z, j in slots] for r, s in rows]


def to_max(x): return x[0]-x[1], 2*x[1]
def divisible(x, p): return all(v % p == 0 for v in to_max(x))


def rank_mod(a, p):
    """Return rank and pivot columns over the quadratic field mod inert odd p."""
    assert p > 2 and pow((-D) % p, (p-1)//2, p) == p-1
    mod = lambda x: (x[0] % p, x[1] % p)
    a = [[mod(x) for x in row] for row in a]
    rank, pivots = 0, []
    for j in range(len(a[0])):
        k = next((i for i in range(rank, len(a)) if a[i][j] != ZERO), None)
        if k is None: continue
        a[k], a[rank] = a[rank], a[k]
        v = a[rank][j]
        inv = mod(scale(pow(norm(v) % p, -1, p), conj(v)))
        a[rank] = [mod(mul(inv, x)) for x in a[rank]]
        for i in range(rank+1, len(a)):
            v = a[i][j]
            a[i] = [mod(sub(x, mul(v, y))) for x, y in zip(a[i], a[rank])]
        pivots.append(j)
        rank += 1
        if rank == len(a): break
    return rank, tuple(pivots)


def gram(a):
    return [[(2*sum(x[0]*y[0]+D*x[1]*y[1] for x,y in zip(u,v)), 0)
             for v in a] for u in a]


def minor(a, cols): return det([[row[j] for j in cols] for row in a])


def check(rows):
    h, a = matrix(rows, SLOTS, False), matrix(rows, SLOTS, True)
    m = len(rows)
    assert all(x == scale(factorial(SLOTS[j][1]), h[i][j]) for i,row in enumerate(a) for j,x in enumerate(row))
    # Actual inert Frobenius row Z^3-W, with W held fixed in the jets.
    i, k = rows.index((3,0)), rows.index((0,1))
    for mat in (a, h):
        assert all(divisible(sub(x,y), 3) for x,y in zip(mat[i], mat[k]))
    assert rank_mod(a, 3)[0] < m and rank_mod(h, 3)[0] < m
    q = 13
    ra, ca = rank_mod(a, q)
    rh, ch = rank_mod(h, q)
    assert ra == rh == m and ca == ch
    assert norm(minor(a, ca)) % q != 0
    assert minor(a, ca) == det_leibniz([[row[j] for j in ca] for row in a])
    # Compare ALL minors in exactly the same inventory; no floating point.
    sum_a, sum_h, nonzero, smallest, largest = 0, 0, 0, None, 0
    for cols in combinations(range(len(SLOTS)), m):
        x, y = minor(a, cols), minor(h, cols)
        f = prod(factorial(SLOTS[j][1]) for j in cols)
        assert x == scale(f, y)
        assert divisible(x, 3) and divisible(y, 3)
        n = norm(x)
        # Separate p=2 and p=3 extractions on distinct rows imply 6
        # divides every ordinary minor in O_K, not necessarily in Z[sqrt(-D)].
        assert divisible(x, 6) and n % 36 == 0
        sum_a += n
        sum_h += norm(y)
        if n:
            nonzero += 1
            smallest = n if smallest is None else min(smallest, n)
            largest = max(largest, n)
    assert det(gram(a)) == (2**m*sum_a, 0)
    assert det(gram(h)) == (2**m*sum_h, 0)
    assert 0 < smallest <= largest < sum_a
    # At p=2, the selected suborder has index 2. Z^2-W is divisible
    # in the maximal order for ordinary j=0,1,2 but not Hasse j=2.
    i = rows.index((2,0))
    ordinary2 = [sub(x,y) for x,y in zip(a[i],a[k])]
    hasse2 = [sub(x,y) for x,y in zip(h[i],h[k])]
    assert all(divisible(x, 2) for x in ordinary2)
    assert any(not divisible(x, 2) for x in hasse2)
    assert any(any(v % 2 for v in x) for x in ordinary2)
    # j! and a row factor at the same prime must not be multiplied blindly.
    assert factorial(2) == 2 and jet(2, 0, (0,0), 2, True) == (2,0)
    assert jet(2, 0, (0,0), 2, False) == ONE
    return dict(rows=m, columns=len(SLOTS), rank_p3=rank_mod(a,3)[0], rank_q13=ra,
                pivot_columns=ca, minors=comb(len(SLOTS),m), nonzero=nonzero,
                gram=2**m*sum_a, norm_sum=sum_a, hasse_norm_sum=sum_h,
                min_nonzero_norm=smallest, max_norm=largest, pivot_norm=norm(minor(a,ca)))


def main():
    print('rectangular:', check(RECT))
    print('triangular:', check(TRI))
    # Non-conjugate-closed inventory: A=[1+i sqrt(D),1] in one row.
    a = [[(1,1),ONE]]
    assert det(gram(a)) == (2*sum(norm(x) for x in a[0]), 0)
    # For two rows conjugate augmentation really matters.
    a = [[ONE], [(0,1)]]
    assert det(gram(a)) == (4*D,0)  # complex rank 1, real trace rank 2
    print('controls: factorial, maximal-order index, two-prime roles, and real/complex rank PASS')


if __name__ == '__main__': main()
