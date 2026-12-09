"""Conditional rank transport from rStation paper 22 to the Phase408 source.
Exact scalar/lattice checks only; the external rank theorem is imported.
No claim that h(-D)=1 or that the original field bound improves.
"""
from math import isqrt


def prime(n):
    return n == 2 or (n > 2 and n % 2 == 1 and
                      all(n % d for d in range(3, isqrt(n) + 1, 2)))


def ceil_radius(D):
    # rho = ceil((81/200) D^(3/4)), no floating-point evaluation.
    a = 81**4 * D**3
    r = isqrt(isqrt(a)) // 200
    r += (200*r)**4 < a
    assert (200*(r-1))**4 < a <= (200*r)**4
    return r


def count_ellipse(D, r):
    y_max = isqrt(r*r // D)
    return sum(2*isqrt(r*r-D*y*y)+1 for y in range(-y_max, y_max+1))


def required_nodes(K, R, J, p):
    assert K < p < R <= p*p and 1 <= J <= R
    B, need, binding = 0, 0, None
    for e in range((R-1)//p+1):
        x = R-e*p-1
        B += p*(x//K)+x%K-e
        mu = sum(max(0, min(p, max(0, J-l*p))-e+l) for l in range(e+1))
        assert mu > 0
        req = B//mu+1
        if req > need:
            need, binding = req, (e, B, mu)
    e, B, mu = binding
    assert (need-1)*mu <= B < need*mu
    return need, e


def main():
    # First prime D >= 256^4 with D = 3 mod 8. Inertness checked directly.
    D = 256**4+3
    while not prime(D):
        D += 8
    R, K = D//4, 25
    S = R//K
    J = S
    rho = ceil_radius(D)
    # Triangle contains every original row, with the same columns and nodes.
    T = K*((R+K*(S-1)+K-1)//K)
    assert R-1+K*(S-1) < T
    q = 2*rho+1
    while not (prime(q) and pow(-D % q, (q-1)//2, q) == q-1):
        q += 2
    assert q > 2*rho and q != D
    n = count_ellipse(D, rho)
    need, e = required_nodes(K, T, J, q)
    assert (D, rho, q, n, need, e) == (4294967371, 6794773, 13589549, 2213154033, 2161106740, 158)
    assert n >= need
    # The rank criterion certifies rank for a smaller radius in this finite
    # case, but the original Gram upper/lower bounds would need rechecking.
    lo, hi = 0, rho
    while hi-lo > 1:
        m = (lo+hi)//2
        if count_ellipse(D, m) >= need:
            hi = m
        else:
            lo = m
    assert count_ellipse(D, lo) < need <= count_ellipse(D, hi)
    print(dict(D=D, R=R, S=S, J=J, triangle_R=T, rho=rho, q=q,
               original_nodes=n, rank_nodes=need, binding_layer=e,
               rectangle_rows=R*S, triangle_rows=T*(T//K+1)//2,
               old_sufficient_nodes=2*(R-1)+(S-1)+1,
               rank_only_radius=hi, rank_only_nodes=count_ellipse(D, hi),
               preceding_radius_nodes=count_ellipse(D, lo)))
    print('PASS: exact source inventory and rank-only radius threshold')


if __name__ == '__main__':
    main()
