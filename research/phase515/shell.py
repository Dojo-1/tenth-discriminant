"""Exact shell counts and lower bounds on mean off-diagonal correlation energy."""
from fractions import Fraction as F
from math import isqrt


def certificate(d, gap):
    assert d >= 172**4 and gap >= 1
    s = d // 112
    z = 40251**4*d**3
    r = isqrt(isqrt(z//10**20))
    r += int(r**4*10**20 < z)
    assert (r-1)**4*10**20 < z <= r**4*10**20
    ymax = isqrt(r*r//d)
    delta = (r*r*d.bit_length()+s-1)//s
    def width(t):
        return 2*isqrt(t)+1 if t >= 0 else 0
    q = [r*r-d*y*y for y in range(-ymax,ymax+1)]
    count = sum(map(width,q))
    shell = count - sum(width(v-delta) for v in q)
    assert 0 < shell <= count <= d and r <= 2*s
    assert s*delta >= r*r*d.bit_length()
    n = (2*s-1)//gap+1
    alpha = (1-F(r,2*s+1)**2)*(1-F(1,d))
    assert alpha>=F(98,100)
    if d==172**4 and gap==172: assert (n,shell)==(90866,1740)
    t = isqrt(isqrt(d))
    if t**4 == d and gap == t:
        L = d.bit_length()
        assert 5*L <= t and L >= 30
        assert r*1000 <= 404*t**3 and s*113 >= d
        assert delta <= 19*t*t*L
        assert shell**2 <= 22**2*t*t*L and 4*shell <= n
        assert 57*n >= t**3
    return n, shell, alpha**2*n/(2*shell)-1


if __name__ == "__main__":
    for t in (172,173,174,175,200,256,512,1024,2048):
        for gap in (1,t):
            n, shell, lower = certificate(t**4,gap)
            assert lower > 0
            print(t, gap, n, shell, "mean off-diagonal energy >=", int(lower))
    for t in range(172,801):
        L = (t**4).bit_length()
        max_gap = isqrt(t**6//L)//5016
        assert t <= max_gap
        assert (5016*max_gap)**2*L <= t**6 < (5016*(max_gap+1))**2*L
        for g in (t,max_gap):
            n,H,lower = certificate(t**4,g)
            assert t**4 <= 57*g*n and H*H <= 484*t*t*L and 4*H <= n
            assert lower >= F(9,10)
    print("Shell bounds checked at all integer scales 172 through 800")
