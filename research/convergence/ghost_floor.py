"""Exact middle-chamber row index and finite-jet bonus (rStation 64, Thm 4).
Imported local theorem; conditional inertness, unchanged Hasse column price.
No claim of a complete determinant margin or additive improvement over a
published baseline that might already contain these credits.
"""
from fractions import Fraction as F


def floors(n, t):
    """Sum floor(i/t), and sum i*floor(i/t), for 0 <= i < n."""
    a, b = divmod(n, t)
    u = a*(a-1)//2
    v = a*(a-1)*(2*a-1)//6
    return t*u+a*b, t*t*v+t*(t-1)//2*u+a*(b*a*t+b*(b-1)//2)


def weighted_s(S, t, lo, hi):
    """Sum (S-s)*floor(s/t) for lo <= s < hi."""
    x, y = floors(hi, t)
    a, b = floors(lo, t)
    return S*(x-a)-(y-b)


def r_floor(K, R, t):
    """Sum over r+Ks<R of floor(r/t), using residue-class layers."""
    def rows(T):
        if T <= 0:
            return 0
        h = (T+K-1)//K
        return h*T-K*h*(h-1)//2
    end = (R-1)//t
    result = 0
    for a in range(1, min(K,end)+1):
        N = (end-a)//K+1
        f0 = rows(R-t*a)
        result += N*f0
        if N >= 2:
            f1 = rows(R-t*(a+K))
            result += N*(N-1)//2*(f1-f0)
        if N >= 3:
            f2 = rows(R-t*(a+2*K))
            result += N*(N-1)*(N-2)//6*(f2-2*f1+f0)
    return result


def powers(q, maximum, first=None):
    t = q if first is None else first
    while t <= maximum:
        yield t
        t *= q


def alpha(s, q):
    return sum(s//t for t in powers(q,s))


def first_true(n, pred):
    lo, hi = -1, n
    while hi-lo>1:
        m = (lo+hi)//2
        if pred(m):
            hi=m
        else:
            lo=m
    return hi


def charge(p, J):
    H,B=divmod(J-1,p)
    num=max(H+p*B,H-1+p*(p-1)) if H else p*B
    return (num+p*p-2)//(p*p-1)


def index(K,S,J,p):
    assert p<K<=p**3 and S>0 and J>0
    R=K*S
    q=p*p
    # all-order row leading denominator: s + alpha(floor(r/p))
    baseline = K*S*(S-1)*(S+1)//6
    baseline += sum(r_floor(K,R,t) for t in powers(q,R-1,p**3))
    C=charge(p,J)
    d=(J-1)//p**3
    # max(0, alpha(s)-C, floor(s/q)-d). Both candidates are
    # nondecreasing; alpha(s)-floor(s/q) is nondecreasing as well.
    switch=first_true(S,lambda s: alpha(s,q)-s//q>=C-d)
    lo=first_true(switch,lambda s:s//q>d)
    hi=max(switch,first_true(S,lambda s:alpha(s,q)>C))
    bonus=weighted_s(S,q,lo,switch)-d*((switch-lo)*S-(switch-lo)*(switch+lo-1)//2)
    bonus+=sum(weighted_s(S,t,hi,S) for t in powers(q,S-1))
    bonus-=C*((S-hi)*(S-hi+1)//2)
    assert bonus>=0
    return baseline,K*bonus,C,switch


def log_unit(x, n=40):
    assert 1<=x<=2
    z=(x-1)/(x+1)
    s=sum((2*z**(2*k+1)/F(2*k+1) for k in range(n)),F(0))
    return s,s+2*z**(2*n+1)/((2*n+1)*(1-z*z))


def log_bounds(p):
    k=p.bit_length()-1
    lo,hi=log_unit(F(p,2**k))
    a,b=log_unit(F(2))
    return lo+k*a,hi+k*b


def outward(x,d=12,up=False):
    a=x*10**d
    n=-((-a.numerator)//a.denominator) if up else a.numerator//a.denominator
    return f'{n//10**d}.{n%10**d:0{d}d}'


def controls():
    c=0
    for p in (2,3,5,7):
        for K in range(p+1,min(p**3,18)+1):
            for S in (1,2,4,7,12,25):
                R=K*S
                for J in (1,2,p,p+1,R//2+1,R):
                    base,bonus,C,_=index(K,S,J,p)
                    q=p*p
                    assert C==max((p*j+q-2)//(q-1)-j//p for j in range(J))
                    slow=sum(s+alpha(r//p,q) for s in range(S) for r in range(R-K*s))
                    assert base==slow
                    slow_bonus=sum((R-K*s)*max(0,alpha(s,q)-C,s//q-(J-1)//p**3) for s in range(S))
                    assert bonus==slow_bonus
                    c+=1
    print('small literal controls:',c)


def main():
    controls()
    K,S,J=17,917647058,1996799998
    W=F((K*S)**2*S,3)
    lower=upper=F(0)
    for p in (3,5,7,11,13):
        base,bonus,C,switch=index(K,S,J,p)
        lo,hi=log_bounds(p)
        a,b=2*bonus*lo/W,2*bonus*hi/W
        lower+=a;upper+=b
        print(f'p={p} all_order={base} bonus={bonus} C={C} switch={switch} norm_log_bonus=[{outward(a)},{outward(b,up=True)}]')
    print(f'combined norm-log bonus over this all-order baseline: [{outward(lower)},{outward(upper,up=True)}]')
    print('Conditional on inertness; same weighted columns; no combined certificate.')


if __name__=='__main__':
    main()
