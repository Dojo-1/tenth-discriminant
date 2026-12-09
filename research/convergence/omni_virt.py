"""Omni-Virt pilot: exact elimination and replay of the conditional UP objective.
No claim about actual zeros or proof of UP. Standard library; assertions required.
"""
from dataclasses import dataclass, replace
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt
from random import Random
from time import perf_counter

if not __debug__:
    raise RuntimeError('Assertions must remain enabled')
Q = 1 << 96
CONTRACT = 'UP@28a1c11e:sections2-5|Hadamard|K>=4|0<u<=1/4|v1'


def up(a, b): return -(-a // b)


@dataclass(frozen=True)
class I:
    lo: F
    hi: F
    def __post_init__(self):
        assert isinstance(self.lo, F) and isinstance(self.hi, F) and self.lo <= self.hi
    @staticmethod
    def point(a):
        assert isinstance(a, (int, F))
        return I(F(a), F(a))
    @staticmethod
    def make(a): return a if isinstance(a, I) else I.point(a)
    def __add__(a, b):
        b=I.make(b);return I(a.lo+b.lo,a.hi+b.hi)
    __radd__=__add__
    def __neg__(a):return I(-a.hi,-a.lo)
    def __sub__(a,b):return a+-I.make(b)
    def __rsub__(a,b):return I.make(b)+-a
    def __mul__(a,b):
        b=I.make(b);z=[x*y for x in (a.lo,a.hi) for y in (b.lo,b.hi)];return I(min(z),max(z))
    __rmul__=__mul__
    def __truediv__(a,b):
        b=I.make(b);assert b.lo>0 or b.hi<0
        return a*I(1/b.hi,1/b.lo)
    def __rtruediv__(a,b):return I.make(b)/a
    def show(a,places=12):
        def fmt(n):
            return ('-' if n<0 else '')+str(abs(n)//10**places)+'.'+str(abs(n)%10**places).zfill(places)
        z=a.lo*10**places;w=a.hi*10**places
        return '['+fmt(z.numerator//z.denominator)+', '+fmt(up(w.numerator,w.denominator))+']'


def unit_log(a,b):
    assert 0<=3*a<=b
    lo,hi=Q*a//b,up(Q*a,b)
    l2,h2=lo*lo//Q,up(hi*hi,Q)
    x,y,L,H=lo,hi,0,0
    for k in range(34):
        L+=2*(x//(2*k+1));H+=2*up(y,2*k+1)
        x,y=x*l2//Q,up(y*h2,Q)
    return L,H+3*y

LOG2=unit_log(1,3)

@lru_cache(maxsize=131072)
def log_int(k):
    assert isinstance(k,int) and k>=1
    p=k.bit_length()-1;b=1<<p;l,h=unit_log(k-b,k+b)
    return I(F(l+p*LOG2[0],Q),F(h+p*LOG2[1],Q))


def sqrt_rat(a):
    a=F(a);assert a>=0
    n=isqrt(a.numerator*Q*Q//a.denominator)
    return I(F(n,Q),F(n,Q) if F(n*n,Q*Q)==a else F(n+1,Q))


def valid(t,k):
    assert isinstance(t,F) and t>1 and isinstance(k,int) and k>=4


def A(t,k):
    valid(t,k);return t+2*log_int(k)+t/F(k+1)+20


def sign(t,k):
    """Sign of d/dK of the reduced objective (positive factor omitted)."""
    valid(t,k)
    return A(t,k)-(sqrt_rat(F(k,2))-1)*(2-t*F(k,(k+1)**2))


def raw(t,k,u):
    valid(t,k);assert isinstance(u,F) and 0<u<=F(1,4)
    return t/(A(t,k)+2/(k*u))-t*u


def reduced(t,k):
    valid(t,k);s=sqrt_rat(F(2,k));a=A(t,k)
    return t*(1-s)*(1-s)/a,(s-F(2,k))/a


@dataclass(frozen=True)
class PointReceipt:
    t:F
    left:int
    right:int
    witness:int
    optimum:I
    u:I
    sign_calls:int
    value_calls:int
    contract:str=CONTRACT


def search_point(t):
    valid(t,4);lo=4;hi=8;calls=0
    def s(k):
        nonlocal calls
        calls+=1;return sign(t,k)
    while s(hi).hi>=0:
        hi*=2
        assert hi.bit_length()<=1024, 'resource cap: unresolved'
    assert s(lo).lo>0
    while hi-lo>1:
        mid=(lo+hi)//2;v=s(mid)
        if v.lo>0:lo=mid
        elif v.hi<0:hi=mid
        else:
            # Never guess a sign. Find a verified local enclosing bracket.
            if mid-1>lo and s(mid-1).lo>0:lo=mid-1
            if mid+1<hi and s(mid+1).hi<0:hi=mid+1
            break
    assert hi-lo<=64, 'precision/coverage unresolved'
    values=[(k,*reduced(t,k)) for k in range(lo,hi+1)]
    k,v,u=max(values,key=lambda x:(x[1].lo,-x[0]))
    return PointReceipt(t,lo,hi,k,I(v.lo,max(x[1].hi for x in values)),u,calls,len(values))


def replay_point(r,t):
    """Replay the proof of tail exclusion, not the original search traversal."""
    assert r.contract==CONTRACT and r.t==t
    valid(t,r.left);valid(t,r.right)
    assert r.left<=r.witness<=r.right and r.right-r.left<=64
    assert sign(t,r.left).lo>0 and sign(t,r.right).hi<0
    vals=[(k,*reduced(t,k)) for k in range(r.left,r.right+1)]
    k,v,u=max(vals,key=lambda x:(x[1].lo,-x[0]))
    assert r.witness==k and r.optimum==I(v.lo,max(x[1].hi for x in vals))
    assert r.u==u and 0<u.lo<=u.hi<=F(1,4) and r.value_calls==len(vals)
    return True


@dataclass(frozen=True)
class EnvelopeReceipt:
    t:I
    lower:PointReceipt
    upper:PointReceipt
    optimum:I
    contract:str=CONTRACT


def search_envelope(t):
    assert t.lo>1
    a=search_point(t.lo);b=a if t.lo==t.hi else search_point(t.hi)
    return EnvelopeReceipt(t,a,b,I(a.optimum.lo,b.optimum.hi))


def replay_envelope(r,t):
    assert r.contract==CONTRACT and r.t==t and t.lo>1
    assert replay_point(r.lower,t.lo) and replay_point(r.upper,t.hi)
    assert r.optimum==I(r.lower.optimum.lo,r.upper.optimum.hi)
    return True


def exhaustive(t,cap):
    assert sign(t,cap).hi<0 # identical infinite-domain objective via tail proof
    vals=[(k,*reduced(t,k)) for k in range(4,cap+1)]
    k,v,u=max(vals,key=lambda x:(x[1].lo,-x[0]))
    return k,I(v.lo,max(x[1].hi for x in vals))


def controls():
    # Fixed independent rational log(2) prefix, plus square-root brackets.
    l=log_int(2);p=F(693147180559945309417232121458176568,10**36)
    assert l.lo<=p and p+F(1,10**36)<=l.hi
    for k in range(4,501):
        s=sqrt_rat(F(2,k));assert s.lo*s.lo<=F(2,k)<=s.hi*s.hi
    rng=Random(360331)
    # Discovery sweep: test the exact u-elimination against arbitrary raw u.
    # Independently evaluate raw at the midpoint of the optimum u enclosure.
    for _ in range(360):
        t=F(rng.randrange(2,100000),rng.randrange(1,20))+1
        k=rng.randrange(4,10000);u=F(rng.randrange(1,251),1000)
        v,us=reduced(t,k);raw_u=raw(t,k,(us.lo+us.hi)/2)
        assert raw(t,k,u).lo<=v.hi and raw_u.lo<=v.hi and v.lo<=raw_u.hi
        # At a feasible rational u, exact algebraic loss identity:
        # g*/t - g/t = (sqrt(B)-(A*u+B))^2/[A*(A*u+B)].
        a=A(t,k);b=F(2,k);s=sqrt_rat(b);w=a*u+b;z=s-w
        # Product enclosure may cross zero; do not turn it into a false lower bound.
        loss=z*z/(a*w)*t
        lhs=v-raw(t,k,u)
        assert max(loss.lo,lhs.lo)<=min(loss.hi,lhs.hi)
    # Small matched exhaustive oracle, identical interval arithmetic and objective.
    for _ in range(30):
        t=F(rng.randrange(20,201),10)
        r=search_point(t);cap=r.right*2
        k,v=exhaustive(t,cap)
        assert replay_point(r,t) and k==r.witness and v==r.optimum
    # Orthogonal sweep: 360 receipt attacks, alternating independent failure types.
    rejects=0
    for i in range(360):
        t=F(rng.randrange(20,100001),10);r=search_point(t)
        assert replay_point(r,t)
        if i%6==0:bad,expected=replace(r,t=t+1),t
        elif i%6==1:bad,expected=replace(r,contract='other proof'),t
        elif i%6==2:bad,expected=replace(r,left=r.right),t
        elif i%6==3:bad,expected=replace(r,right=r.left),t
        elif i%6==4:bad,expected=replace(r,optimum=I(r.optimum.lo+1,r.optimum.hi+1)),t
        else:bad,expected=replace(r,u=I.point(F(1,2))),t
        try:replay_point(bad,expected)
        except AssertionError:rejects+=1
        else:raise AssertionError('forged receipt accepted')
    for t in (I(F(2),F(20)),I(F(100),F(1000)),log_int(10**9)):
        r=search_envelope(t);assert replay_envelope(r,t)
        mid=search_point((t.lo+t.hi)/2)
        assert r.optimum.lo<=mid.optimum.lo<=mid.optimum.hi<=r.optimum.hi
    print('PASS: 360 elimination/loss checks; 30 matched exhaustive controls; 360/360 forged receipt rejections; 3 interval envelopes')


def main():
    controls()
    t=F(100);log_int.cache_clear();start=perf_counter();r=search_point(t);fast=perf_counter()-start
    cap=2*r.right;log_int.cache_clear();start=perf_counter();k,v=exhaustive(t,cap);slow=perf_counter()-start
    start=perf_counter();assert replay_point(r,t);replay=perf_counter()-start
    assert k==r.witness and v==r.optimum
    print('matched t=100:', 'cap',cap,'K',k,'objective_calls',r.value_calls,'vs',cap-3,'sign_calls',r.sign_calls,'fast_s',round(fast,6),'exhaustive_s',round(slow,6),'replay_s',round(replay,6))
    for t in map(F,(2,20,100,1000,10000)):
        r=search_point(t);assert replay_point(r,t)
        print('t',t,'K',r.witness,'u',r.u.show(15),'gap',r.optimum.show(),'calls',r.sign_calls,r.value_calls)
    print('PASS: entire continuous-u and unbounded integer-K objective, conditional on UP and Hadamard; no actual zero search')


if __name__=='__main__':main()
