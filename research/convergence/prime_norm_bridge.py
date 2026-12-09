"""Conditional prime-norm DF17 certificate, using paper 22 rank/Charlier only.
No class-number oracle or actual splitting law in the arithmetic price.
The rank witness is checked by Euler's criterion. Decimal ln/exp/sqrt
correct rounding and the stated pi interval are trusted numerical inputs.
"""
from decimal import Decimal as D, Context, ROUND_FLOOR, ROUND_CEILING, ROUND_HALF_EVEN
from dataclasses import dataclass
from math import isqrt, comb
from functools import lru_cache
import argparse

Q = 1 << 64

def up(a,b): return -(-a//b)

def unit_log(a,b):
    assert 0 <= 3*a <= b
    l,h=Q*a//b,up(Q*a,b)
    l2,h2=l*l//Q,up(h*h,Q)
    x,y=l,h; lo=hi=0
    for k in range(24):
        lo+=2*(x//(2*k+1)); hi+=2*up(y,2*k+1)
        x,y=x*l2//Q,up(y*h2,Q)
    return lo,hi+3*y

LOG2=unit_log(1,3)

@lru_cache(maxsize=None)
def log_int(n):
    assert n>=1
    k=n.bit_length()-1; b=1<<k
    l,h=unit_log(n-b,n+b)
    return l+k*LOG2[0],h+k*LOG2[1]

@lru_cache(maxsize=None)
def sieve(P):
    a=bytearray(b'\x01')*(P+1);a[:2]=b'\0\0'
    for p in range(2,isqrt(P)+1):
        if a[p]: a[p*p::p]=b'\0'*((P-p*p)//p+1)
    return a,tuple(p for p in range(2,P+1) if a[p])


def represented(Dfield,P,prime):
    # One representative per associates/conjugation; multiplicity irrelevant.
    out=set()
    for y in range(1,isqrt(4*P//Dfield)+1):
        for u in range(y%2,isqrt(4*P-Dfield*y*y)+1,2):
            v=(u*u+Dfield*y*y)//4
            if v!=Dfield and prime[v]:out.add(v)
    return out


def rows(K,T):
    if T<=0:return 0
    h=up(T,K);return h*T-K*h*(h-1)//2

@lru_cache(maxsize=None)
def rf(K,R,t):
    end=(R-1)//t; ans=0
    for a in range(1,min(K,end)+1):
        N=(end-a)//K+1; f0=rows(K,R-t*a)
        ans+=N*f0
        if N>=2:
            f1=rows(K,R-t*(a+K)); ans+=comb(N,2)*(f1-f0)
        if N>=3:
            f2=rows(K,R-t*(a+2*K)); ans+=comb(N,3)*(f2-2*f1+f0)
    return ans

@lru_cache(maxsize=None)
def sf(K,S,t):
    a,b=divmod(S,t);u=a*(a-1)//2;v=a*(a-1)*(2*a-1)//6
    f=t*u+a*b;g=t*t*v+t*(t-1)//2*u+a*(b*a*t+b*(b-1)//2)
    return K*(S*f-g)


def powers(p,B):
    t=p
    while t<=B:yield t;t*=p


def residue(J,N):
    a,b=divmod(J,N);return a*N*(N-1)//2+b*(b-1)//2


def rank_n(K,R,J,p):
    assert K<p<R<=p*p and 1<=J<=R
    a,b=divmod(J,p);B=0;n=0;contracts=[]
    for e in range((R-1)//p+1):
        x=R-e*p-1;B+=p*(x//K)+x%K-e
        k=min(e+1,a);mu=k*(p-e)+k*(k-1)//2
        if e>=a:mu+=max(0,b-e+a)
        assert mu>0; n=max(n,B//mu+1);contracts.append((mu,B))
    M=R*(R//K+1)//2
    n=max(n,up(M,J));margin=min(n*mu-B for mu,B in contracts)
    assert margin>0
    return n,margin,len(contracts)


def rank(Dfield,K,R,J,ps):
    # A finite heuristic search, not a global optimum claim.
    center=int(R**(2/3)); candidates=[]
    for target in (center//2,center,2*center,4*center):
        for p in ps:
            if p<max(target,isqrt(R)+1,K+1):continue
            if p>=R:break
            if p!=Dfield and pow(-Dfield%p,(p-1)//2,p)==p-1:
                n,margin,ct=rank_n(K,R,J,p)
                candidates.append((n,p,margin,ct));break
    assert candidates
    n,p,margin,ct=min(candidates)
    # Independent literal mu_e sums on the selected witness.
    B=0; residual=[]
    for e in range((R-1)//p+1):
        x=R-e*p-1; B+=p*(x//K)+x%K-e
        mu=sum(max(0,min(p,max(0,J-l*p))-e+l) for l in range(e+1))
        residual.append((n*mu-B,(n-1)*mu-B))
    assert len(residual)==ct and min(x for x,y in residual)==margin>0
    assert (n-1)*J<rows(K,R) or min(y for x,y in residual)<=0
    return n,p,margin,ct

PREC=50
DN=Context(prec=PREC,rounding=ROUND_FLOOR);UP=Context(prec=PREC,rounding=ROUND_CEILING);NEAR=Context(prec=PREC,rounding=ROUND_HALF_EVEN)
@dataclass(frozen=True)
class I:
    lo:D
    hi:D
    def __post_init__(self):assert self.lo.is_finite() and self.hi.is_finite() and self.lo<=self.hi
    @staticmethod
    def make(x):return x if isinstance(x,I) else I(D(x),D(x))
    def __add__(a,b):
        b=I.make(b);return I(DN.add(a.lo,b.lo),UP.add(a.hi,b.hi))
    __radd__=__add__
    def __neg__(a):return I(a.hi.copy_negate(),a.lo.copy_negate())
    def __sub__(a,b):return a+-I.make(b)
    def __rsub__(a,b):return I.make(b)+-a
    def __mul__(a,b):
        b=I.make(b);t=[(x,y) for x in (a.lo,a.hi) for y in (b.lo,b.hi)]
        return I(min(DN.multiply(x,y) for x,y in t),max(UP.multiply(x,y) for x,y in t))
    __rmul__=__mul__
    def __truediv__(a,b):
        b=I.make(b);assert b.lo>0 or b.hi<0
        return a*I(DN.divide(D(1),b.hi),UP.divide(D(1),b.lo))
    def __rtruediv__(a,b):return I.make(b)/a
    def ln(a):
        assert a.lo>0
        if a.lo==a.hi==1:return I.make(0)
        return I(NEAR.next_minus(NEAR.ln(a.lo)),NEAR.next_plus(NEAR.ln(a.hi)))
    def exp(a):return I(NEAR.next_minus(NEAR.exp(a.lo)),NEAR.next_plus(NEAR.exp(a.hi)))
    def sqrt(a):
        assert a.lo>=0;return I(NEAR.next_minus(NEAR.sqrt(a.lo)) if a.lo else D(0),NEAR.next_plus(NEAR.sqrt(a.hi)))
    def show(a,places=12):
        q=D(1).scaleb(-places);return f'[{DN.quantize(a.lo,q)}, {UP.quantize(a.hi,q)}]'


def metric(K,S,J,n,L,eta):
    R=K*S;M=R*(S+1)//2;a=I.make(27)/50;beta=I.make(-9)/10
    eps=I.make(J)/R;ir=I.make(1)/R;is_=I.make(1)/S
    u=beta.exp();q0=(eta/(1+eta))*(eta/(1+eta));A=(1+eta)*(1+eta);B=eta*(1+eta)
    assert (a*I.make(1).exp()).lo>=1 and beta.hi<0 and q0.hi<u.lo
    guard=K*(-L).exp()+(-2*L-beta/K).exp()/a
    if guard.hi>1:return None,guard
    p=2-I.make(1)/K;r=I.make(3)/2-I.make(1)/K
    delta=A*(-beta-1+u)-B*(-2*beta-4+4*(beta/2).exp())
    T=A*((u*u-q0*q0)/2+(beta/K).exp()*(1-(beta*p).exp())/p)-B*(I.make(2)/3*((I.make(3)/2*beta).exp()-q0*q0.sqrt())+(beta/K).exp()*(1-(beta*r).exp())/r)
    cd=eps/K-eps*(eps-ir)/(2*K);assert cd.lo>0
    h=I.make(S).ln()/R+delta/K+a*T;v=2*L+a.ln()-delta/K
    full=eps*h+eps*eps*eps.ln()/2-3*eps*eps/4+eps*(eps-ir)*v/2+eps/R*(2-eps.ln()+I.make(R+1).ln())
    endpoint=cd*(-beta)+eps*a*((beta/K).exp()-q0);assert endpoint.lo>=0
    row=-I.make(11)/12-a.ln()/2+9*a/R+beta/(2*K)*(1-is_*is_)+3*(1+is_)/(2*R)*(I.make(R+1).ln()+1)
    kap=-I.make(S).ln()/R+(-2*L).exp()/a+2*(-L+beta/2).exp()
    return row+3*(n*full+endpoint)/S+3*I.make(n*J-M)/(R*S)*kap,guard


def run(Dfield,P,K=17):
    assert 2<=K and 4<Dfield<=P and Dfield%4==3 and P>=1000
    a,ps=sieve(P);assert a[Dfield] and all(Dfield%d for d in range(2,isqrt(Dfield)+1))
    S=6*P//(5*K);R=K*S;J=16*R//125;M=rows(K,R);W3=R*R*S
    n,q,margin,ct=rank(Dfield,K,R,J,ps)
    assert 1<=J<=P and all(q%d for d in range(2,isqrt(q)+1))
    split=represented(Dfield,P,a)
    # Direct character is used only as a control on known class-one fields.
    if Dfield in (19,67,163):
        actual={p for p in ps if p!=Dfield and (Dfield%8==7 if p==2 else pow(-Dfield%p,(p-1)//2,p)==1)}
        assert split==actual
        print(f'D={Dfield}: represented-prime/splitting-law control PASS',flush=True)
    sr=K*S*(S+1)*(K*(2*S+1)-3)//12;ss=K*S*(S-1)*(S+1)//6
    assert M==R*(S+1)//2
    # No actual character prices used. Under h=1 the represented prime set
    # equals the split primes; unrepresented nonramified primes are inert.
    val=0;sl=sh=cl=ch=0;weights=0
    for p in ps:
        l,h=log_int(p)
        if p==Dfield: e=0
        elif p in split:
            e=sum(sf(K,S,t) for t in powers(p,S-1))
        else:
            tower=sum(sf(K,S,t) for t in powers(p*p,S-1))
            if p>=K:e=rf(K,R,p)+tower
            else:e=max(0,ss+(sr-p*ss)//p**3-M+tower)
        val+=e*l
        # All factorial weights are finite: terms N>=J vanish identically.
        for N in powers(p,J-1):
            if N==p and p not in split:continue
            sl+=l//N;sh+=up(h,N)
            v=residue(J,N);cl+=l*v//N;ch+=up(h*v,N);weights+=1
    lower=(I.make(6*val)/(W3*Q)).lo
    sigma=I((I.make(sl)/Q).lo,(I.make(sh)/Q).hi)
    col=I((I.make(6*n*cl)/(W3*Q)).lo,(I.make(6*n*ch)/(W3*Q)).hi)
    pi=I(D('3.14159265358979323846264338327950288'),D('3.14159265358979323846264338327950289'))
    b=(n*I.make(Dfield).sqrt()/(2*pi)).sqrt();delta=I.make(Dfield+4).sqrt()/4;rho=b+delta
    eta=I.make((delta/b).hi);assert (2*rho).hi<q
    L=(I.make(R)/rho).ln()-sigma
    correction,guard=metric(K,S,J,n,L,eta)
    if correction is None:
        print(f'D={Dfield} P={P} GUARD_FAIL L={L.show()} guard={guard.show()}',flush=True);return None
    common=6*I.make(sr+ss)/W3*rho.ln();upper=(common+col+correction).hi
    gap=DN.subtract(lower,upper)
    print(f'D={Dfield} P={P} K={K} S={S} R={R} J={J} n={n} q={q} rank_checks={ct} rank_margin={margin} represented_primes={len(split)} weights={weights}',flush=True)
    print(f'  sigma={sigma.show()} L={L.show()} guard={guard.show()} col={col.show()} metric={correction.show()} lower={DN.quantize(lower,D(".000000000001"))} upper={UP.quantize(upper,D(".000000000001"))} gap_lower={DN.quantize(gap,D(".000000000001"))}',flush=True)
    # Negative controls are independent of the price construction.
    if Dfield in (19,67,163):
        assert gap<=0
    return gap


def controls():
    for K in (2,3,5,17):
        for S in (1,2,4,7):
            v=[(r,s) for s in range(S) for r in range(K*(S-s))]
            assert 12*sum(r for r,s in v)==K*S*(S+1)*(K*(2*S+1)-3)
            assert 6*sum(s for r,s in v)==K*S*(S-1)*(S+1)
            for t in range(1,21):
                assert rf(K,K*S,t)==sum(r//t for r,s in v)
                assert sf(K,S,t)==sum(s//t for r,s in v)
            for p in (2,3,5,7,11,13):
                if p>=K:continue
                A=[min(r//p,(K*S-1-r-K*s)//(K-p)) for r,s in v]
                assert sum(A)==sum(s for r,s in v)
                assert sum((r-p*a)//p**3 for (r,s),a in zip(v,A))>= (sum(r for r,s in v)-p*sum(s for r,s in v))//p**3-len(v)
    a,ps=sieve(1000)
    assert ps==tuple(n for n in range(2,1001) if all(n%d for d in range(2,isqrt(n)+1)))
    for J in range(1,40):
        for N in range(1,40):assert residue(J,N)==sum(j%N for j in range(J))
    for Dfield in (19,67,163,179,211,227,251,283,307,331):
        P=1000;a,ps=sieve(P);m=(Dfield+1)//4
        oracle={x*x+x*y+m*y*y for y in range(1,isqrt(4*P//Dfield)+1) for x in range(-2*isqrt(P),2*isqrt(P)+1) if 0<x*x+x*y+m*y*y<=P and x*x+x*y+m*y*y!=Dfield and a[x*x+x*y+m*y*y]}
        assert represented(Dfield,P,a)==oracle
    for p in range(1,100):
        l,h=log_int(p);x=I.make(p).ln();assert (I.make(l)/Q).lo<=x.lo<=x.hi<=(I.make(h)/Q).hi
    print('PASS: 320 floor pairs; 1521 residue sums; 10 independent coordinate enumerations; 99 log controls',flush=True)

if __name__=='__main__':
    import sys
    if sys.flags.optimize:raise RuntimeError("Assertions must remain enabled")
    parser=argparse.ArgumentParser();parser.add_argument('--P',type=int,default=1000000);parser.add_argument('--K',type=int,default=17);parser.add_argument('--D',type=int,nargs='+',default=[19,67,163,179,211,227,251,283,307,331]);args=parser.parse_args()
    controls()
    for d in args.D:run(d,args.P,args.K)
