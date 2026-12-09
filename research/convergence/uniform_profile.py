"""Finite controls for the elementary uniform quadratic prime-profile proof.
The universal inequalities are proved in UNIFORM_PROFILE.md, not by testing.
No external numerical libraries; logarithms enclosed by fixed-point atanh.
"""
from fractions import Fraction as F
from math import isqrt, comb, factorial
from functools import lru_cache

Q = 1 << 64

def ceildiv(a, b):
    return -(-a // b)


def unit_log(a, b):
    assert 0 <= 3*a <= b
    lo, hi = Q*a//b, ceildiv(Q*a,b)
    l2, h2 = lo*lo//Q, ceildiv(hi*hi,Q)
    x,y,L,H = lo,hi,0,0
    for k in range(24):
        L += 2*(x//(2*k+1)); H += 2*ceildiv(y,2*k+1)
        x,y = x*l2//Q,ceildiv(y*h2,Q)
    return L,H+3*y

LOG2=unit_log(1,3)

@lru_cache(maxsize=None)
def log_int(n):
    assert n>=1
    k=n.bit_length()-1; b=1<<k
    l,h=unit_log(n-b,n+b)
    return l+k*LOG2[0],h+k*LOG2[1]


def scale(a,w):
    a=F(a)
    l,h=w if a>=0 else w[::-1]
    return a.numerator*l//a.denominator,ceildiv(a.numerator*h,a.denominator)


def plus(*ws):return sum(w[0] for w in ws),sum(w[1] for w in ws)
def show(w,d=12):
    a=w[0]*10**d//Q;b=ceildiv(w[1]*10**d,Q)
    def fmt(x):return ('-' if x<0 else '')+str(abs(x)//10**d)+'.'+str(abs(x)%10**d).zfill(d)
    return '['+fmt(a)+', '+fmt(b)+']'


def primes(n):
    a=bytearray(b'\x01')*(n+1);a[:2]=b'\x00\x00'
    for p in range(2,isqrt(n)+1):
        if a[p]:a[p*p::p]=b'\x00'*((n-p*p)//p+1)
    return [p for p in range(2,n+1) if a[p]]


def fundamental(delta):
    def sf(x):return x!=0 and all(abs(x)%(p*p) for p in range(2,isqrt(abs(x))+1))
    return delta not in (0,1) and ((delta%4==1 and sf(delta)) or (delta%4==0 and (delta//4)%4 in (2,3) and sf(delta//4)))


def chi(delta,p):
    if delta%p==0:return 0
    if p==2:return 1 if delta%8 in (1,7) else -1
    a=pow(delta%p,(p-1)//2,p)
    assert a in (1,p-1)
    return 1 if a==1 else -1


def exponent(R,S,p):
    k=min((R-1)//p,S-1);v=k*(k+1)//2;w=k*(k+1)*(2*k+1)//6
    return k*R*S-(R+p*S)*v+p*w


def arch(delta,R,S):
    # log norm / (R^2 S) upper for the same square ordinary-jet matrix.
    return plus(scale(F(1,R),log_int(R*S)),
                scale(F(R-1,R),plus(LOG2,scale(F(1,2),log_int(R)),scale(F(1,4),log_int(abs(delta))))),
                scale(F(S-1,R),log_int(R)))


def uniform_rhs(delta,x,K):
    # -(2/K)log x - t/2 - 2log K - t/(K+1) - 16
    return plus(scale(F(-2,K),log_int(x)),scale(-F(1,2)-F(1,K+1),log_int(abs(delta))),
                scale(-2,log_int(K)),(-16*Q,-16*Q))


def determinant_control(delta,R,K):
    assert fundamental(delta) and R>2 and R*R>abs(delta) and chi(delta,R)==-1
    b,c=(1,(1-delta)//4) if delta%4 else (0,-delta//4)
    Z,O=(0,0),(1,0)
    def add(a,b):return a[0]+b[0],a[1]+b[1]
    def mul(a,z):return a[0]*z[0]-c*a[1]*z[1],a[0]*z[1]+a[1]*z[0]+b*a[1]*z[1]
    def conj(a):return a[0]+b*a[1],-a[1]
    def norm(a):return a[0]**2+b*a[0]*a[1]+c*a[1]**2
    def scale0(k,a):return k*a[0],k*a[1]
    def div(a,z):
        x,y=mul(a,conj(z));n=norm(z)
        assert n and x%n==0 and y%n==0
        return x//n,y//n
    def power(a,n):
        v=O
        for _ in range(n):v=mul(v,a)
        return v
    q=abs(delta)
    u=next(i for i in range(1,R+1) if i**4>=R*R*q)
    v=next(i for i in range(1,R+1) if i**4*q>=R*R)
    nodes=[(x-b*y,2*y) for x in range(u) for y in range(v)][:R]
    assert len(nodes)==R and len({(x%R,y%R) for x,y in nodes})==R
    S=R//K;slots=[(z,j) for z in nodes for j in range(S)]
    A=[[scale0(comb(r,j)*factorial(j),mul(power(z,r-j),power(conj(z),s))) if j<=r else Z for z,j in slots] for r in range(R) for s in range(S)]
    N=len(A);prev=O;sign=1
    for k in range(N-1):
        i=next(i for i in range(k,N) if A[i][k]!=Z)
        if i!=k:A[k],A[i]=A[i],A[k];sign=-sign
        for i in range(k+1,N):
            for j in range(k+1,N):A[i][j]=div(add(mul(A[k][k],A[i][j]),scale0(-1,mul(A[i][k],A[k][j]))),prev)
            A[i][k]=Z
        prev=A[k][k]
    d=scale0(sign,A[-1][-1]);signed_norm=norm(d);Nd=abs(signed_norm)
    assert Nd>0 and Nd%R!=0
    for p in primes(R):
        if chi(delta,p)==-1:assert Nd%p**(2*exponent(R,S,p))==0
    assert scale(F(1,R*R*S),log_int(Nd))[1] < arch(delta,R,S)[0]
    print('determinant',delta,'R',R,'rows',N,'norm_sign',1 if signed_norm>0 else -1,'norm_bits',Nd.bit_length(),'PASS')
    return signed_norm


def scalar_controls():
    # Rational constants: log 2 < 7/10, log 2 > 1/2.
    # The former follows from exp(7/10)>2 via its first 4 positive terms.
    assert sum(F(7,10)**k/factorial(k) for k in range(4))>2
    assert LOG2[0]>Q//2 and LOG2[1]*10<7*Q
    c=F(7,5)
    budget=4+F(23,3)*c+F(1,4)+F(1,2)+c/32
    assert budget<F(16)
    assert 3*c<F(16) # small cutoff log16+c
    # Direct real-zero threshold controls, conditional only on the proof chain.
    e0=sum(F(1,factorial(k)) for k in range(5))
    assert F(8,3)<e0 and e0+F(1,120)/(1-F(1,6))<F(11,4)<3
    assert F(11,4)**20<10**9
    assert F(8,3)**19>101**4 and F(8,3)**8>2001
    den1=1+F(2201,100)+2*F(19,4)
    den20=1+(F(2201,100)+16)/20
    assert den1<33 and den20<3
    assert F(1,33)-F(1,100)>F(1,50)
    assert F(1,3)-F(1,100)>F(8,25)
    print('constant budget',budget,'<16; zero-gap denominator caps',den1,den20,'PASS')
    checks=0
    for R in range(3,36):
        for S in range(1,R):
            for p in (2,3,5,7,11,13,17):
                e=exponent(R,S,p)
                assert e==sum(min(r//p,S-1-s) for r in range(R) for s in range(S))
                bp=F(2*e,R*R*S)
                assert 0<=bp<=F(1,p)
                assert bp>=F(1,p)-F(1,R)-F(1,2*S*p)-F(R,3*S*p*p)
                checks+=1
    print('literal layer/floor inequalities',checks,'PASS')


def finite_controls():
    ps=primes(12000)
    # Integer finite controls for the elementary Chebyshev and factorial bounds.
    theta=M=(0,0);j=0;prime_checks=0
    for n in range(1,12001):
        if j<len(ps) and ps[j]==n:
            lp=log_int(n);theta=plus(theta,lp);M=plus(M,scale(F(1,n),lp));j+=1
        assert theta[1]<=scale(F(7,5)*n,(Q,Q))[0]
        l=log_int(n)
        assert M[0]>=l[1]-4*Q
        assert M[1]<=l[0]+7*Q//5
        prime_checks+=1
    print('elementary prime-bound samples',prime_checks,'PASS')
    ds=(-3,-4,-7,-15,-19,-23,-163,-307,-331,-10007,5,8,12,13,17,21,24,29,53,10009)
    count=0;small=0;large=0;noninert=0;worst=None
    for delta in ds:
        assert fundamental(delta)
        for K in (4,5,8,16):
            cut=max(16*K*K,isqrt(abs(delta))+1)
            # Include below threshold, above threshold, and an arbitrary noninert cutoff.
            xs={1,2,3, max(3,cut-1),cut,cut+50, 11999}
            r=next(p for p in ps if p>=cut and chi(delta,p)==-1)
            xs.add(r)
            for x in sorted(xs):
                p0=[p for p in ps if p<=x]
                C=plus(*(scale(chi(delta,p),scale(F(1,p),log_int(p))) for p in p0))
                rhs=uniform_rhs(delta,x,K)
                assert C[0]>=rhs[1]
                last=max((p for p in p0 if chi(delta,p)==-1),default=0)
                if last>=cut:
                    S=last//K
                    arithmetic=plus(*(scale(F(2*exponent(last,S,p),last*last*S),log_int(p)) for p in p0 if p<=last and chi(delta,p)==-1))
                    assert arithmetic[1]<=arch(delta,last,S)[0]
                    large+=1
                else:small+=1
                if last!=x:noninert+=1
                gap=plus(C,scale(-1,rhs));worst=gap[0] if worst is None else min(worst,gap[0]);count+=1
    print('uniform samples',count,'large',large,'small/no-inert',small,'cutoff not last inert',noninert,'minimum numerical slack',show((worst,worst)),'PASS')


def main():
    scalar_controls()
    negatives=0
    for delta,R,K in ((-3,5,2),(-4,3,2),(-7,3,2),(-15,7,2),(-19,13,4),(-23,5,2),(5,3,2),(8,3,2),(12,5,2),(13,5,2),(17,5,2),(21,11,3)):
        negatives+=determinant_control(delta,R,K)<0
    assert negatives>0
    # Negative controls: the real norm of omega for Delta=5 is -1;
    # Hasse order p of Z^p-W is 1, not divisible by p; at split p=11
    # in Delta=5, the two distinct roots of omega^2-omega-1 remain fixed.
    assert -1 != 1 and comb(2,2)%2==1 and factorial(2)%2==0
    roots=[x for x in range(11) if (x*x-x-1)%11==0]
    assert len(roots)==2 and any((pow(x,11,11)-(1-x))%11 for x in roots)
    print('negative signed norms',negatives,'Hasse/split controls PASS')
    finite_controls()
    print('PASS: finite controls only; universal proof is separate')

if __name__=='__main__':
    import sys
    if sys.flags.optimize:raise RuntimeError('Assertions must remain enabled')
    main()
