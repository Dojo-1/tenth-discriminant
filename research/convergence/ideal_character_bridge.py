"""All-class norm counts and a finite signed-prime profile. Standard library.
The analytic transfer uses paper 1 (C1), not a newly proved zero-free theorem.
"""
from math import gcd, isqrt, comb, factorial
from decimal import Decimal as D, Context, ROUND_FLOOR, ROUND_CEILING, ROUND_HALF_EVEN
from fractions import Fraction as F


def fundamental(d):
    if d <= 0:return False
    def squarefree(n):return all(n%(p*p) for p in range(2,isqrt(n)+1))
    return (d%4==3 and squarefree(d)) or (d%4==0 and (d//4)%4 in (1,2) and squarefree(d//4))


def kronecker_prime(delta,p):
    if delta%p==0:return 0
    if p==2:return 1 if delta%8 in (1,7) else -1
    return 1 if pow(delta%p,(p-1)//2,p)==1 else -1


def sieve(X):
    a=bytearray(b'\x01')*(X+1);a[:2]=b'\0\0'
    for p in range(2,isqrt(X)+1):
        if a[p]:a[p*p::p]=b'\0'*((X-p*p)//p+1)
    return [p for p in range(2,X+1) if a[p]]


def reduced(d):
    assert fundamental(d)
    out=[]
    for a in range(1,isqrt(d//3)+1):
        for b in range(-a,a+1):
            v=b*b+d
            if v%(4*a):continue
            c=v//(4*a)
            if c<a or gcd(gcd(a,b),c)!=1:continue
            if (abs(b)==a or a==c) and b<0:continue
            out.append((a,b,c))
    assert sum(a==1 for a,b,c in out)==1
    return out


def form_inventory(d,X):
    """One row per proper reduced form; retain both conjugate classes."""
    w=6 if d==3 else 4 if d==4 else 2
    fs=reduced(d);allrows=[];primrows=[]
    for a,b,c in fs:
        count=[0]*(X+1);prim=[0]*(X+1)
        # 4a Q(x,y)=(2ax+by)^2+d*y^2.
        Y=isqrt(4*a*X//d)
        for y in range(-Y,Y+1):
            h=isqrt(4*a*X-d*y*y)
            lo=-((h+b*y)//(2*a));hi=(h-b*y)//(2*a)
            for x in range(lo,hi+1):
                n=a*x*x+b*x*y+c*y*y
                if n==0:continue
                assert 1<=n<=X
                count[n]+=1
                if gcd(x,y)==1:prim[n]+=1
        assert all(v%w==0 for v in count+prim)
        allrows.append([v//w for v in count]);primrows.append([v//w for v in prim])
    return fs,allrows,primrows


def character_inventory(d,X):
    """Independent multiplicative character + divisor sum + square inversion."""
    ps=sieve(X);chi=[1]*(X+1);chi[0]=0
    for p in ps:
        c=kronecker_prime(-d,p);t=p
        while t<=X:
            for n in range(t,X+1,t):chi[n]*=c
            t*=p
    a=[0]*(X+1)
    for n in range(1,X+1):
        if chi[n]:
            for k in range(n,X+1,n):a[k]+=chi[n]
    b=a[:]
    # a(n)=sum_{r^2|n} b(n/r^2); solve in ascending order.
    for n in range(1,X+1):
        assert b[n]>=0
        for r in range(2,isqrt(X//n)+1):b[n*r*r]-=b[n]
    return ps,chi,a,b


def row_exponent(R,S,p):
    kmax=min((R-1)//p,S-1)
    k=kmax;v=k*(k+1)//2;w=k*(k+1)*(2*k+1)//6
    return k*R*S-(R+p*S)*v+p*w


def finite_profile(d,R,K,ps):
    """Rectangular ordinary-jet inequality at one inert prime R.
    Returns a directed lower bound on sum chi(p)log(p)/p, not C1 itself.
    Uses the mathematical determinant lemma in the accompanying note.
    """
    assert R in ps and R>2 and kronecker_prime(-d,R)==-1
    assert R*R>d and 2<=K<=R;S=R//K;W=R*R*S
    T=I.make(2)*(I.make(R)*I.make(d).sqrt()).sqrt()
    U=I.make(R*S).ln()/R+I.make(R-1)/R*T.ln()+I.make(S-1)/R*I.make(R).ln()
    total=I.make(0);ram=I.make(0);loss=I.make(0);actual=I.make(0);inert=I.make(0)
    for p in ps:
        if p>R:break
        c=kronecker_prime(-d,p);v=I.make(p).ln();w=v/p
        total+=w;actual+=c*w
        if not c:ram+=w
        e=row_exponent(R,S,p)
        coefficient=F(1,p)-F(2*e,W)
        assert coefficient>=0
        loss+=I.make(coefficient.numerator)/coefficient.denominator*v
        if c==-1:inert+=2*I.make(e)/W*v
    bound=total-ram-2*U-2*loss
    assert inert.hi<=U.lo and actual.lo>=bound.hi
    return S,bound,actual,U


PREC=50
DN=Context(prec=PREC,rounding=ROUND_FLOOR);UP=Context(prec=PREC,rounding=ROUND_CEILING);N=Context(prec=PREC,rounding=ROUND_HALF_EVEN)
class I:
    def __init__(self,l,h):self.lo=l;self.hi=h;assert l<=h
    @staticmethod
    def make(x):return x if isinstance(x,I) else I(D(x),D(x))
    def __add__(a,b):
        b=I.make(b);return I(DN.add(a.lo,b.lo),UP.add(a.hi,b.hi))
    __radd__=__add__
    def __neg__(a):return I(a.hi.copy_negate(),a.lo.copy_negate())
    def __sub__(a,b):return a+-I.make(b)
    def __rsub__(a,b):return I.make(b)+-a
    def __mul__(a,b):
        b=I.make(b);p=[(x,y) for x in (a.lo,a.hi) for y in (b.lo,b.hi)]
        return I(min(DN.multiply(x,y) for x,y in p),max(UP.multiply(x,y) for x,y in p))
    __rmul__=__mul__
    def __truediv__(a,b):
        b=I.make(b);assert b.lo>0 or b.hi<0
        return a*I(DN.divide(D(1),b.hi),UP.divide(D(1),b.lo))
    def __rtruediv__(a,b):return I.make(b)/a
    def ln(a):
        assert a.lo>0
        return I(N.next_minus(N.ln(a.lo)),N.next_plus(N.ln(a.hi)))
    def exp(a):return I(N.next_minus(N.exp(a.lo)),N.next_plus(N.exp(a.hi)))
    def sqrt(a):
        assert a.lo>=0
        return I(D(0) if not a.lo else N.next_minus(N.sqrt(a.lo)),N.next_plus(N.sqrt(a.hi)))
    def show(a,places=12):
        q=D(1).scaleb(-places);return f'[{DN.quantize(a.lo,q)}, {UP.quantize(a.hi,q)}]'


def analytic_lower(t,steps=64):
    """C1 => positive Euler head => L(1) lower, no zero-free input.
    t=log q may itself be an interval. Choose a from upper t, at most 1/4.
    """
    t=I.make(t);assert t.lo>0
    a=I.make(min(D('0.25'),DN.divide(D(2),UP.add(t.hi,D(84)))))
    H=t*a/2+t*a*a/2-2*a*a.ln()+2*(1+a)*(1+a).ln()+41*a
    # zeta(2+2a) >= finite sum + integral from steps+1 to infinity.
    Z=I.make(0)
    for n in range(1,steps+1):Z+=(-(2+2*a)*I.make(n).ln()).exp()
    Z+=(-(1+2*a)*I.make(steps+1).ln()).exp()/(1+2*a)
    B=a/(1+a)*Z*(-H).exp()
    return a,B,t*B


def determinant_control(d,R,K):
    """Materialize small ordinary-jet determinants in the maximal order."""
    b,c=(1,(d+1)//4) if d%4 else (0,d//4)
    Z,O=(0,0),(1,0)
    def add(x,y):return x[0]+y[0],x[1]+y[1]
    def mul(x,y):return x[0]*y[0]-c*x[1]*y[1],x[0]*y[1]+x[1]*y[0]+b*x[1]*y[1]
    def con(x):return x[0]+b*x[1],-x[1]
    def norm(x):return x[0]**2+b*x[0]*x[1]+c*x[1]**2
    def scale(a,x):return a*x[0],a*x[1]
    def div(x,y):
        u,v=mul(x,con(y));n=norm(y);assert n>0 and u%n==v%n==0
        return u//n,v//n
    def power(x,n):
        z=O
        for _ in range(n):z=mul(z,x)
        return z
    assert kronecker_prime(-d,R)==-1 and R>2 and R*R>d
    u=next(u for u in range(1,R+1) if u**4>=R*R*d)
    v=next(v for v in range(1,R+1) if v**4*d>=R*R)
    nodes=[(x-b*y,2*y) for x in range(u) for y in range(v)][:R];assert len(nodes)==R
    S=R//K;slots=[(z,j) for z in nodes for j in range(S)]
    A=[[scale(comb(r,j)*factorial(j),mul(power(z,r-j),power(con(z),s))) if j<=r else Z for z,j in slots] for r in range(R) for s in range(S)]
    n=len(A);prev=O
    for k in range(n-1):
        i=next(i for i in range(k,n) if A[i][k]!=Z)
        A[k],A[i]=A[i],A[k]
        for i in range(k+1,n):
            for j in range(k+1,n):A[i][j]=div(add(mul(A[k][k],A[i][j]),scale(-1,mul(A[i][k],A[k][j]))),prev)
            A[i][k]=Z
        prev=A[k][k]
    Ndet=norm(A[-1][-1]);assert Ndet>0 and Ndet%R!=0
    for p in sieve(R):
        if kronecker_prime(-d,p)==-1:assert Ndet%p**(2*row_exponent(R,S,p))==0
    _,_,_,upper=finite_profile(d,R,K,sieve(R))
    assert (I.make(Ndet).ln()/(R*R*S)).hi<upper.lo
    print(f'  exact determinant D={d} R={R} dimension={n} norm_bits={Ndet.bit_length()} PASS')


def controls():
    checks=0
    for R in range(3,35):
        for S in range(1,R):
            for p in (2,3,5,7,11,13):
                assert row_exponent(R,S,p)==sum(min(r//p,S-1-s) for r in range(R) for s in range(S))
                checks+=1
    print(f'PASS: {checks} literal rectangular layer sums')
    for d,R,K in ((3,5,2),(4,3,2),(7,3,2),(15,7,2),(19,13,4),(23,5,2)):determinant_control(d,R,K)


def main():
    controls();X=20000
    for d in (3,4,15,19,23,67,163,179,211,227,251,283,307,331,10007):
        fs,aa,bb=form_inventory(d,X);ps,chi,a,b=character_inventory(d,X)
        ap=[sum(v) for v in zip(*aa)];bp=[sum(v) for v in zip(*bb)]
        assert ap==a and bp==b
        i=next(i for i,f in enumerate(fs) if f[0]==1)
        spl=[p for p in ps if chi[p]==1];principal=[p for p in spl if bb[i][p]>0]
        # Every split has two prime ideals; principal split has both in identity class.
        assert all(bb[i][p] in (0,2) for p in spl)
        assert all(b[p]==2 for p in spl)
        for p in ps:
            t=p;k=1
            while t<=X:
                assert b[t]==chi[p]**k+chi[p]**(k-1)
                t*=p;k+=1
        assert (len(fs)==1)==(len(principal)==len(spl)) # finite control on this sample only
        print(f'D={d} h={len(fs)} split={len(spl)} principal={len(principal)} nonprincipal={len(spl)-len(principal)} ideals={sum(a)} primitive={sum(b)}')
        if d in (163,307,331,10007):
            missing=I.make(0);principal_set=set(principal)
            for p in spl:
                if p not in principal_set:missing+=2*I.make(p).ln()/p
            print('  signed-profile correction:',missing.show())
        if d>=19:
            R=next(p for p in ps if p>=257 and p*p>d and chi[p]==-1)
            S,lower,actual,U=finite_profile(d,R,4,ps)
            print(f'  inert R={R} S={S} profile_lower={lower.show()} actual={actual.show()} determinant_upper={U.show()}')
        aa.clear();bb.clear()
    for t in (10,100,1000,10000):
        a,lower,norm=analytic_lower(t);print(f't={t} a={a.show()} L1_lower={lower.show()} tL1_lower={norm.show()}')
    print('PASS: complete ideal/primitive coefficient agreement through 20000; finite profiles; directed analytic transfer')

if __name__=='__main__':main()
