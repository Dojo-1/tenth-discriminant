"""Exact local row-change and selected-minor controls in maximal-order coordinates.
Finite tests, not proofs of the universal lemmas in SAME_MINOR.md.
"""
from itertools import combinations
from math import comb
from random import Random

ZERO,ONE=(0,0),(1,0)


def add(a,b):return a[0]+b[0],a[1]+b[1]
def scale(k,a):return k*a[0],k*a[1]
def sub(a,b):return add(a,scale(-1,b))
def mul(c,a,b):return a[0]*b[0]-c*a[1]*b[1],a[0]*b[1]+a[1]*b[0]+a[1]*b[1]
def conj(a):return a[0]+a[1],-a[1]
def norm(c,a):return a[0]**2+a[0]*a[1]+c*a[1]**2

def pw(c,a,n):
    z=ONE
    while n:
        if n&1:z=mul(c,z,a)
        n//=2;a=mul(c,a,a)
    return z


def exact_div(c,a,b):
    x,y=mul(c,a,conj(b));n=norm(c,b)
    assert n>0 and x%n==0 and y%n==0
    return x//n,y//n


def det(c,a):
    a=[row[:] for row in a];N=len(a);prev=ONE;sign=1
    for k in range(N-1):
        pivot=next((i for i in range(k,N) if a[i][k]!=ZERO),None)
        if pivot is None:return ZERO
        if pivot!=k:a[k],a[pivot]=a[pivot],a[k];sign=-sign
        for i in range(k+1,N):
            for j in range(k+1,N):
                a[i][j]=exact_div(c,sub(mul(c,a[k][k],a[i][j]),mul(c,a[i][k],a[k][j])),prev)
            a[i][k]=ZERO
        prev=a[k][k]
    return scale(sign,a[-1][-1]) if N else ONE


def mp(c,a,b):
    out={}
    for (r,s),x in a.items():
        for (u,v),y in b.items():
            k=r+u,s+v;out[k]=add(out.get(k,ZERO),mul(c,x,y))
    return {k:x for k,x in out.items() if x!=ZERO}


def pp(c,a,n):
    z={(0,0):ONE}
    for _ in range(n):z=mp(c,z,a)
    return z


def digit(i,p):
    a=b=0;k=1
    while i:
        i,d=divmod(i,p*p);a+=k*(d%p);b+=k*(d//p);k*=p
    return a,b


def tower(s,p):
    z=0
    while s:s//=p*p;z+=s
    return z


def jet(c,P,z,j):
    out=ZERO
    for (r,s),a in P.items():
        if j<=r:out=add(out,scale(comb(r,j),mul(c,a,mul(c,pw(c,z,r-j),pw(c,conj(z),s)))))
    return out


def factor_type(c,p):
    roots=sum((x*x-x+c)%p==0 for x in range(p))
    return ('inert','ramified','split')[roots]


def row(c,K,R,r,s,p,kind):
    if kind=='inert':
        a=r//p if p>=K else min(r//p,(R-1-r-K*s)//(K-p))
        b=(r-p*a)//p**3 if p<K else 0
        z=pp(c,{(p,0):ONE,(0,1):(-1,0)},a)
        h=pp(c,{(p*p,0):ONE,(1,0):(-1,0)},p*b)
        z=mp(c,mp(c,z,h),{(r-p*a-p**3*b,0):ONE})
        for i in range(s):z=mp(c,z,{(0,1):ONE,(0,0):scale(-1,digit(i,p))})
        e=a+b+tower(s,p)
    elif kind=='split':
        z={(r,0):ONE};e=0
        for i in range(s):z=mp(c,z,{(0,1):ONE,(0,0):(-i,0)})
        v=s
        while v:v//=p;e+=v
    else:z={(r,s):ONE};e=0
    assert z[(r,s)]==ONE and all((u,v)<=(r,s) and u+K*v<R for u,v in z)
    return z,e


def controls():
    rng=Random(331);entry_checks=minor_checks=nonzero=cap_checks=0
    for D,p,K,S,J in [(19,2,3,5,4),(7,3,3,3,4),(19,13,3,3,5),(7,2,2,6,5),(19,5,3,5,6),(7,7,3,3,4),(19,19,3,3,4)]:
        c=(D+1)//4;kind=factor_type(c,p);R=K*S
        rows=sorted((r,s) for s in range(S) for r in range(R-K*s));M=len(rows)
        nodes=[(i,j) for i in range(-2,3) for j in range(-2,3)]
        slots=[(z,j) for z in nodes for j in range(J)]
        P,E=zip(*(row(c,K,R,r,s,p,kind) for r,s in rows))
        original=[{(r,s):ONE} for r,s in rows]
        # For split primes test both retained and removed primary column prices.
        for kept in ((True,False) if kind=='split' else (True,)):
            vals=[[scale(p**(j//p) if kept else 1,jet(c,f,z,j)) for z,j in slots] for f in original]
            changed=[[scale(p**(j//p) if kept else 1,jet(c,f,z,j)) for z,j in slots] for f in P]
            for i,e in enumerate(E):
                for v in changed[i]:
                    assert all(x%p**e==0 for x in v);entry_checks+=1
            for _ in range(3):
                sel=sorted(rng.sample(range(len(slots)),M));d=det(c,[[r[j] for j in sel] for r in vals]);f=det(c,[[r[j] for j in sel] for r in changed]);assert d==f
                exponent=sum(E)+(sum(slots[j][1]//p for j in sel) if kind=='split' and kept else 0)
                assert norm(c,d)%p**(2*exponent)==0
                minor_checks+=1;nonzero+=d!=ZERO
                if kind=='split' and not kept:
                    priced=det(c,[[scale(p**(slots[j][1]//p),r[j]) for j in sel] for r in vals])
                    assert priced==scale(p**sum(slots[j][1]//p for j in sel),d);cap_checks+=1
        print('D,p,K,S,J,kind:',D,p,K,S,J,kind)
    assert nonzero>0
    # Inertness and primary column scaling really are necessary for the Frobenius row.
    assert factor_type(2,2)=='split' and any(v%2 for v in sub(pw(2,(0,1),2),conj((0,1))))
    assert jet(5,{(2,0):ONE,(0,1):(-1,0)},(0,1),2)==ONE
    # The ramified ring is not the inert residue field.
    assert factor_type(5,19)=='ramified' and any(v%19 for v in sub(pw(5,(0,1),19),conj((0,1))))
    # Bottom-order bound for arbitrary nonprefix selections (all subsets).
    subsets=0
    for n,J in ((2,4),(3,3)):
        orders=list(range(J))*n
        for M in range(1,len(orders)+1):
            T,b=divmod(M,n)
            for p in (2,3,5):
                B=n*sum(j//p for j in range(T))+b*(T//p)
                costs=[sum(orders[i]//p for i in sel) for sel in combinations(range(len(orders)),M)]
                assert min(costs)==B;subsets+=len(costs)
    print('PASS:',entry_checks,'priced entries;',minor_checks,'same-minor identities;',nonzero,'nonzero minors;',cap_checks,'cap identities;',subsets,'bottom-order selections')

if __name__=='__main__':controls()
