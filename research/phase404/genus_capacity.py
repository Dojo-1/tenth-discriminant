#!/usr/bin/env python3
"""Genus-bucket norm packing and split-prime order gates; exact bounded controls."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt, prod
from pathlib import Path
import sys,json
sys.path[:0]=[str(Path(__file__).resolve().parent.parent/p) for p in ('phase396_tao','phase402_genus')]
from genus_cone import chi, signed_fundamental, represented_coprime, class_lower, PI_HI, power, forms

N=64; LIMIT=20000; HS=(1,2,5,10,20,50)

def check(x,m):
    if not x: raise AssertionError(m)

@lru_cache(None)
def factors(n):
    out=[];p=2
    while p*p<=n:
        k=0
        while n%p==0:n//=p;k+=1
        if k:out.append((p,k))
        p+=1
    if n>1:out.append((n,1))
    return tuple(out)

def discriminant_factors(D):
    fs=[p if p%4==1 else -p for p,k in factors(abs(D)) if p!=2]
    e=D//prod(fs)
    check(e in (1,-4,8,-8),'even block')
    if e!=1:fs.append(e)
    check(prod(fs)==D and all(signed_fundamental(x) for x in fs),'fundamental blocks')
    return fs

def decompositions(D):
    fs=discriminant_factors(D);ss=[]
    for mask in range(1,(1<<len(fs))-1):
        u=prod(v for i,v in enumerate(fs) if mask>>i&1)
        if u>1:ss.append((u,D//u))
    check(len(ss)==(1<<(len(fs)-1))-1,'genus size')
    return sorted(ss)

def prime_signature(D,p,fs):
    v=chi(D,p)
    if v<0:return None
    # Prime coefficient of genus L product: 2 times the sign for split,
    # one times the sign for ramified. The inverse prime has the same sign.
    a=tuple((chi(u,p)+chi(w,p))//(1+v) for u,w in fs)
    check(all(abs(x)==1 for x in a),'prime sign')
    return v,a

def occupation(D,n,fs,pc):
    sig=[1]*len(fs);mult=1
    for p,k in factors(n):
        r=pc[p]
        if r is None or (r[0]==0 and k>1):return None,0
        v,a=r;mult*=1+v
        sig=[x*y**k for x,y in zip(sig,a)]
    return tuple(sig),mult

def reduce_form(a,b,c):
    while True:
        k=(a-b)//(2*a)
        c+=k*b+k*k*a;b+=2*k*a
        if a>c:a,b,c=c,-b,a;continue
        if a==c and b<0:b=-b
        return a,b,c

# Independent roots of b^2 == -d (mod 4*n), not prime-factor enumeration.
ROOTS={}
for n in range(1,N+1):
    t=defaultdict(list)
    for b in range(-n+1,n+1):t[(-b*b)%(4*n)].append(b)
    ROOTS[n]=t

def root_classes(d,n):
    out=[]
    for b in ROOTS[n].get(d%(4*n),()):
        c=(b*b+d)//(4*n)
        if gcd(gcd(n,abs(b)),c)==1:out.append(reduce_form(n,b,c))
    return out

def prefix(ns,d):
    # Any two distinct selected ideals in the same genus bucket must meet
    # strict short-product guard. A singleton requires no pairwise guard.
    ns=sorted(ns);k=min(1,len(ns))
    while k<len(ns) and 4*ns[k-1]*ns[k]<d:k+=1
    return ns[:k]

def order_floor(d,p):
    r=0;m=1
    while 4*m<d:m*=p;r+=1
    return r

def round_g(x,g):return g*((x+g-1)//g)
def mass(b):return sum((F(1,n) for ns in b.values() for n in ns),F(0))

def field(d):
    D=-d;fs=decompositions(D);g=len(fs)+1;qs=forms(d);h=len(qs)
    sigs={q:tuple(chi(u,represented_coprime(q,d)) for u,w in fs) for q in qs}
    cnt=Counter(sigs.values());check(len(cnt)==g and set(cnt.values())=={h//g} and h%g==0,('genus sizes',d))
    primes=[p for p in range(2,N+1) if factors(p)==((p,1),)]
    pc={p:prime_signature(D,p,fs) for p in primes}
    buckets=defaultdict(list);oracle=defaultdict(list);shell_checks=0
    for n in range(1,N+1):
        sg,m=occupation(D,n,fs,pc);rr=root_classes(d,n)
        ref=Counter(sigs[q] for q in rr)
        check(ref==({sg:m} if m else {}),('norm signature',d,n,ref,sg,m));shell_checks+=1
        if m:
            buckets[sg].extend([n]*m);oracle[sg].extend(zip([n]*m,rr))
    X=isqrt((d-1)//4);short={k:[n for n in v if n<=X] for k,v in buckets.items()}
    combined={k:(v if v else buckets[k][:1]) for k,v in short.items()}
    adaptive={k:prefix(v,d) for k,v in buckets.items()}
    for k,v in adaptive.items():
        check(prefix(list(reversed(buckets[k])),d)==v,'order reversal')
        check(all(4*x*y<d for x,y in combinations(v,2)),('strict guard',d,k,v))
        classes=[q for _,q in oracle[k][:len(v)]]
        check(len(classes)==len(set(classes)),('class collision',d,k,v,classes))
        check(v[:len(combined[k])]==combined[k],('baseline selection',d,k))
    base=max(g,round_g(sum(map(len,short.values())),g))
    cap=g*max(1,max(map(len,short.values())))
    joint=g*max(1,max(map(len,adaptive.values())))
    order=0;oc=0
    for p,r in pc.items():
        if r is None or r[0]!=1:continue
        e=1 if all(x==1 for x in r[1]) else 2
        rmin=order_floor(d,p)
        order=max(order,g*((rmin+e-1)//e));oc+=1
        check(p**(e*(h//g))*4>=d,('split prime order bound',d,p,e,h,g))
    final=max(joint,order)
    check(base<=cap<=joint<=final<=h,('capacity',d,base,cap,joint,final,h))
    check(mass(adaptive)>=mass(combined),'ray mass')
    analytic=None
    if d<=1000:
        s=F(7,8);null=-PI_HI*power(d,-s/2)[1]/(s*(1-s))
        def floor(b):
            ns=[n for v in b.values() for n in v];return h*null+sum((class_lower(d,n,s)-null for n in ns),F(0))
        before=floor(combined);after=floor(adaptive)
        check(after>=before,'analytic floor monotonicity')
        analytic={'before':float(before),'after':float(after),'gain':after>before,'positive_before':before>0,'positive_after':after>0}
    return dict(d=d,h=h,g=g,short_count=sum(map(len,short.values())),base=base,cap=cap,joint=joint,order=order,final=final,shell_checks=shell_checks,order_checks=oc,combined_count=sum(map(len,combined.values())),adaptive_count=sum(map(len,adaptive.values())),mass_before=str(mass(combined)),mass_after=str(mass(adaptive)),analytic=analytic)

def main():
    # D=-20: principal norm-five primitive ideal (sqrt(-5)), at equality.
    check(root_classes(20,1)==root_classes(20,5)==[(1,0,5)],'strict boundary counterexample')
    check(prefix([1,5],20)==[1],'reject equality')
    # A toy exhaustive optimization check: sorted prefix is best among
    # all subsets satisfying the strict pair-product gate.
    import itertools
    toy=0
    for ns in itertools.combinations_with_replacement(range(1,8),5):
        for d in (5,20,41,97,197):
            a=prefix(ns,d);best=max((len(v),sum((F(1,n) for n in v),F(0))) for k in range(6) for v in combinations(ns,k) if all(4*x*y<d for x,y in combinations(v,2)))
            check(best==(len(a),sum((F(1,n) for n in a),F(0))),'prefix optimality');toy+=1
    rows=[field(d) for d in range(5,LIMIT+1) if signed_fundamental(-d)]
    ex={H:{k:sum(r[k]>H for r in rows) for k in ('base','cap','joint','final')} for H in HS}
    aa=[r['analytic'] for r in rows if r['analytic'] is not None]
    report=dict(limit=LIMIT,norm_limit=N,fields=len(rows),shell_checks=sum(r['shell_checks'] for r in rows),order_checks=sum(r['order_checks'] for r in rows),toy_checks=toy,genus_capacity_gain=sum(r['cap']>r['base'] for r in rows),adaptive_capacity_gain=sum(r['joint']>r['cap'] for r in rows),order_gain=sum(r['final']>r['joint'] for r in rows),ray_gain=sum(r['adaptive_count']>r['combined_count'] for r in rows),exclusions=ex,best=max(rows,key=lambda r:r['final']-r['base']),analytic={'checks':len(aa),'gains':sum(a['gain'] for a in aa),'positive_before':sum(a['positive_before'] for a in aa),'positive_after':sum(a['positive_after'] for a in aa)},rows=rows)
    print(json.dumps(report,indent=2))
if __name__=='__main__':main()
