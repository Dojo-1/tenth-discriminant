#!/usr/bin/env python3
"""Exact joint arithmetic clock and moving analytic frame; no new Lean proof."""
from collections import defaultdict, Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import gcd, isqrt, factorial, prod
import json
from pathlib import Path
import sys
# Repository layout; local reproduction may instead supply Phase396 on PYTHONPATH.
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'phase396_tao'))
from phase396 import fundamental, chi_prime, beta, logs, root_lo, root_hi

B=20000
HS=(1,2,5,10,20)

def check(x,msg):
    if not x: raise AssertionError(msg)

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

def local_choices(d,p,k):
    ch=chi_prime(-d,p)
    if ch==1:return (-k,k)
    if ch==0 and k==1:return (1,) # self-conjugate ramified bit
    return ()

def shell(d,n):
    return prod(len(local_choices(d,p,k)) for p,k in factors(n))

def explicit_weave(d,X,reverse=False):
    # Sparse multigrading: each state records the entire prime-exponent support.
    primes=[p for p in range(2,X+1) if factors(p)==((p,1),)]
    if reverse:primes.reverse()
    states=[(1,())]
    for p in primes:
        new=[]
        for n,e in states:
            new.append((n,e));k=1;m=n*p
            while m<=X:
                for x in local_choices(d,p,k):new.append((m,tuple(sorted(e+((p,x),)))))
                k+=1;m*=p
        states=new
    return set(states)

def reduced_reference(B):
    # Different enumeration: actual reduced forms, not prime factorization.
    hs=Counter();short=Counter()
    for a in range(1,isqrt(B//3)+1):
        for b in range(-a+1,a+1):
            for c in range(a+int(b<0),(B+b*b)//(4*a)+1):
                if gcd(gcd(a,abs(b)),c)!=1:continue
                d=4*a*c-b*b
                hs[d]+=1
                if 4*a*a<d:short[d,a]+=1
    return hs,short

def packing():
    hs,ref=reduced_reference(B);stats=Counter();ex=Counter();best=None;examples=[]
    for d in range(3,B+1):
        if not fundamental(d):continue
        X=isqrt((d-1)//4);h=hs[d];full=axis=0
        for n in range(1,X+1):
            k=shell(d,n)
            check(k==ref[d,n],('shell',d,n,k,ref[d,n]))
            full+=k
            if len(factors(n))<=1:axis+=k
            stats['shell_checks']+=1
        check(axis<=full<=h,('packing',d,axis,full,h))
        stats['fields']+=1
        stats['strict_gain_fields']+=int(full>axis)
        stats['exact_class_count_fields']+=int(full==h)
        for H in HS:
            ex[H,'axis']+=int(axis>H)
            ex[H,'full']+=int(full>H)
        if best is None or full-axis>best['gain']:
            best=dict(d=d,h=h,X=X,axis=axis,full=full,gain=full-axis)
        if d in (3,4,7,8,23,163,427,1003,2003,10007,19999):examples.append(dict(d=d,h=h,X=X,axis=axis,full=full))
    checks=0
    for d in (23,47,71,163,427,1003,2003,10007,19999,best['d']):
        if not fundamental(d):continue
        X=isqrt((d-1)//4);A=explicit_weave(d,X);C=explicit_weave(d,X,True)
        check(A==C,('order',d))
        check(Counter(n for n,e in A)==Counter({n:shell(d,n) for n in range(1,X+1) if shell(d,n)}),('weave',d))
        flip=lambda e:tuple((p,-x if chi_prime(-d,p)==1 else x) for p,x in e)
        check({(n,flip(e)) for n,e in A}==A,('orientation',d))
        checks+=1
    return dict(B=B,**stats,examples=examples,best=best,orientation_and_order_controls=checks,exclusions={H:{k:ex[H,k] for k in ('axis','full')} for H in HS})

def triple_return():
    # omega^2-omega+6=0 in K=Q(sqrt(-23)). P_p=(p,omega-r_p).
    ps=(2,3,13);rs=(0,1,5);results={}
    check(all((r*r-r+6)%p==0 and chi_prime(-23,p)==1 for p,r in zip(ps,rs)),'split roots')
    for k in range(1,4):
        for S in combinations(range(3),k):
            n=prod(ps[i] for i in S);gen=[]
            for v in range(-isqrt(4*n//23),isqrt(4*n//23)+1):
                x=isqrt(4*n-23*v*v)
                if x*x!=4*n-23*v*v:continue
                for y in {x,-x}:
                    if (y-v)%2:continue
                    u=(y-v)//2
                    if all((u+v*rs[i])%ps[i]==0 for i in S):gen.append((u,v))
            check(bool(gen)==(k==3),('principal return',S,gen))
            results['*'.join(str(ps[i]) for i in S)]=sorted(gen)
    check((8,1) in results['2*3*13'],'generator')
    return dict(discriminant=-23,primes=ps,roots=rs,principal_generators=results)

def parity_clifford():
    # Actual D=-15 has precisely the two reduced primitive forms below.
    d=15;hs,ref=reduced_reference(d)
    check(hs[d]==2,'D=-15 class count')
    ps=(2,17,23)
    # None of these split primes is a principal norm u^2+uv+4v^2.
    for p in ps:
        check(chi_prime(-d,p)==1,'D=-15 splitting')
        for v in range(-isqrt(4*p//d),isqrt(4*p//d)+1):
            x=isqrt(4*p-d*v*v)
            check(x*x!=4*p-d*v*v or (x-v)%2!=0,'nonprincipal prime')
    states=list(product((0,1),repeat=3))
    even=[b for b in states if sum(b)%2==0];odd=[b for b in states if sum(b)%2]
    for k in (1,2):
        for S in combinations(range(3),k):
            marginal=lambda xs:Counter(tuple(b[i] for i in S) for b in xs)
            check(marginal(even)==marginal(odd),'pairwise marginal')
    # Real Clifford generators on the occupation cube; NOT ideal multiplication.
    def gamma(j,b):
        return (-1)**sum(b[:j]),tuple(x^(i==j) for i,x in enumerate(b))
    n=0
    for b in states:
        for i in range(3):
            a,c=gamma(i,b);z,e=gamma(i,c)
            check(a*z==1 and e==b,'Clifford square')
            check(sum(c)%2!=sum(b)%2,'class parity anticommutes')
            n+=2
            for j in range(i+1,3):
                x,c=gamma(i,b);y,e=gamma(j,c)
                u,c=gamma(j,b);v,f=gamma(i,c)
                check(e==f and x*y==-u*v,'Clifford anticommutator');n+=1
    return {'discriminant':-15,'class_number':2,'nonprincipal_split_primes':ps,
            'even_states':even,'odd_states':odd,'matching_marginal_sets':6,
            'principal_counts':[len(even),0],'clifford_checks':n,
            'scope':'real Clifford occupation diagnostic; no physical spin or change to ideal multiplication'}

def exp_hi(x):
    check(0<=x<=1,'exp range')
    return sum(x**j/factorial(j) for j in range(17))+x**17/factorial(17)/(1-x/F(18))

def analytic_constants():
    blo,bhi=beta();r=F(1,200);r0=F(1,10**8)
    check(bhi<4,'beta<4')
    check(sum(F(1,j*j) for j in range(1,8))>F(3,2),'zeta floor')
    check(F(32,7)<F(4,3)**6,'minimizer factor')
    check(26*r/(1-r)**2<F(1,6),'local Bessel')
    check(26*r0/(1-r0)**2<F(1,10**6),'principal Bessel')
    return {'beta_upper':float(bhi),'zeta_floor':1.5,'C_times_epsilon_upper':4,'local_negative_times_epsilon_upper':6}

def moving_margin(d,H,c):
    # Valid for real sigma=1-c/log(d) in [7/8,1), d>=200.
    l,u=logs(F(d));sq=root_lo(F(d),2)
    if d<200 or l<8*c:return None
    K=(4*exp_hi(c)+6*(H-1)*exp_hi(c/2))/c
    return F(3,2)-F(1,10**6)-K*u/sq

def moving_cutoff(H,c):
    lo,hi=199,200
    def accept(d):
        v=moving_margin(d,H,c);return v is not None and v>0
    while not accept(hi):hi*=2
    while hi-lo>1:
        mid=(lo+hi)//2
        if accept(mid):hi=mid
        else:lo=mid
    margin=moving_margin(hi,H,c)
    check(margin>0 and logs(F(hi))[0]>=8*c,'moving cutoff')
    # The *real* envelope is increasing for d>e^2; no need to assume
    # numerical bracket monotonicity or claim that this cutoff is optimal.
    return {'H':H,'c':str(c),'exclude_from':hi,'integer_ceiling':hi-1,'margin_decimal':float(margin),'exact_positive':True}

def main():
    result={'packing':packing(),'three_strand_return':triple_return(),'parity_clifford':parity_clifford(),'analytic_constants':analytic_constants(),
            'moving_cutoffs':[moving_cutoff(H,c) for c in (F(1),F(1,10),F(1,100)) for H in (1,10,100,1000)],
            'scope':'exact bounded checks and conditional paper derivation; no zero-free theorem, Lean build or physical spin claim'}
    print(json.dumps(result,indent=2))
if __name__=='__main__':main()
