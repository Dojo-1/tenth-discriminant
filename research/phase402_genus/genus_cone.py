#!/usr/bin/env python3
"""Exact rational genus-moment interval certificate, not a Lean theorem."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import gcd,isqrt,prod
from pathlib import Path
from collections import Counter
import sys,json
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'phase396_tao'))
from phase396 import forms, fundamental, chi_prime, norm_count

DEN=10**14
PI_LO=F(314159,100000); PI_HI=F(22,7)
SS=(F(1,2),F(7,8),F(15,16))

def check(ok,msg):
    if not ok: raise AssertionError(msg)

@lru_cache(None)
def power(x,s):
    """Outward dyadic-exponent power brackets on a positive rational base."""
    x,s=F(x),F(s); p,q=s.numerator,s.denominator
    check(x>0 and q&(q-1)==0,'positive base, dyadic exponent')
    a=x**p*DEN**q
    z=a.numerator//a.denominator
    k=q
    while k>1: z=isqrt(z);k//=2
    check(z**q*a.denominator<=a.numerator<(z+1)**q*a.denominator,'root bracket')
    return F(z,DEN),F(z+1,DEN)

def scale(a,b):
    lo,hi=b
    return (a*lo,a*hi) if a>=0 else (a*hi,a*lo)
def mul(a,b):
    v=[x*y for x in a for y in b];return min(v),max(v)

def signed_fundamental(D):
    if D in (0,1):return False
    sqfree=lambda n: all(n%(k*k) for k in range(2,isqrt(n)+1))
    return (D%4==1 and sqfree(abs(D))) or (D%4==0 and D//4%4 in (2,3) and sqfree(abs(D//4)))

@lru_cache(None)
def chi(D,n):
    check(n>=1,'positive argument')
    v=1;p=2
    while p*p<=n:
        while n%p==0:v*=chi_prime(D,p);n//=p
        p+=1
    return v*chi_prime(D,n) if n>1 else v

def genus_factors(d):
    # Each nontrivial genus factorization uniquely has one positive and one negative factor.
    return [(u,-d//u) for u in range(2,d+1) if d%u==0 and signed_fundamental(u) and signed_fundamental(-d//u) and gcd(u,d//u)==1]

def represented_coprime(Q,d):
    a,b,c=Q
    # Existence follows from primitivity and CRT; fail closed if bounded search fails.
    for r in range(1,33):
        for u,v in ((u,r) for u in range(r+1)):
            for x,y in ((u,v),(v,u)):
                n=a*x*x+b*x*y+c*y*y
                if n>0 and gcd(n,d)==1:return n
    raise AssertionError(('represented coprime witness',Q,d))

@lru_cache(None)
def l_interval(D,s,N0=512):
    """Exact summation by parts + centered periodic primitive tail.
    N is a multiple of q. A(t)=sum_{N<n<=t}chi(n), periodic of mean mu.
    B(t)=int_N^t(A(u)-mu)du is bounded and periodic. The tail differs
    from mu*N^-s by at most s*sup|B|*N^(-s-1).
    """
    q=abs(D);check(signed_fundamental(D),'nontrivial fundamental character')
    period=[chi(D,j) for j in range(1,q+1)]
    check(sum(period)==0,'period sum')
    A=[0]
    for v in period:A.append(A[-1]+v)
    mu=F(sum(A[:-1]),q);B=F(0);C=F(0)
    for a in A[:-1]:
        B+=a-mu;C=max(C,abs(B))
    check(B==0,'centered period')
    N=q*((N0+q-1)//q);lo=hi=F(0)
    for n in range(1,N+1):
        c=period[(n-1)%q]
        if c:
            x,y=scale(c,power(n,-s));lo+=x;hi+=y
    tlo,thi=scale(mu,power(N,-s));err=s*C*power(N,-s-1)[1]
    return lo+tlo-err,hi+thi+err

@lru_cache(None)
def zeta_lower(s):
    check(s>1,'zeta positive series domain')
    return sum((power(n,-s)[0] for n in range(1,129)),F(0))+power(129,1-s)[0]/(s-1)

@lru_cache(None)
def class_lower(d,a,s):
    """Matched max of finite-ray Phase400 and full-ray Phase401 lower bounds.
    Gamma(s)>=1; all power brackets outward. No use of genus moments here.
    """
    e=1-s;pref=PI_HI*power(d,-s/2)[1]/(s*e)
    ray=power(a,-s)[0]
    best=-pref
    for M in (1,4,16,64):
        gain=ray*sum((power(m,-2*s)[0] for m in range(1,M+1)),F(0))
        best=max(best,gain-pref*power(1+2*M,e)[1])
    if s>F(1,2):
        invsqrt=power(d,F(-1,2))[1]; T=2*a*invsqrt
        cost=PI_HI*invsqrt/e*power(F(d)/(4*PI_LO*a),e)[1]*(1+e/(s-F(1,2))+e*T/s)
        best=max(best,ray*zeta_lower(2*s)-cost)
    return best

def cone_floor(signatures,intervals):
    """Robust mass floor using all known real genus moments, no solver/oracle."""
    individual=max([F(0)]+[max(l,-u) for l,u in intervals])
    joint=max([F(0)]+[sum((scale(-c,I)[0] for c,I in zip(row,intervals)),F(0)) for row in signatures])
    check(joint>=individual or len(signatures)>2,'single genus character')
    # Different valid inequalities: retain both even for interval uncertainty.
    return individual,max(individual,joint)

def field(d):
    qs=forms(d);h=len(qs);fs=genus_factors(d)
    ns=[represented_coprime(Q,d) for Q in qs]
    S=[tuple(chi(u,n) for u,v in fs) for n in ns]
    check(all(abs(c)==1 for row in S for c in row),'genus sign')
    counts=Counter(S);g=len(fs)+1
    check(len(counts)==g and len(set(counts.values()))==1,'genus cosets')
    columns=list(zip(*[(1,)+r for r in S]))
    check(all(sum(x*y for x,y in zip(a,b))==(h if i==j else 0) for i,a in enumerate(columns) for j,b in enumerate(columns)),'character orthogonality')
    coeff=0
    for n in range(1,33):
        rr=[norm_count(q,n)//2 for q in qs]
        check(all(2*r==norm_count(q,n) for r,q in zip(rr,qs)),'unit factor')
        for j,(u,v) in enumerate(fs):
            target=sum(chi(u,k)*chi(v,n//k) for k in range(1,n+1) if n%k==0)
            check(sum(r*s[j] for r,s in zip(rr,S))==target,('genus coefficient',d,n,u,v))
            coeff+=1
    rows=[]
    for s in SS:
        lower=[class_lower(d,q[0],s) for q in qs];base=sum(lower,F(0));moments=[]
        for j,(u,v) in enumerate(fs):
            a,b=mul(l_interval(u,s),l_interval(v,s))
            off=sum(l*r[j] for l,r in zip(lower,S))
            moments.append((a-off,b-off))
        single,joint=cone_floor(list(counts),moments)
        # Metamorphic: row permutations, factor swap; exact interval arithmetic.
        check(cone_floor(list(reversed(list(counts))),moments)==(single,joint),'coset order')
        check(all(mul(l_interval(u,s),l_interval(v,s))==mul(l_interval(v,s),l_interval(u,s)) for u,v in fs),'factor order')
        rows.append(dict(s=str(s),base=float(base),single=float(base+single),joint=float(base+joint),gain_exact=joint>0,joint_extra=joint>single,positive_before=base>0,positive_after=base+joint>0,margin_exact=str(base+joint),interval_width_max=float(max(b-a for a,b in moments))))
    return dict(d=d,h=h,genus=g,factors=fs,coefficient_checks=coeff,rows=rows)

def controls():
    # Sharp joint constraint in V4; zero information and constant-shift controls.
    S=[(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]
    check(cone_floor(S,[(F(1),F(1)),(F(1),F(1)),(F(-1),F(-1))])==(1,3),'V4 joint witness')
    check(cone_floor(S,[(F(-1),F(1))]*3)==(0,0),'uninformative intervals')
    # Wrong signed factor at D=-15 contradicts the exact n=1 coefficient.
    check(chi(5,1)*chi(-3,1)==1 and -chi(5,1)*chi(-3,1)!=1,'sign control')
    # Full character moment vector recovered from a nonnegative abstract mass.
    tests=0
    for r in product(range(4),repeat=4):
        ms=[sum(x*row[j] for x,row in zip(r,S)) for j in range(3)]
        lo,hi=cone_floor(S,[(F(x),F(x)) for x in ms]);check(hi==sum(r)-4*min(r),'sharp cone')
        tests+=1
    return tests

def main():
    rows=[field(d) for d in range(5,1001) if fundamental(d) and genus_factors(d)]
    flat=[dict(d=r['d'],h=r['h'],genus=r['genus'],**v) for r in rows for v in r['rows']]
    out=dict(scope='exact rational interval certificates assuming classical genus factorization and theta identities; finite actual-field diagnostics',fields=len(rows),coefficient_checks=sum(r['coefficient_checks'] for r in rows),evaluations=len(flat),improved=sum(r['gain_exact'] for r in flat),joint_extra=sum(r['joint_extra'] for r in flat),positive_before=sum(r['positive_before'] for r in flat),positive_after=sum(r['positive_after'] for r in flat),new_positive=sum(r['positive_after'] and not r['positive_before'] for r in flat),max_genus=max(r['genus'] for r in rows),abstract_cone_controls=controls(),best_gain=max(flat,key=lambda r:r['joint']-r['base']),rows=rows)
    print(json.dumps(out,indent=2))
if __name__=='__main__':main()
