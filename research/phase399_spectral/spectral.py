#!/usr/bin/env python3
"""Class-resolved conditional sign certificates; all acceptance arithmetic exact."""
from fractions import Fraction as F
from math import gcd,isqrt,factorial
from collections import Counter,defaultdict
from itertools import product
from functools import lru_cache
from pathlib import Path
import sys,json
ROOT=Path(__file__).resolve().parent.parent
sys.path[:0]=[str(ROOT/'phase396_tao'),str(ROOT/'phase397_simultaneum')]
from phase396 import beta,logs,root_lo,fundamental
from simultaneum import shell,factors,exp_hi,moving_cutoff
A=F(41,25); C=F(13,4); B=F(157,48); DELTA=F(1,10**6)

def constants():
    bu=beta()[1]
    # Log convexity interpolates beta*2^(-2eps) between its endpoints.
    assert F(22,7)<C and bu**4<2*C**4
    zlo=sum(F(1,k*k) for k in range(1,11))+F(1,11)
    assert zlo>A
    k=C/(F(7,8)*A)
    assert k<sum(F(6,7)**j/factorial(j) for j in range(9))
    r=F(1,200);r0=F(1,10**8)
    assert 26*r/(1-r)**2<F(1,6) and 26*r0/(1-r0)**2<DELTA
    assert B==C+F(1,48)
    return dict(beta_upper=float(bu),zeta_lower=float(zlo),ratio=float(k),C=str(C),B=str(B))

@lru_cache(None)
def costs(d,c):
    l,u=logs(F(d)); sq=root_lo(F(d),2)
    if d<200 or l<8*c:return None
    t=u/(c*sq); ec=exp_hi(c); eh=exp_hi(c/2)
    E=eh/(6*sq); N=C*eh*t+E
    assert N<=B*eh*t
    return C*ec*t,N,E,4*ec*t,6*eh*t

def base(d,H,c):
    v=costs(d,c)
    if v is None:return None
    P,N,E,oldP,oldN=v
    return A-DELTA-P-(H-1)*N

def cutoff(H,c):
    lo,hi=199,200
    def accept(d):
        x=base(d,H,c);return x is not None and x>0
    while not accept(hi):hi*=2
    while hi-lo>1:
        m=(lo+hi)//2
        if accept(m):hi=m
        else:lo=m
    assert accept(hi)
    old=moving_cutoff(H,c)['integer_ceiling']
    assert hi-1<=old
    return dict(H=H,c=str(c),old=old,new=hi-1,margin=float(base(hi,H,c)))

def histogram(DMAX):
    # Direct reduced form oracle, independent of prime-factorized shell counts.
    out=defaultdict(Counter)
    for a in range(1,isqrt(DMAX//3)+1):
        for b in range(-a+1,a+1):
            for z in range(a+int(b<0),(DMAX+b*b)//(4*a)+1):
                if gcd(gcd(a,abs(b)),z)==1:
                    d=4*a*z-b*b
                    out[d][a]+=1
    return out

def gains(hist,v):
    P,N,E,_,_=v
    return sum((m*max(F(0),A/a-P-E+N) for a,m in hist.items() if a>1),F(0))

def run(DMAX=20000):
    c=F(1,10);hs=(10,20,50,100);stats={H:Counter() for H in hs}
    oracle=histogram(DMAX);tot=Counter();examples=[];best=None
    for d in range(200,DMAX+1):
        if not fundamental(d):continue
        X=isqrt((d-1)//4);h=sum(oracle[d].values());v=costs(d,c);assert v is not None
        short={a:shell(d,a) for a in range(1,X+1)}
        assert all(m==oracle[d][a] for a,m in short.items());assert short[1]==1
        tot['fields']+=1;tot['shells']+=X
        axis={a:m for a,m in short.items() if len(factors(a))<=1}
        p=sum(short.values());assert p<=h
        g0=gains(axis,v);g1=gains(short,v);g2=gains(oracle[d],v)
        assert 0<=g0<=g1==g2
        tot['positive_joint_gain']+=int(g1>0);tot['strict_gain_over_axis']+=int(g1>g0);tot['full_oracle_extra']+=int(g2>g1)
        if best is None or g1-g0>best[0]:best=(g1-g0,d,h,g0,g1,g2)
        P,N,E,oldP,oldN=v
        for H in hs:
            s=stats[H]
            if p>H:s['packing']+=1;continue
            s['after_packing']+=1
            old=F(3,2)-DELTA-oldP-(H-1)*oldN;new=base(d,H,c)
            assert new>=old
            s['old_sign']+=int(old>0);s['refined_sign']+=int(new>0)
            s['axis_sign']+=int(new+g0>0);s['joint_sign']+=int(new+g1>0)
            if h<=H:
                s['actual_h_le_H']+=1;s['full_form_sign_on_h_le_H']+=int(new+g2>0)
            if new+g1>0 and old<=0 and len(examples)<10:examples.append(dict(d=d,h=h,H=H,old=float(old),refined=float(new),joint=float(new+g1)))
    return dict(range=[200,DMAX],c=str(c),totals=dict(tot),comparisons=stats,examples=examples,best_composite_gain=dict(d=best[1],h=best[2],axis=float(best[3]),joint=float(best[4]),oracle=float(best[5]),extra=float(best[0])))

def signature_branches():
    # Fixed finite signature, independent of unknown class number and d.
    primes=(2,3,5,7); X=256; dmin=4*X*X+1; c=F(1,10)
    rows=[]
    for signs in product((-1,1),repeat=len(primes)):
        sig=dict(zip(primes,signs)); hist={1:1}
        for n in range(2,X+1):
            fs=factors(n)
            if all(sig.get(p)==1 for p,k in fs):hist[n]=2**len(fs)
        packed=sum(hist.values())
        for H in (100,1000):
            uniform=cutoff(H,c)['new']
            if packed>H:
                rows.append(dict(signature=signs,H=H,packed=packed,kind='packing',ceiling=dmin-1,uniform=uniform));continue
            def margin(d):return base(d,H,c)+gains(hist,costs(d,c))
            lo,hi=dmin-1,max(dmin,uniform+1)
            assert margin(hi)>0
            while hi-lo>1:
                m=(lo+hi)//2
                if margin(m)>0:hi=m
                else:lo=m
            assert margin(hi)>0 and hi-1<=max(uniform,dmin-1)
            rows.append(dict(signature=signs,H=H,packed=packed,kind='conditional sign',ceiling=hi-1,uniform=uniform,margin=float(margin(hi))))
    return dict(primes=primes,norm_budget=X,dmin=dmin,c=str(c),rows=rows)

if __name__=='__main__':
    out=dict(constants=constants(),cutoffs=[cutoff(h,c) for c in (F(1),F(1,10),F(1,100)) for h in (1,10,100,1000)],finite=run(),branches=signature_branches(),scope='conditional paper bounds and exact finite certificates; no new Lean proof')
    print(json.dumps(out,indent=2))
