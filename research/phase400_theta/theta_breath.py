#!/usr/bin/env python3
"""Class-resolved theta sign certificates; all acceptance checks use rational arithmetic."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import factorial, isqrt
from pathlib import Path
import json,sys
ROOT=Path(__file__).resolve().parent.parent
sys.path[:0]=[str(ROOT/p) for p in ('phase396_tao','phase397_simultaneum','phase399_spectral')]
from phase396 import logs,root_lo
from simultaneum import factors
from spectral import cutoff as previous_cutoff
PI=F(22,7); DEN=10**14
MS=(4,8,16,32,64,128,256,512,1024)
HS=(1,10,100,1000)
CS=(F(1),F(1,10),F(1,100),F(3,1000))

def up(x):return F(-(-x.numerator*DEN//x.denominator),DEN)
def down(x):return F(x.numerator*DEN//x.denominator,DEN)
@lru_cache(None)
def log_bounds(n):
    a,b=logs(F(n));return down(a),up(b)

def exp_upper(x):
    assert x>=0
    k=max(1,-(-x.numerator//x.denominator)); z=x/k
    assert z<=1
    r=sum(z**j/factorial(j) for j in range(17))+z**17/factorial(17)/(1-z/18)
    return up(up(r)**k)

@lru_cache(None)
def squares(M):return sum((down(F(1,k*k)) for k in range(1,M+1)),F(0))

# Known distinct primitive class counts P; total reciprocal norms S.
# All chosen classes retain M rational multiples, including their primitive ideal.
def costs(d,H,M,P,reciprocal,c,kind='log'):
    assert 1<=P<=H and reciprocal>=1 and M>=1
    if d<200:return None
    lo,hi=log_bounds(d); q=root_lo(F(d),2)
    if kind=='log':
        eps=c/lo
        if eps>F(1,2):return None
        pref=PI*exp_upper(c/2)*hi/(c*q*(1-eps))
    elif kind=='sqrt':
        # eps = c*H/sqrt(d); coefficient pi/(c*H) after cancellation.
        eps=c*H/q
        if eps>F(1,2):return None
        pref=PI*exp_upper(eps*hi/2)/(c*H*(1-eps))
    else:raise ValueError(kind)
    gain=exp_upper(eps*log_bounds(1+2*M)[1])
    # Compare independently optimized per-class scales and one common scale.
    penalty=pref*(H-P+P*gain)
    return squares(M)*reciprocal-penalty

def threshold(H,c,P=1,reciprocal=F(1),dmin=200,kind='log'):
    def best(d):
        return max(((v,M) for M in MS if (v:=costs(d,H,M,P,reciprocal,c,kind)) is not None),default=(F(-1),0))
    lo,hi=dmin-1,dmin
    while best(hi)[0]<=0:hi*=2
    while hi-lo>1:
        m=(lo+hi)//2
        if best(m)[0]>0:hi=m
        else:lo=m
    v,M=best(hi);assert v>0 and costs(hi,H,M,P,reciprocal,c,kind)==v
    return {'exclude_or_force_from':hi,'integer_ceiling_if_zero_free':hi-1,'M':M,'margin':float(v),'margin_exact_positive':True}

def occupation(sig,X):
    # Only smooth primitive ideals with known supporting primes; ramified p once.
    P=0;S=F(0);hist={}
    for n in range(1,X+1):
        w=1
        for p,k in factors(n):
            v=sig.get(p,-1)
            if v==1:w*=2
            elif v==0 and k==1:pass
            else:w=0;break
        if w:hist[n]=w;P+=w;S+=F(w,n)
    return P,S,hist

def main():
    uniform=[]
    for c in CS:
        for H in HS:
            row=threshold(H,c); old=previous_cutoff(H,c)['new']
            uniform.append(dict(H=H,c=str(c),phase399=old,**row))
    proximity=[dict(H=H,k=str(k),**threshold(H,k,kind='sqrt')) for k in (F(2),F(21,10),F(5,2)) for H in HS]
    branches=[];X=64;guard=4*X*X+1;ps=(2,3,5,7);c=F(1,10)
    for ss in product((-1,0,1),repeat=4):
        P,S,hist=occupation(dict(zip(ps,ss)),X)
        for H in (10,100,1000):
            if P>H:row={'kind':'packing','integer_ceiling_if_zero_free':guard-1}
            else:row={'kind':'conditional sign',**threshold(H,c,P,S,guard)}
            branches.append(dict(signature=ss,P=P,reciprocal=str(S),H=H,**row))
    print(json.dumps({'scope':'exact rational sufficient thresholds; classical theta identities external; no zero-free theorem','uniform':uniform,'proximity':proximity,'branches':branches,'signature_primes':ps,'norm_guard':guard,'M_grid':MS},indent=2))

if __name__=='__main__':main()
