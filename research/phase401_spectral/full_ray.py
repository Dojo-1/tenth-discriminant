#!/usr/bin/env python3
"""All-ray theta lower envelope; exact rational threshold certificates."""
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
import sys,json
ROOT=Path(__file__).resolve().parent.parent
sys.path[:0]=[str(ROOT/p) for p in ('phase396_tao','phase397_simultaneum','phase399_spectral','phase400_theta')]
from phase396 import root_lo, logs
from theta_breath import exp_upper,up,down,occupation,threshold as old_threshold

# Machin pi = 16 atan(1/5)-4 atan(1/239), alternating brackets.
def atan_bounds(x,N=16):
    z=sum(((-1)**j*x**(2*j+1)/F(2*j+1) for j in range(N)),F(0))
    y=z+(-1)**N*x**(2*N+1)/F(2*N+1)
    return min(y,z),max(y,z)
a,b=atan_bounds(F(1,5)); c,d=atan_bounds(F(1,239))
PI_LO,PI_HI=down(16*a-4*d),up(16*b-4*c)
assert F(314159265358979,10**14)==PI_LO and PI_HI-PI_LO==F(1,10**14)
# Classical Basel sum; use outward rational lower bound.
Z2_LO=PI_LO**2/6
GAMMA_LO=F(577,1000) # Phase396/400 rational Euler-constant lower certificate.
from phase396 import GAMMA_LO as prior_gamma
assert prior_gamma>GAMMA_LO

@lru_cache(None)
def log_hi(x):return up(logs(F(x))[1])

# P distinct classes, one primitive representative norm for each. May repeat norms.
# For a ray T=2*n/sqrt(d), missing-integral upper uses Gaussian integral.
# Other classes T=1. Gamma(1-eps)>=exp(gamma*eps) by Jensen on log X, X~Exp(1).
def margin(d,H,k,ns):
    assert 1<=len(ns)<=H and all(n>=1 for n in ns)
    if d<200*max(ns) or (len(ns)>1 and d<=4*max(ns)**2) or (H>len(ns) and d<1024):return None
    q=root_lo(F(d),2);e=k*H/q
    if e>=F(1,2):return None
    s=1-e
    # With d>=200*n the exponent log(d/(4*pi*n))-gamma_lo>2.
    # Its monotonicity in d is established on the real envelope, not rounded values.
    assert logs(F(d)/(4*PI_HI*max(ns)))[0]-GAMMA_LO>2
    cost=F(0)
    for n in ns:
        t=2*n/q
        exponent=log_hi(F(d)/(4*PI_LO*n))-GAMMA_LO
        cost+=exp_upper(e*exponent)*(1+e/(s-F(1,2))+e*t/s)
    if H>len(ns):
        assert logs(F(d))[0]/2-logs(2*PI_HI)[1]-GAMMA_LO>1
        exponent=log_hi(F(d))/2-down(logs(2*PI_LO)[0])-GAMMA_LO
        assert exponent>0
        cost+=(H-len(ns))*exp_upper(e*exponent)/s
    return Z2_LO*sum((F(1,n) for n in ns),F(0))-PI_HI*cost/(k*H)

def threshold(H,k,ns=(1,)):
    # Asymptotic guard: no search for a sufficient certificate below limit.
    S=sum((F(1,n) for n in ns),F(0))
    if k*Z2_LO*S<=PI_HI:return {'status':'not certified: asymptotic envelope guard','k':str(k),'H':H,'P':len(ns),'S':str(S)}
    low=max(200*max(ns),4*max(ns)**2+1 if len(ns)>1 else 200,1024 if H>len(ns) else 200)
    lo,hi=low-1,low
    def accept(d):
        v=margin(d,H,k,ns);return v is not None and v>0
    while not accept(hi):hi*=2
    while hi-lo>1:
        m=(lo+hi)//2
        if accept(m):hi=m
        else:lo=m
    v=margin(hi,H,k,ns);assert v>0
    return {'status':'certified','k':str(k),'H':H,'P':len(ns),'S':str(S),'force_from':hi,'margin':float(v),'exact_margin':str(v)}

def main():
    rows=[threshold(H,k) for k in (F(2),F(195,100),F(192,100),F(191,100),F(190,100)) for H in (1,10,100,1000)]
    old=[dict(H=H,threshold=old_threshold(H,F(2),kind='sqrt')['exclude_or_force_from']) for H in (1,10,100,1000)]
    branches=[]
    for sig in ((1,1,1,1),(1,-1,-1,-1),(-1,-1,-1,-1),(0,1,-1,1)):
        P,S,hist=occupation(dict(zip((2,3,5,7),sig)),64)
        ns=tuple(n for n,v in hist.items() for _ in range(v))
        assert len(ns)==P and sum(F(1,n) for n in ns)==S
        for H in (100,1000):
            if P>H:continue
            for k in (F(2),F(1),F(1,2),F(1,4)):
                branches.append(dict(signature=sig,**threshold(H,k,ns)))
    print(json.dumps({'pi_bracket':[str(PI_LO),str(PI_HI)],'zeta2_lower':float(Z2_LO),'rows':rows,'phase400_k2':old,'signature_rows':branches},indent=2))
if __name__=='__main__':main()
