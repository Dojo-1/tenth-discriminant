"""Exact independent quotient/remainder controls, not a proof checker."""
from fractions import Fraction as F
import json


def valuation(R,S,p):
    m=min(max(S-1,0),R//p)
    return R*S*m-R*m*(m+1)//2-p*S*m*(m+1)//2+p*m*(m+1)*(2*m+1)//6


def delta(R,S,p):
    U=(F(S)-F(1,2))*(F(R*(R-1),2*p)-R)-F(R*(R-1)*(2*R-1),12*p*p)
    return 2*(valuation(R,S,p)-U)


def coefficients(R,p):
    q,e=divmod(R,p)
    A=R+F(R,p)+F(e*(p-e),p)
    B=delta(R,q,p)-q*A
    poly=3*(p-1)*R*R-(4*p*p+3*p-1+6*e*(p-e))*R+2*e*(p-e)*(2*e-p)
    assert 6*p*p*B==poly
    return A,B,e


def main():
    c=dict(cells=0,negative=0,positive=0,zero=0,upper=0,positive_region=0,p1=0,drop_remainder_rejected=0,normalized_direction=0,literal=0,zero_R=0)
    for R in range(1,366):
        for p in range(1,366):
            A,B,e=coefficients(R,p)
            c['cells']+=1
            c['negative' if B<0 else 'positive' if B>0 else 'zero']+=1
            assert B<=F(R*R*(p-1),2*p*p);c['upper']+=1
            if p>=2 and R>=5*p:
                assert B>0;c['positive_region']+=1
            if p==1:
                assert B==-R;c['p1']+=1
            stripped=F(3*(p-1)*R*R-(4*p*p+3*p-1)*R,6*p*p)
            c['drop_remainder_rejected']+=int(stripped!=B)
            S=max(1,R//p);T=S+1
            assert S*delta(R,T,p)-T*delta(R,S,p)==(S-T)*B;c['normalized_direction']+=1
            if R<=24 and p<=8:
                assert valuation(R,S,p)==sum(min(r//p,t) for r in range(R) for t in range(S));c['literal']+=1
    for p in range(1,366):
        A,B,e=coefficients(0,p);assert A==B==e==0;c['zero_R']+=1
    sieve=[True]*10001;sieve[:2]=[False,False]
    for p in range(2,101):
        if sieve[p]:sieve[p*p::p]=[False]*((10000-p*p)//p+1)
    P=[p for p in range(29,10001) if sieve[p]]
    tail=[]
    for t in (198,200,246,4096,10**6):
        R=t**4//4;S=R//28;W=R*R*S
        low=F(0);up=F(0);mass=F(0)
        for p in P:
            A,B,e=coefficients(R,p)
            assert R>=5*p and R<=29*S and R//p<=S and B>0
            d=delta(R,S,p)/W
            assert d==A/R**2+B/W
            assert A/R**2<=d<=F(2,R)
            log_lo=F((p.bit_length()-1)*693147,10**6)
            mass+=d*log_lo;low+=A/R**2*log_lo
            up+=F(2,R)*10 # log p < 10 for these primes
        assert low<=mass<=up
        tail.append(dict(t=t,primes=len(P),whole_residual_directed_log_floor1e18=mass.numerator*10**18//mass.denominator,asymptote_directed_log_floor1e18=low.numerator*10**18//low.denominator,upper=str(up)))
    return dict(checks=c,tail=tail,scope='Bounded exact arithmetic controls; log-weighted lower floors and uniform paper upper, not a new field bound or compiled proof.')

if __name__=='__main__':print(json.dumps(main(),indent=2))
