#!/usr/bin/env python3
"""Exact shifted reciprocal-period positivity over z in [0,1]."""
from moment_sign import *
from functools import lru_cache

class Resolvent:
    def __init__(self,d,vs):
        self.d=d;self.vs=vs;self.cache={};self.c=Counter();self.fail=None
    def bounds(self,j,k):
        # z=j/2^k, normalize dyadic address before cache lookup.
        while k and not j%2:j//=2;k-=1
        key=(j,k)
        if key not in self.cache:
            b=1<<k;d=self.d;pl=pu=nl=nu=0
            for a,v in self.vs:
                num=P*a*d*b;den=d*d*b-a*a*j
                assert den>0
                q,r=divmod(num,den);hi=q+bool(r)
                if v==1:pl+=q;pu+=hi
                else:nl+=q;nu+=hi
            self.cache[key]=(pl,pu,nl,nu)
            self.c.update(endpoint_queries=1,endpoint_terms=len(self.vs))
        return self.cache[key]
    def cover(self,j=0,k=0):
        self.c['nodes']+=1
        A=self.bounds(j,k);B=self.bounds(j+1,k)
        if A[0]>B[3]:
            self.c['leaves']+=1;self.c['max_depth']=max(self.c['max_depth'],k);return True
        if A[1]<A[2] or B[1]<B[2]:
            self.fail=dict(kind='negative_endpoint',j=j,k=k,left_interval=[A[0]-A[3],A[1]-A[2]],right_interval=[B[0]-B[3],B[1]-B[2]])
            return False
        if k>=24 or self.c['nodes']>=10000:
            self.fail=dict(kind='cap',j=j,k=k);return False
        return self.cover(2*j,k+1) and self.cover(2*j+1,k+1)

@lru_cache(None)
def inv_power(n):
    z=P**8//n**7
    for _ in range(3):z=isqrt(z)
    assert z**8*n**7<=P**8<(z+1)**8*n**7
    return z,z+1

def abel(d,period):
    # N is a multiple of d; tail bounded by max absolute period prefix * N^-s.
    v=0;B=0
    for c in period:v+=c;B=max(B,abs(v))
    assert v==0
    lo=hi=0
    for k in range(8):
        for n,c in enumerate(period,1):
            if c:
                a,b=inv_power(k*d+n)
                if c==1:lo+=a;hi+=b
                else:lo-=b;hi-=a
        err=B*inv_power((k+1)*d)[1]
        if lo-err>0 or hi+err<0:return lo-err,hi+err,k+1
    return lo-err,hi+err,8

def run_resolvent(limit):
    C=Counter();strata={};examples={};failures=[];t0=time.monotonic()
    for d in range(5,limit+1):
        if not fundamental(d):continue
        period=[chi(d,n) for n in range(1,d+1)]
        assert period[0]==1 and period[-1]==0 and all(period[n-1]==-period[d-n-1] for n in range(1,d))
        assert all(c==other_chi(d,n) for n,c in enumerate(period,1))
        vs=[(d-2*n,period[n-1]) for n in range(1,(d+1)//2) if period[n-1]]
        R=Resolvent(d,vs);ok=R.cover();lo,hi,blocks=abel(d,period)
        # The independent interval need not resolve the sign; it must never refute a certificate.
        assert not ok or hi>0,(d,R.fail,lo,hi)
        C.update(fields=1,resolvent_pass=ok,unresolved=not ok,abel_positive=lo>0,abel_negative=hi<0,abel_unresolved=lo<=0<=hi,abel_periods=blocks,certificate_and_abel_positive=ok and lo>0)
        for k,v in R.c.items():
            if k=='max_depth':C[k]=max(C[k],v)
            else:C[k]+=v
        S=strata.setdefault(((d-1)//500+1)*500,Counter());S.update(fields=1,resolvent_pass=ok,abel_positive=lo>0)
        if d in (19,43,67,163):examples[str(d)]=dict(pass_resolvent=ok,abel_interval=[lo/P,hi/P],nodes=R.c['nodes'],depth=R.c['max_depth'])
        if not ok:failures.append(dict(d=d,**R.fail,abel_interval=[lo/P,hi/P]))
    return dict(limit=limit,scale=P,counts=dict(C),strata={k:dict(v) for k,v in strata.items()},examples=examples,unresolved=failures,elapsed_seconds=round(time.monotonic()-t0,3))

if __name__=='__main__':print(json.dumps(run_resolvent(int(sys.argv[1]) if len(sys.argv)>1 else 1000),indent=2))
