#!/usr/bin/env python3
"""Directed uniform Abel certificates on the entire real interval [1/2,1]."""
from moment_sign import *
from array import array
from functools import lru_cache

# Positive endpoint powers n^-s. A midpoint is their geometric mean.
class Powers:
    def __init__(self,N):
        self.N=N;self.C={};self.calls=0
        self.C[1,2]=(array('Q',[0]+[isqrt(P*P//n) for n in range(1,N+1)]),None)
        a=self.C[1,2][0];self.C[1,2]=(a,array('Q',[0]+[x+1 for x in a[1:]]))
        self.C[1,1]=(array('Q',[0]+[P//n for n in range(1,N+1)]),array('Q',[0]+[ceildiv(P,n) for n in range(1,N+1)]))
    def get(self,j,b):
        assert b&(b-1)==0 and b<=2*j<=2*b
        while b>1 and j%2==0:j//=2;b//=2
        key=(j,b)
        if key not in self.C:
            l,L=self.get((j-1)//2,b//2);r,R=self.get((j+1)//2,b//2)
            self.C[key]=(array('Q',[isqrt(x*y) for x,y in zip(l,r)]),array('Q',[isqrt(x*y)+1 for x,y in zip(L,R)]))
            self.calls+=1
        return self.C[key]

class Uniform:
    def __init__(self,d,period,powers,m=2):
        self.d=d;self.N=m*d;self.pow=powers;self.cache={};self.C=Counter();self.fail={}
        self.chi=period*m;A=[0]
        for c in period:A.append(A[-1]+c)
        assert A[-1]==0
        self.mu=sum(A[:-1]);assert self.mu>0
        F=0;C=0
        for a in A[:-1]:F+=d*a-self.mu;C=max(C,abs(F))
        assert F==0
        self.Cnum=C;self.A=A[1:]*m
        assert self.A[-1]==0
    def endpoint(self,j,b):
        while b>1 and j%2==0:j//=2;b//=2
        key=(j,b)
        if key not in self.cache:
            lo,hi=self.pow.get(j,b);N=self.N;d=self.d
            rp=rn=ap=an=0
            for i,c in enumerate(self.chi,1):
                if c>0:rp+=lo[i]
                elif c<0:rn+=hi[i]
            for i,a in enumerate(self.A[:-1],1):
                if a>0:ap+=a*max(0,lo[i]-hi[i+1])
                elif a<0:an-=a*(hi[i]-lo[i+1])
            # ap/an are positive/negative magnitude of partial sum differences.
            mu=self.mu*lo[N]//d
            err=ceildiv(self.Cnum*hi[N],d*N)
            # L(s)/s arm uses weights divided by s, monotone positive integrals.
            self.cache[key]=(rp,rn,mu,ap*b//j,ceildiv(an*b,j),self.mu*lo[N]*b//(d*j),err)
            self.C['endpoints']+=1
        return self.cache[key]
    def cover(self,arm,j=1,b=2):
        self.C[arm+'_nodes']+=1
        A=self.endpoint(j,b);B=self.endpoint(j+1,b)
        # Matched interval-local tail: raw L uses s_hi*C*N^(-s_lo-1);
        # grouped L/s uses C*N^(-s_lo-1).
        z=B[0]-A[1]+B[2]-ceildiv((j+1)*A[6],b) if arm=='raw' else B[3]-A[4]+B[5]-A[6]
        if z>0:
            self.C[arm+'_leaves']+=1
            self.C[arm+'_depth']=max(self.C[arm+'_depth'],b.bit_length()-2)
            key=arm+'_margin';self.C[key]=min(self.C.get(key,z),z)
            return True
        if b>=2**15 or self.C[arm+'_nodes']>=4096:
            self.fail[arm]={'j':j,'b':b,'lower_scaled':z};return False
        return self.cover(arm,2*j,2*b) and self.cover(arm,2*j+1,2*b)

def run_uniform(limit):
    C=Counter();strata={};examples={};failures=[];t0=time.monotonic();powers=Powers(2*limit)
    for d in range(5,limit+1):
        if not fundamental(d):continue
        period=[chi(d,n) for n in range(1,d+1)]
        assert period[0]==1 and period[-1]==0 and all(period[n-1]==-period[d-n-1] for n in range(1,d))
        assert all(c==other_chi(d,n) for n,c in enumerate(period,1))
        U=Uniform(d,period,powers);a=U.cover('raw');b=U.cover('abel')
        C.update(fields=1,raw_pass=a,abel_pass=b,union_pass=a or b,unresolved=not(a or b),raw_only=a and not b,abel_only=b and not a)
        for k,v in U.C.items():
            if k.endswith('_depth'):C[k]=max(C[k],v)
            elif k.endswith('_margin'):C[k]=min(C.get(k,v),v)
            else:C[k]+=v
        S=strata.setdefault(((d-1)//500+1)*500,Counter());S.update(fields=1,raw_pass=a,abel_pass=b,union_pass=a or b)
        if d in (19,43,67,163,232):examples[str(d)]=dict(raw_pass=a,abel_pass=b,raw_nodes=U.C['raw_nodes'],abel_nodes=U.C['abel_nodes'],raw_margin=U.C['raw_margin']/P,abel_margin=U.C['abel_margin']/P,raw_depth=U.C['raw_depth'],abel_depth=U.C['abel_depth'])
        if not(a and b):failures.append(dict(d=d,raw_pass=a,abel_pass=b,failures=U.fail))
    return dict(limit=limit,scale=P,periods=2,counts=dict(C),strata={k:dict(v) for k,v in strata.items()},power_table_new_endpoints=powers.calls,examples=examples,failures=failures,elapsed_seconds=round(time.monotonic()-t0,3))

if __name__=='__main__':print(json.dumps(run_uniform(int(sys.argv[1]) if len(sys.argv)>1 else 1000),indent=2))
