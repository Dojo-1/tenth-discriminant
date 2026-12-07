#!/usr/bin/env python3
"""Odd-character paired-period positivity certificates; exact directed integer arithmetic."""
from collections import Counter
from math import gcd,isqrt
import json,sys,time
P=10**16

def factors(n):
    p=2;out=[]
    while p*p<=n:
        k=0
        while n%p==0:n//=p;k+=1
        if k:out.append((p,k))
        p+=1
    if n>1:out.append((n,1))
    return out

def fundamental(d):
    return (d%4==3 and all(k==1 for p,k in factors(d))) or (d%4==0 and d//4%4 in (1,2) and all(k==1 for p,k in factors(d//4)))

def jacobi(a,n):
    assert n>0 and n%2==1
    a%=n;v=1
    while a:
        while a%2==0:
            a//=2
            if n%8 in (3,5):v=-v
        a,n=n,a
        if a%4==n%4==3:v=-v
        a%=n
    return v if n==1 else 0

def chi(d,n):
    v=1
    while n%2==0:
        n//=2
        if d%2==0:return 0
        if d%8 in (3,5):v=-v
    return v*jacobi(-d,n)

def other_chi(d,n):
    v=1
    for p,k in factors(n):
        if p==2:z=0 if d%2==0 else (-1 if d%8 in (3,5) else 1)
        else:
            z=pow(-d%p,(p-1)//2,p)
            if z==p-1:z=-1
        v*=z**k
    return v

def ceildiv(a,b):return -(-a//b)

def mul(L,R):return L[0]*R[0]//P,ceildiv(L[1]*R[1],P)

def pow_interval(a,b,k):
    x=(P*a//b,ceildiv(P*a,b));z=(P,P)
    while k:
        if k&1:z=mul(z,x)
        k//=2
        if k:x=mul(x,x)
    return z

def prefix_certificate(values):
    x=0
    for _,v in values:
        x+=v
        if x<0:return False
    return True

class Cert:
    def __init__(self,d,values):
        self.d=d;self.b=d-2;self.values=values;self.cache={};self.c=Counter();self.fail=None
    def moment(self,k):
        if k not in self.cache:
            pl=pu=nl=nu=0
            for a,v in self.values:
                lo,hi=pow_interval(a,self.b,k)
                if v==1:pl+=lo;pu+=hi
                else:nl+=lo;nu+=hi
            self.cache[k]=(pl,pu,nl,nu)
            self.c.update(moment_queries=1,moment_terms=len(self.values))
        return self.cache[k]
    def tail(self):
        # If N(k)<1, the leading +1 and monotone negative mass prove all later moments positive.
        k=1
        while self.moment(k)[3]>=P:
            k=2*k+1
            assert k<=4*self.d
        return k
    def all_positive(self,a,b):
        A=self.moment(a);B=self.moment(b)
        if B[0]>A[3]:
            self.c['covered_blocks']+=1;return True
        if a==b:
            self.c['exact_moment_fallbacks']+=1
            m=sum(v*pow(x,a) for x,v in self.values)
            if m<=0:self.fail=(a,m);return False
            return True
        mid=a+2*((b-a)//4)
        return self.all_positive(a,mid) and self.all_positive(mid+2,b)
    def cumulative(self,J):
        # Sum_{j=0}^J (a/b)^(2j+1) = ab/(b^2-a^2)*(1-(a/b)^(2J+2)).
        lo=hi=0
        for a,v in self.values:
            if a==self.b:l=u=(J+1)*P
            else:
                l0,u0=pow_interval(a,self.b,2*J+2);num=a*self.b;den=self.b*self.b-a*a
                l=num*(P-u0)//den;u=ceildiv(num*(P-l0),den)
            if v==1:lo+=l;hi+=u
            else:lo-=u;hi-=l
        self.c.update(cumulative_queries=1,cumulative_terms=len(self.values))
        if lo>0:return True
        if hi<=0:return False
        self.c['exact_cumulative_fallbacks']+=1
        # Common denominator b^(2J+1), exact geometric sum via integer division.
        B=self.b;K=2*J+2
        total=sum(v*((J+1)*B**(K-1) if a==B else a*(B**K-a**K)//(B*B-a*a)) for a,v in self.values)
        return total>0
    def prefix_moments(self,k):
        # Test all prefixes through tail onset; afterward every summand is positive.
        for j in range((k+1)//2):
            if not self.cumulative(j):return False,j
        return True,None

def run(limit):
    C=Counter();strata={};examples={};failures=[];t0=time.monotonic()
    for d in range(5,limit+1):
        if not fundamental(d):continue
        vs=[];allchi=[chi(d,n) for n in range(1,d)]
        assert allchi[0]==1 and all(v==-allchi[d-2-i] for i,v in enumerate(allchi)) and sum(allchi)==0
        assert all(v==other_chi(d,n) for n,v in enumerate(allchi,1))
        for n in range(1,(d+1)//2):
            if (v:=allchi[n-1]):vs.append((d-2*n,v))
        assert vs[0]==(d-2,1) and all(a>0 for a,v in vs)
        pre=prefix_certificate(vs);z=Cert(d,vs);k=z.tail();m=z.all_positive(1,k)
        if m:cp=True;bad=None
        else:cp,bad=z.prefix_moments(k)
        assert not pre or m
        assert not m or cp
        C.update(fields=1,character_values=d-1,half_nonzero=len(vs),prefix_pass=pre,moments_pass=m,cumulative_pass=cp,extra_moments=m and not pre,extra_cumulative=cp and not m,unresolved=not cp,**z.c)
        stratum=((d-1)//500+1)*500;S=strata.setdefault(stratum,Counter());S.update(fields=1,prefix_pass=pre,moments_pass=m,cumulative_pass=cp,unresolved=not cp)
        # All-success via actual inequalities only. Retain first discriminators.
        if m and not pre and 'moments_not_prefix' not in examples:examples['moments_not_prefix']={'d':d,'tail_exponent':k}
        if cp and not m and 'cumulative_not_moments' not in examples:examples['cumulative_not_moments']={'d':d,'tail_exponent':k,'first_nonpositive_moment':z.fail[0],'moment_sign':(z.fail[1]>0)-(z.fail[1]<0)}
        if not cp:failures.append(dict(d=d,tail_exponent=k,first_nonpositive_moment=z.fail[0],first_nonpositive_prefix=bad))
    return dict(limit=limit,scale=P,counts=dict(C),strata={k:dict(v) for k,v in strata.items()},examples=examples,unresolved=failures,elapsed_seconds=round(time.monotonic()-t0,3))

if __name__=='__main__':print(json.dumps(run(int(sys.argv[1]) if len(sys.argv)>1 else 2000),indent=2))
