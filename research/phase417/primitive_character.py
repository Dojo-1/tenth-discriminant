#!/usr/bin/env python3
"""CRT conductor witnesses for every negative fundamental discriminant d>4."""
from ambiguous_capacity import factors, fundamental, chi_prime, chi
from math import gcd, prod
import json

def blocks(d):
    ds=[p if p%4==1 else -p for p,k in factors(d) if p!=2]
    e=-d//prod(ds)
    assert e in (1,-4,8,-8)
    if e!=1: ds.append(e)
    assert prod(ds)==-d and all(gcd(abs(a),abs(b))==1 for i,a in enumerate(ds) for b in ds[i+1:])
    return ds

def local(D,n):
    q=abs(D)
    if gcd(n,q)!=1:return 0
    if q==4:return 1 if n%4==1 else -1
    if q==8:
        v=1 if n%8 in (1,7) else -1
        return v if D==8 else v*(1 if n%4==1 else -1)
    return chi_prime(n,q) # Legendre (n/p), by quadratic reciprocity for p*.

def value(ds,n):return prod(local(D,n) for D in ds)

def jacobi(a,n):
    assert n>0 and n%2==1
    a%=n; s=1
    while a:
        while a%2==0:
            a//=2
            if n%8 in (3,5):s=-s
        a,n=n,a
        if a%4==n%4==3:s=-s
        a%=n
    return s if n==1 else 0

def kronecker(D,n):
    assert n>0
    s=1
    while n%2==0:
        n//=2
        if D%2==0:return 0
        if D%8 in (3,5):s=-s
    return s*jacobi(D,n)

def witnesses(d,ds):
    out=[]
    for D in ds:
        q=abs(D); p=2 if q%2==0 else q
        a=3 if q==4 else 5 if q==8 else next(i for i in range(2,q) if local(D,i)==-1)
        M=d//q
        x=(1+M*((a-1)*pow(M,-1,q)%q))%d
        assert gcd(x,d)==1 and x%(d//p)==1%(d//p) and value(ds,x)==-1
        out.append((p,x))
    return out

def run(limit=20000,full_limit=1000):
    out=dict(fields=0,local_blocks=0,witnesses=0,proper_divisor_checks=0,full_character_values=0,sampled_values=0,multiplications=0,odd_checks=0,period_sum_checks=0)
    examples=[]
    for d in range(5,limit+1):
        if not fundamental(d):continue
        ds=blocks(d); ws=witnesses(d,ds)
        out['fields']+=1;out['local_blocks']+=len(ds);out['witnesses']+=len(ws)
        assert value(ds,-1)==-1;out['odd_checks']+=1
        for f in range(1,d):
            if d%f:continue
            p,x=next((p,x) for p,x in ws if (d//f)%p==0)
            assert x%f==1%f and kronecker(-d,x)==-1;out['proper_divisor_checks']+=1
        ns=range(1,d+1) if d<=full_limit else (1,2,3,5,7,11,13,17,d-1,d,d+1,2*d-1)
        v=[value(ds,n) for n in ns]
        for n,u in zip(ns,v):
            assert u==kronecker(-d,n)==chi(-d,n)
            assert value(ds,n+d)==u and value(ds,-n)==-u
        out['full_character_values' if d<=full_limit else 'sampled_values']+=len(v)
        if d<=full_limit:assert sum(v)==0;out['period_sum_checks']+=1
        for a,b in ((2,3),(3,7),(5,11),(d-1,d-1),(d+1,7)):
            assert value(ds,a*b)==value(ds,a)*value(ds,b);out['multiplications']+=1
        if d in (20,24,84,120,195,935):examples.append(dict(d=d,blocks=ds,witnesses=ws))
    return dict(limit=limit,full_limit=full_limit,counts=out,examples=examples)

if __name__=='__main__':print(json.dumps(run(),indent=2))
