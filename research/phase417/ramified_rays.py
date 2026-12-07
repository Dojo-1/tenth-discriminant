#!/usr/bin/env python3
"""Canonical ambiguous rays and exact genus-moment envelope (paper identities)."""
from ambiguous_capacity import factors, fundamental, decompositions, certificate, forms, reduce_form, actual_signature, chi_prime, chi
from collections import defaultdict, Counter
from fractions import Fraction as F
from functools import lru_cache
from math import gcd, prod, isqrt
import json

def roots(d,n):
    out=[]
    for b in range(-n+1,n+1):
        c,r=divmod(b*b+d,4*n)
        if r==0 and gcd(gcd(n,abs(b)),c)==1:out.append(reduce_form(n,b,c))
    return out

def rays(d,N=64):
    pairs=decompositions(d); ps=factors(d)
    relation=sum(1<<j for j,(p,k) in enumerate(ps) if k%2)
    assert relation
    @lru_cache(None)
    def prime(p):
        v=chi_prime(-d,p)
        if v<0:return None
        signs=[(chi_prime(a,p)+chi_prime(b,p))//(1+v) for a,b in pairs]
        assert all(abs(s)==1 for s in signs)
        return v,sum(1<<j for j,s in enumerate(signs) if s==-1)
    fixed={}
    for m in range(1<<len(ps)):
        key=min(m,m^relation); n=prod(p for j,(p,k) in enumerate(ps) if m>>j&1);s=0
        for j,(p,k) in enumerate(ps):
            if m>>j&1:s^=prime(p)[1]
        if key in fixed:assert fixed[key][1]==s
        fixed[key]=min(fixed.get(key,(n,s)),(n,s))
    assert len(fixed)==len(pairs)+1
    old=defaultdict(list);alt=defaultdict(list)
    for n,s in fixed.values():alt[s].append(n)
    for n in range(1,N+1):
        s=0; mult=1; split=False
        for p,k in factors(n):
            v=prime(p)
            if v is None or (v[0]==0 and k>1):break
            mult*=1+v[0];split|=v[0]==1
            if k%2:s^=v[1]
        else:
            old[s].extend([n]*mult)
            if split and 4*n*n<d:alt[s].extend([n]*mult)
    for s,ns in old.items():
        k=min(1,len(ns))
        while k<len(ns) and 4*ns[k-1]*ns[k]<d:k+=1
        old[s]=ns[:k]
    return dict(old),dict(alt),list(fixed.values())

def mass(ns):return sum((F(1,n) for n in ns),F(0))

# Exact rational enclosure copied as a standalone instrument from Phase402's
# outward-power / centered-period / class-ray formulas; no new analytic theorem.
DEN=10**14; PI_LO=F(314159,100000); PI_HI=F(22,7)
@lru_cache(None)
def power(x,s):
    x,s=F(x),F(s);p,q=s.numerator,s.denominator
    assert x>0 and q&(q-1)==0
    a=x**p*DEN**q;z=a.numerator//a.denominator;k=q
    while k>1:z=isqrt(z);k//=2
    assert z**q*a.denominator<=a.numerator<(z+1)**q*a.denominator
    return F(z,DEN),F(z+1,DEN)

def scale(a,b):
    l,u=b;return (a*l,a*u) if a>=0 else (a*u,a*l)

@lru_cache(None)
def l_interval(D,s,N0=512):
    q=abs(D);period=[chi(D,j) for j in range(1,q+1)];assert sum(period)==0
    A=[0]
    for v in period:A.append(A[-1]+v)
    mu=F(sum(A[:-1]),q);B=C=F(0)
    for a in A[:-1]:B+=a-mu;C=max(C,abs(B))
    assert B==0
    N=q*((N0+q-1)//q);lo=hi=F(0)
    for n in range(1,N+1):
        c=period[(n-1)%q]
        if c:
            x,y=scale(c,power(n,-s));lo+=x;hi+=y
    tlo,thi=scale(mu,power(N,-s));err=s*C*power(N,-s-1)[1]
    return lo+tlo-err,hi+thi+err

@lru_cache(None)
def zeta_lower(s):return sum((power(n,-s)[0] for n in range(1,129)),F(0))+power(129,1-s)[0]/(s-1)

@lru_cache(None)
def class_lower(d,a,s):
    e=1-s;pref=PI_HI*power(d,-s/2)[1]/(s*e);ray=power(a,-s)[0];best=-pref
    for M in (1,4,16,64):
        gain=ray*sum((power(m,-2*s)[0] for m in range(1,M+1)),F(0))
        best=max(best,gain-pref*power(1+2*M,e)[1])
    if s>F(1,2):
        invsqrt=power(d,F(-1,2))[1];T=2*a*invsqrt
        cost=PI_HI*invsqrt/e*power(F(d)/(4*PI_LO*a),e)[1]*(1+e/(s-F(1,2))+e*T/s)
        best=max(best,ray*zeta_lower(2*s)-cost)
    return best

@lru_cache(None)
def moments(d,s):
    out=[]
    for a,b in decompositions(d):
        v=[x*y for x in l_interval(a,s) for y in l_interval(b,s)]
        out.append((min(v),max(v)))
    return out

@lru_cache(None)
def prepare(d,s):
    r=certificate(d);old,alt,_=rays(d);null=-PI_HI*power(d,-s/2)[1]/(s*(1-s))
    # all signatures, from the prime-discriminant sign vectors (not class labels)
    pairs=decompositions(d);ds=[p if p%4==1 else -p for p,k in factors(d) if p!=2];e=-d//prod(ds)
    if e!=1:ds.append(e)
    sigs=[]
    for m in range(1<<max(0,len(ds)-1)):
        bits=[-1 if m>>j&1 else 1 for j in range(len(ds)-1)];bits.append(prod(bits))
        sigs.append(sum(1<<j for j,(u,v) in enumerate(pairs) if prod(c for b,c in zip(ds,bits) if u%abs(b)==0)==-1))
    assert len(set(sigs))==r['g'] and set(old)|set(alt)<=set(sigs)
    gain=lambda ns:sum((class_lower(d,n,s)-null for n in ns),F(0))
    base={k:gain(ns) for k,ns in old.items()};new={k:max(base.get(k,0),gain(alt.get(k,[]))) for k in sigs}
    return r,sigs,null,base,new

def envelope(d,H,s=F(7,8),refined=True,ray_refined=None,parity_refined=None):
    """No reduced forms, class number, or class labels consumed in this certificate."""
    r,sigs,null,base,new=prepare(d,s);g=r['g'];q=H//g
    if ray_refined is None:ray_refined=refined
    if parity_refined is None:parity_refined=refined
    if parity_refined:q-=(q-r['parity'])%2
    cap=r['final'] if refined else r['old']
    if g*q<cap:return None
    a=new if ray_refined else base;floor=g*q*null+sum(a.values())
    intervals=[]
    for j,(l,u) in enumerate(moments(d,s)):
        z=sum(v*(-1 if k>>j&1 else 1) for k,v in a.items());intervals.append((l-z,u-z))
    single=max([F(0)]+[max(l,-u) for l,u in intervals])
    joint=max([single]+[sum((scale(1 if k>>j&1 else -1,I)[0] for j,I in enumerate(intervals)),F(0)) for k in sigs])
    return floor+joint

def run(limit=20000,analytic_limit=1000):
    C=Counter();examples=[]
    for d in range(5,limit+1):
        if not fundamental(d):continue
        old,alt,fix=rays(d);Q=list(forms(d));h=len(Q);pairs=decompositions(d)
        actual={q for q in Q if reduce_form(q[0],-q[1],q[2])==q}
        known=set()
        for n,s in fix:
            R=roots(d,n);assert len(R)==1 and actual_signature(R[0],d,pairs)==s
            known.add(R[0])
        assert known==actual and len(known)==len(fix)
        C.update(fields=1,canonical_fixed_rays=len(fix),beyond_norm_cap=sum(n>64 for n,s in fix))
        C['proxy_gain_fields']+=any(mass(ns)>mass(old.get(k,[])) for k,ns in alt.items())
        if d>analytic_limit:continue
        C['analytic_fields']+=1
        for H in sorted(set((1,2,5,10,20,50,100,h,h+1))):
            a=envelope(d,H,refined=False);b=envelope(d,H)
            if a is None:assert b is None and h>H;C['old_contradictions']+=1;continue
            if b is None:assert h>H;C['new_contradictions']+=1;continue
            parity=envelope(d,H,refined=True,ray_refined=False);ray=envelope(d,H,refined=False,ray_refined=True)
            assert parity is not None and ray is not None and b>=parity>=a and b>=ray>=a
            C['parity_only_gains']+=parity>a;C['ray_only_gains']+=ray>a;C['joint_over_parity']+=b>parity;C['joint_over_ray']+=b>ray
            C['envelopes']+=1;C['strict_envelope_gains']+=b>a;C['positive']+=b>0
            if h<=H:C['valid_envelopes']+=1;C['valid_positive']+=b>0
            if b>a and len(examples)<5:examples.append(dict(d=d,H=H,h=h,old=float(a),new=float(b)))
    return dict(limit=limit,analytic_limit=analytic_limit,counts=dict(C),examples=examples)

if __name__=='__main__':print(json.dumps(run(),indent=2))
