#!/usr/bin/env python3
"""Exact partial quotient certificates using annihilating powers.

Inputs: actual negative fundamental discriminant, primitive norm cap, bounded
cyclic-subgroup setup. Oracle: complete reduced forms, constructed only after
certificates. Matched local ideal products, NOT equal CPU/bit cost.
"""
from collections import Counter, defaultdict
from math import gcd
from pathlib import Path
import sys, json, time
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'phase417'))
from ambiguous_capacity import fundamental, chi_prime, forms, reduce_form, decompositions, actual_signature, certificate
from ramified_rays import roots

PRIMES=(2,3,5,7,11,13,17,19)
CAPS=(4,8,16,32)
LIMIT=5000
ORDER_CAP=64

def egcd(a,b):
    if b==0:return abs(a), (1 if a>=0 else -1), 0
    g,s,t=egcd(b,a%b)
    return g,t,s-(a//b)*t

class Field:
    def __init__(self,d):
        self.d=d; self.e=d%2; self.c=(d+self.e)//4
        self.identity=(1,self.e,self.c); self.products=0
        self.pairs=decompositions(d); self.g=len(self.pairs)+1
        self.sigcache={}
    def sig(self,q):
        if q not in self.sigcache:self.sigcache[q]=actual_signature(q,self.d,self.pairs)
        return self.sigcache[q]
    def mul(self,I,J):
        self.products+=1
        n,b,_=I;m,f,_=J
        r=((self.e+b)//2)%n;s=((self.e+f)//2)%m
        V=((n*m,0),(-n*s,n),(-m*r,m),(r*s-self.c,self.e-r-s))
        idx=0
        for i,(a,b) in enumerate(V):
            for x,y in V[:i]:idx=gcd(idx,a*y-b*x)
        assert idx==n*m
        x=y=0
        for a,b in V:
            if b==0:continue
            g,u,v=egcd(y,b);x=u*x+v*a;y=g
        assert y>0 and idx%y==0
        a=idx//y;b=x%a;q=gcd(gcd(a,b),y)
        assert y//q==1 and a%q==b%q==0
        nn=a//q;rr=(-b//q)%nn
        assert nn*q*q==idx
        bb=(2*rr-self.e+nn-1)%(2*nn)-nn+1
        cc,rem=divmod(bb*bb+self.d,4*nn)
        assert rem==0 and gcd(gcd(nn,bb),cc)==1
        return reduce_form(nn,bb,cc)
    def pow(self,x,e):
        assert e>=1
        if x==self.identity:return x
        z=None
        while e:
            if e&1:z=x if z is None else self.mul(z,x)
            e>>=1
            if e:x=self.mul(x,x)
        return z
    def subgroup(self):
        # Shared setup. For each square of an oriented split prime, find exact
        # cyclic order <= cap by the first return. No full class list consumed.
        best=[self.identity];gen=self.identity
        for p in PRIMES:
            if chi_prime(-self.d,p)!=1:continue
            rr=roots(self.d,p);assert len(rr)==2
            x=self.mul(rr[0],rr[0]);assert self.sig(x)==0
            if x==self.identity:continue
            cycle=[self.identity,x];y=x
            for j in range(2,ORDER_CAP+1):
                y=self.mul(y,x)
                if y==self.identity:
                    assert j==len(cycle) and len(set(cycle))==j
                    if j>len(best):best=cycle;gen=x
                    break
                assert y not in cycle
                cycle.append(y)
        return gen,best
    def seeds(self,N,B):
        A=set(B)
        for n in range(1,N+1):A.update(roots(self.d,n))
        return sorted(A)
    def saturation(self,A,B):
        marked=set();cosets=Counter();membership={};bset=set(B)
        start=self.products
        for x in A:
            if x in marked:continue
            sig=self.sig(x);cosets[sig]+=1
            orbit=bset if x in bset else {x}|{self.mul(x,b) for b in B[1:]}
            assert len(orbit)==len(B) and not marked.intersection(orbit)
            assert all(self.sig(y)==sig for y in orbit)
            label=(sig, min(orbit))
            for y in orbit:membership[y]=label
            marked.update(orbit)
        return cosets,marked,membership,self.products-start
    def fingerprints(self,A,B):
        start=self.products; bset=set(B);occ=defaultdict(set);labels={}
        e=len(B)
        for x in A:
            y=self.identity if x in bset else self.pow(x,e)
            sig=self.sig(x);occ[sig].add(y);labels[x]=(sig,y)
        return Counter({s:len(z) for s,z in occ.items()}),labels,self.products-start

def synthetic_controls():
    # G=(Z/4)^2, G^2=(Z/2)^2, B=< (2,0) >. Different B-cosets
    # can have the same square, so the certificate cannot claim equivalence.
    a=(0,0);b=(0,2);B={(0,0),(2,0)}
    assert tuple((2*x)%4 for x in a)==tuple((2*x)%4 for x in b)
    assert tuple((x-y)%4 for x,y in zip(a,b)) not in B
    # In a cyclic G^2, the exponent kernel equals its unique order-e subgroup.
    count=0
    for n in range(1,65):
        for e in range(1,n+1):
            if n%e:continue
            B={i*n//e for i in range(e)}
            assert {x for x in range(n) if e*x%n==0}==B
            count+=1
    return count

def run(limit=LIMIT):
    C=Counter();bycap={n:Counter() for n in CAPS};best=None;collision=None;start=time.monotonic()
    for d in range(5,limit+1):
        if not fundamental(d):continue
        F=Field(d);gen,B=F.subgroup();e=len(B);setup=F.products
        records=[]
        for N in CAPS:
            A=F.seeds(N,B)
            co,marked,membership,cs=F.saturation(A,B)
            cf,labels,cp=F.fingerprints(A,B)
            k=max(co.values());l=max(cf.values());base=max(Counter(F.sig(x) for x in A).values())
            # Both inherit identical seed capacity and divisibility by e.
            classical=F.g*e*k; fingerprint=F.g*e*max(l,(base+e-1)//e)
            ordinary=F.g*e*((base+e-1)//e)
            assert all(cf[s]<=co[s] for s in cf)
            assert ordinary<=fingerprint<=classical
            # Distinct fingerprints must imply distinct B-cosets, not vice versa.
            inverse={}
            for x in A:
                c=membership[x];f=labels[x]
                assert c not in inverse or inverse[c]==f
                inverse[c]=f
            misses=sum(co.values())-sum(cf.values())
            row=dict(d=d,N=N,g=F.g,e=e,seeds=len(A),base=ordinary,coset_bound=classical,fingerprint_bound=fingerprint,cosets=sum(co.values()),fingerprints=sum(cf.values()),saturation_products=cs,fingerprint_products=cp,missed_cosets=misses)
            records.append((row,A,marked,labels))
            if misses and collision is None:
                byfp={}
                for x in A:
                    f=labels[x]
                    if f in byfp and membership[x]!=membership[byfp[f]]:
                        collision=dict(row,x=x,y=byfp[f],fingerprint=f);break
                    byfp[f]=x
            if fingerprint==classical and cs>cp and (best is None or cs-cp>best['saturation_products']-best['fingerprint_products']):best=row
        # Independent reduced-form enumeration as validation only, not a certificate input.
        Q=set(forms(d));h=len(Q)
        assert F.g*e and h%(F.g*e)==0
        assert set(B)<=Q
        C.update(fields=1,forms=h,setup_products=setup,nontrivial_subgroups=e>1)
        C['max_order']=max(C['max_order'],e)
        for row,A,marked,labels in records:
            assert marked<=Q and set(A)<=Q and all(v[1] in Q for v in labels.values())
            assert row['coset_bound']<=h
            c=bycap[row['N']]; cs=row['saturation_products'];cp=row['fingerprint_products']
            c.update(tests=1,seed_count=row['seeds'],cosets=row['cosets'],fingerprints=row['fingerprints'],missed_cosets=row['missed_cosets'],saturation_products=cs,fingerprint_products=cp,strict_gain_over_seed=row['fingerprint_bound']>row['base'],exact_match=row['fingerprint_bound']==row['coset_bound'],same_bound_fewer_products=row['fingerprint_bound']==row['coset_bound'] and cp<cs,same_bound_more_products=row['fingerprint_bound']==row['coset_bound'] and cp>cs,weaker_bound=row['fingerprint_bound']<row['coset_bound'],exact_h=row['fingerprint_bound']==h,coset_exact_h=row['coset_bound']==h)
            C['reference_label_checks']+=len(A)+len(marked)+len(labels)
    return dict(scope='Exact cyclic subgroup power fingerprints, actual quadratic fields; optimized classical coset saturation baseline; same subgroup and seeds; local products, not matched wall time or bit costs; full form oracle validation only',limit=limit,caps=CAPS,order_cap=ORDER_CAP,primes=PRIMES,synthetic_cyclic_controls=synthetic_controls(),noncyclic_false_merge_control=True,counts=dict(C),by_cap={n:dict(c) for n,c in bycap.items()},best_equal_bound_saving=best,first_collision=collision,elapsed_seconds=round(time.monotonic()-start,3))

if __name__=='__main__':print(json.dumps(run(int(sys.argv[1]) if len(sys.argv)>1 else LIMIT),indent=2))
