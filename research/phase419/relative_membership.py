#!/usr/bin/env python3
"""Stronger control: exact relative membership, with optional power buckets.

Shared setup/seeds and product instrument from power_fingerprint.py.
Partition only observed seeds; no enumeration of unobserved coset members.
"""
from power_fingerprint import Field, CAPS, LIMIT, fundamental, forms, reduce_form
from collections import defaultdict, Counter
import sys, json, time

def inverse(q):return reduce_form(q[0],-q[1],q[2])

def partition(F,A,B,labels=None):
    if len(B)==1:
        return Counter(F.sig(x) for x in A), {x:(F.sig(x),x) for x in A}, 0
    start=F.products;bset=set(B);buckets=defaultdict(list);cosets=Counter();partition_label={};b_seen=False
    for x in A:
        sig=F.sig(x)
        if x in bset:
            if not b_seen:cosets[0]+=1;b_seen=True
            partition_label[x]=(0,F.identity)
            continue
        key=(sig,) if labels is None else labels[x]
        for r,ri in buckets[key]:
            if F.mul(x,ri) in bset:
                partition_label[x]=(sig,r);break
        else:
            buckets[key].append((x,inverse(x)));cosets[sig]+=1;partition_label[x]=(sig,x)
    return cosets,partition_label,F.products-start

def equivalent(A,p,q):
    # Compare equivalence relations, not representative choices.
    a={};b={}
    for x in A:
        y,z=p[x],q[x]
        if y in a and a[y]!=z:return False
        if z in b and b[z]!=y:return False
        a[y]=z;b[z]=y
    return True

def run(limit=20000):
    C=Counter();bycap={n:Counter() for n in CAPS};best=None;start=time.monotonic()
    for d in range(5,limit+1):
        if not fundamental(d):continue
        F=Field(d);gen,B=F.subgroup();e=len(B);setup=F.products
        C.update(fields=1,setup_products=setup)
        for N in CAPS:
            A=F.seeds(N,B)
            co,marked,membership,cs=F.saturation(A,B)
            cf,labels,cp=F.fingerprints(A,B)
            cm,part,cd=partition(F,A,B)
            cb,bpart,cr=partition(F,A,B,labels)
            assert co==cm==cb
            assert equivalent(A,membership,part) and equivalent(A,part,bpart)
            # Upper bounds on work from observed seeds per genus before running
            # any strategy. No outcome-dependent post-hoc policy used.
            ns=Counter(F.sig(x) for x in A if x not in set(B))
            direct_bound=0 if e==1 else sum(v*(v-1)//2 for v in ns.values())
            saturation_bound=sum(v*(e-1) for v in ns.values())
            assert cd<=direct_bound and cs<=saturation_bound
            # Simple static schedule, not an optimal policy: choose the smaller
            # proved worst-case local-product upper bound, tie toward direct.
            use_direct=direct_bound<=saturation_bound
            adaptive=cd if use_direct else cs
            h=F.g*e*max(co.values())
            ordinary=F.g*e*max((v+e-1)//e for v in Counter(F.sig(x) for x in A).values())
            power=F.g*e*max(max(cf.values()),ordinary//(F.g*e))
            assert ordinary<=power<=h
            c=bycap[N];c.update(tests=1,saturation_products=cs,power_products=cp,direct_products=cd,hybrid_products=cp+cr,static_products=adaptive,static_direct=use_direct,exact_partition_checks=2,hybrid_better_direct=cp+cr<cd,direct_better_hybrid=cd<cp+cr,direct_better_saturation=cd<cs,saturation_better_direct=cs<cd,power_equal_bound=power==h,power_equal_bound_better_direct=power==h and cp<cd)
            if cp+cr<cd and (best is None or cd-cp-cr>best['saving']):best=dict(d=d,N=N,g=F.g,e=e,seeds=len(A),class_bound=h,saturation=cs,direct=cd,hybrid=cp+cr,saving=cd-cp-cr)
        Q=set(forms(d));assert set(B)<=Q and h<=len(Q) and len(Q)%(F.g*e)==0
    return dict(scope='Exact observed-seed coset partitions; equal shared setup; local group product counts, not equal runtime/bit cost; no novel algebra claim',limit=limit,caps=CAPS,counts=dict(C),by_cap={n:dict(c) for n,c in bycap.items()},best_hybrid_example=best,elapsed_seconds=round(time.monotonic()-start,3))

if __name__=='__main__':print(json.dumps(run(int(sys.argv[1]) if len(sys.argv)>1 else 20000),indent=2))
