#!/usr/bin/env python3
"""Directed norm transport over known cyclic subgroup offsets; no class oracle.
Run from research/phase420 or the repository root. See README for premises.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from math import isqrt, prod
from pathlib import Path
from functools import lru_cache
import json, sys, time
ROOT=Path(__file__).resolve().parent.parent
sys.path[:0]=[str(ROOT/'phase419'),str(ROOT/'phase417')]
from power_fingerprint import Field, fundamental, forms
from relative_membership import inverse
from ambiguous_capacity import factors, decompositions
from ramified_rays import class_lower, moments, l_interval, power, PI_HI, scale

S=Q(7,8); CAPS=(4,8,16,32); HS=(1,2,5,10,20,50,100)

def signatures(d):
    ds=[p if p%4==1 else -p for p,k in factors(d) if p!=2]
    ev=-d//prod(ds)
    if ev!=1:ds.append(ev)
    fs=decompositions(d);g=1<<(len(ds)-1);out=[]
    for mask in range(g):
        bs=[-1 if mask>>j&1 else 1 for j in range(len(ds)-1)];bs.append(prod(bs))
        out.append(sum(1<<j for j,(u,v) in enumerate(fs) if prod(c for b,c in zip(ds,bs) if u%abs(b)==0)==-1))
    assert len(set(out))==g
    return out

def offset_partition(F,A,B):
    """Retain the successful relative product, not just its membership bit."""
    idx={b:i for i,b in enumerate(B)};groups={F.identity:{}};bygen=defaultdict(list)
    for x in A:
        if x in idx:groups[F.identity][idx[x]]=x;continue
        sig=F.sig(x)
        for r,ri in bygen[sig]:
            b=F.mul(x,ri)
            if b in idx:
                assert idx[b] not in groups[r]
                groups[r][idx[b]]=x;break
        else:
            groups[x]={0:x};bygen[sig].append((x,inverse(x)))
    assert sum(map(len,groups.values()))==len(A)
    return groups

def bound_vectors(M,bnorm,observed):
    """Slots are offsets relative to the representative; norm bounds, not labels."""
    e=len(bnorm);assert 0 in observed and bnorm[0]==1
    seeds=[observed.get(j,M) for j in range(e)]
    anchor=[min(seeds[j],observed[0]*bnorm[j]) for j in range(e)]
    full=[min([M]+[a*bnorm[(j-i)%e] for i,a in observed.items()]) for j in range(e)]
    assert all(1<=x<=y<=z<=M for x,y,z in zip(full,anchor,seeds))
    # Changing reference offset merely permutes the cyclic index.
    k=max(observed);shift={(i-k)%e:a for i,a in observed.items()}
    check=[min([M]+[a*bnorm[(j-i)%e] for i,a in shift.items()]) for j in range(e)]
    assert all(check[(j-k)%e]==full[j] for j in range(e))
    return seeds,anchor,full

@lru_cache(None)
def analytic_tables(d):
    M=isqrt(d//3);null=-PI_HI*power(d,-S/2)[1]/(S*(1-S))
    L=[null]+[class_lower(d,n,S) for n in range(1,M+1)]
    # An upper bound u on the minimum norm implies a lower bound min_{n<=u} L(n).
    lo=[null]
    for n in range(1,M+1):lo.append(min(lo[-1],L[n]) if n>1 else L[n])
    base=min(Q(0),lo[M]);assert base>=null
    return M,null,L,lo,base

def cone(sigs,ell,I):
    shift=[sum(v*(-1 if k>>j&1 else 1) for k,v in ell.items()) for j in range(len(I))]
    R=[(a-z,b-z) for (a,b),z in zip(I,shift)]
    single=max([Q(0)]+[max(a,-b) for a,b in R])
    joint=max([single]+[sum(scale(1 if k>>j&1 else -1,J)[0] for j,J in enumerate(R)) for k in sigs])
    return sum(ell.values())+joint

@lru_cache(None)
def zeta_interval():
    # Alternating eta enclosure independent of the class-ray instrument.
    N=2048;lo=hi=Q(0)
    for n in range(1,N+1):
        a,b=scale(1 if n%2 else -1,power(n,-S));lo+=a;hi+=b
    hi+=power(N+1,-S)[1]
    a,b=power(2,1-S);assert a>1 and lo>0
    return -hi/(a-1),-lo/(b-1)

def mul_interval(A,B):
    v=[a*b for a in A for b in B];return min(v),max(v)

def run(limit=5000):
    C=Counter();by={n:Counter() for n in CAPS};best=None;positive=[];min_gap=None;t0=time.monotonic()
    for d in range(5,limit+1):
        if not fundamental(d):continue
        F=Field(d);_,B=F.subgroup();e=len(B);C.update(fields=1,setup_products=F.products)
        M,null,L,lo,base=analytic_tables(d);sigs=signatures(d);I=moments(d,S);assert len(sigs)==F.g
        bn=[b[0] for b in B];assert all(n<=M for n in bn)
        pending=[]
        for N in CAPS:
            A=F.seeds(N,B);before=F.products;groups=offset_partition(F,A,B);cost=F.products-before
            # Identical certified coset occupancy and upper-class budget in every arm.
            k=Counter(F.sig(r) for r in groups);cap=F.g*e*max(k.values())
            gains=[defaultdict(Q) for _ in range(5)];vectors=[];scalar=0
            for r,obs in groups.items():
                g=F.sig(r);o={i:x[0] for i,x in obs.items()};V=bound_vectors(M,bn,o);scalar+=e*len(o)
                # old null and uniform-cap seed-only controls use exact observed rays.
                for x in obs.values():gains[0][g]+=L[x[0]]-null;gains[1][g]+=L[x[0]]-base
                for arm,u in enumerate(V[1:],2):
                    for j,n in enumerate(u):gains[arm][g]+=(L[o[j]] if j in o else lo[n])-base
                vectors.append((r,obs,V))
            # Audit only: materialize each slot, check the norm bound and use its
            # exact reduced norm for the full-saturation reference arm.
            before=F.products;seen=set();strict=0;slots=0;unknown=0
            for r,obs,V in vectors:
                g=F.sig(r)
                for j,b in enumerate(B):
                    x=b if r==F.identity else r if j==0 else F.mul(r,b)
                    assert x not in seen and F.sig(x)==g and x[0]<=V[2][j]
                    if j in obs:assert obs[j]==x
                    else:unknown+=1;strict+=V[2][j]<M
                    seen.add(x);slots+=1;gains[4][g]+=L[x[0]]-base
            sat=F.products-before
            assert all(gains[4][g]>=gains[3][g]>=gains[2][g]>=gains[1][g] for g in sigs)
            by[N].update(tests=1,membership_products=cost,saturation_products=sat,scalar_products=scalar,slots=slots,unobserved=unknown,strict_unobserved_norms=strict,fields_with_norm_gain=strict>0)
            pending.append((N,cap,gains,seen))
        # Oracle only after all certificate construction.
        Qforms=set(forms(d));h=len(Qforms);C['forms']+=h;assert h%(F.g*e)==0
        actual=mul_interval(zeta_interval(),l_interval(-d,S))
        for N,cap,gains,seen in pending:
            assert seen<=Qforms and cap<=h
            z=by[N];z['oracle_slot_checks']+=len(seen)
            fieldgain=False
            for H in sorted(set(HS+(h,))):
                q=(H//(F.g*e))*e
                if F.g*q<cap:continue
                env=[cone(sigs,{g:q*(null if j==0 else base)+gain[g] for g in sigs},I) for j,gain in enumerate(gains)]
                assert all(a<=b for a,b in zip(env,env[1:])),(d,N,H,env)
                z.update(envelopes=1,uniform_gain=env[1]>env[0],anchor_gain=env[2]>env[1],offset_gain=env[3]>env[2],transport_gain=env[3]>env[1],transport_equals_full=env[3]==env[4],new_positive=env[3]>0>=env[1],positive=env[3]>0)
                fieldgain|=env[3]>env[1]
                if h<=H:
                    assert env[4]<=actual[1],(d,N,H,env,actual)
                    z['valid_checks']+=1;z['strict_interval_checks']+=env[4]<=actual[0]
                    gap=actual[1]-env[4];min_gap=gap if min_gap is None else min(min_gap,gap)
                if env[3]>0:positive.append(dict(d=d,N=N,H=H,h=h,values=[float(v) for v in env]))
                delta=env[3]-env[1]
                if best is None or delta>best[0]:best=(delta,dict(d=d,N=N,H=H,h=h,e=e,g=F.g,values=[float(v) for v in env],gain=float(delta)))
            z['fields_with_transport_gain']+=fieldgain
    return dict(scope='conditional class-ray envelopes at s=7/8; actual negative fundamental discriminants; shared cyclic subgroup and exact occupancy; local products and scalar min-plus costs separately; no new uniform theorem',limit=limit,caps=CAPS,counts=dict(C),by_cap={n:dict(v) for n,v in by.items()},best=best[1],positive_cases=positive,min_actual_upper_gap=float(min_gap),elapsed_seconds=round(time.monotonic()-t0,3))

if __name__=='__main__':print(json.dumps(run(int(sys.argv[1]) if len(sys.argv)>1 else 5000),indent=2))
