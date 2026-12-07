#!/usr/bin/env python3
"""Primitive norm refinement of Phase420 transport; exact scalar gcd only."""
from transport import *
from math import gcd


def chart(d,q):
    a,b,_=q;eps=d%2
    return a,((eps+b)//2)%a


def primitive_bound(d,I,J):
    a,r=chart(d,I);b,s=chart(d,J);eps=d%2;c=(d+eps)//4
    t=gcd(a,b,eps-r-s)
    # Independent lattice-content audit; not used to obtain t.
    raw=gcd(a*b,a*s,a,b*r,b,r*s-c,eps-r-s)
    assert t==raw and a*b%(t*t)==0
    return a*b//(t*t),t


def run_refined(limit=2000):
    C=Counter();by={n:Counter() for n in CAPS};best=None;t0=time.monotonic()
    for d in range(5,limit+1):
        if not fundamental(d):continue
        F=Field(d);_,B=F.subgroup();e=len(B);C.update(fields=1,setup_products=F.products)
        M,null,L,lo,base=analytic_tables(d);sigs=signatures(d);I=moments(d,S)
        pending=[]
        for N in CAPS:
            A=F.seeds(N,B);before=F.products;groups=offset_partition(F,A,B);cost=F.products-before
            k=Counter(F.sig(r) for r in groups);cap=F.g*e*max(k.values())
            gains=[defaultdict(Q) for _ in range(4)];vectors=[];z=by[N]
            for r,obs in groups.items():
                g=F.sig(r);plain=[];primitive=[]
                for j in range(e):
                    if j in obs:
                        a=obs[j][0];plain.append(a);primitive.append(a)
                        for arm in gains[:3]:arm[g]+=L[a]-base
                        continue
                    u=v=M
                    for i,x in obs.items():
                        b=B[(j-i)%e];p,t=primitive_bound(d,x,b)
                        u=min(u,x[0]*b[0]);v=min(v,p)
                        z.update(candidate_pairs=1,nontrivial_content=t>1)
                    assert 1<=v<=u<=M
                    plain.append(u);primitive.append(v)
                    z.update(unobserved=1,strict_norm_gain=v<u)
                    gains[1][g]+=lo[u]-base;gains[2][g]+=lo[v]-base
                vectors.append((r,obs,plain,primitive))
            before=F.products;seen=set()
            for r,obs,U,V in vectors:
                g=F.sig(r)
                for j,b in enumerate(B):
                    x=b if r==F.identity else r if j==0 else F.mul(r,b)
                    assert x not in seen and x[0]<=V[j]<=U[j] and F.sig(x)==g
                    if j in obs:assert obs[j]==x
                    seen.add(x);gains[3][g]+=L[x[0]]-base
            z.update(tests=1,membership_products=cost,saturation_products=F.products-before,slots=len(seen))
            assert all(gains[3][g]>=gains[2][g]>=gains[1][g]>=gains[0][g] for g in sigs)
            pending.append((N,cap,gains,seen))
        Qforms=set(forms(d));h=len(Qforms);C['forms']+=h;assert h%(F.g*e)==0
        actual=mul_interval(zeta_interval(),l_interval(-d,S))
        for N,cap,gains,seen in pending:
            assert seen<=Qforms and cap<=h;z=by[N];fieldgain=False
            for H in sorted(set(HS+(h,))):
                q=(H//(F.g*e))*e
                if F.g*q<cap:continue
                env=[cone(sigs,{g:q*base+gain[g] for g in sigs},I) for gain in gains]
                assert all(a<=b for a,b in zip(env,env[1:])),(d,N,H,env)
                z.update(envelopes=1,plain_gain=env[1]>env[0],primitive_gain=env[2]>env[1],primitive_equals_full=env[2]==env[3],new_positive=env[2]>0>=env[1],positive=env[2]>0)
                fieldgain|=env[2]>env[1]
                if h<=H:
                    assert env[3]<=actual[1]
                    z['valid_checks']+=1;z['strict_interval_checks']+=env[3]<=actual[0]
                delta=env[2]-env[1]
                if best is None or delta>best[0]:best=(delta,dict(d=d,N=N,H=H,h=h,g=F.g,e=e,values=[float(v) for v in env],gain=float(delta)))
            z['fields_with_primitive_gain']+=fieldgain
    return dict(scope='primitive content gcd refinement; same observed cosets; exact rational envelope; independent lattice-content and actual reduced-class audit; scalar candidate count excludes audits',limit=limit,caps=CAPS,counts=dict(C),by_cap={n:dict(v) for n,v in by.items()},best=best[1],elapsed_seconds=round(time.monotonic()-t0,3))

if __name__=='__main__':print(json.dumps(run_refined(int(sys.argv[1]) if len(sys.argv)>1 else 2000),indent=2))
