#!/usr/bin/env python3
"""Independent exact enumeration of quadratic-form shells versus four ray families."""
from collections import Counter
from math import isqrt,gcd
from pathlib import Path
import json,sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'phase417'))
from ambiguous_capacity import fundamental,forms

def shell_counts(d,q,N):
    a,b,c=q;out=Counter()
    # 4a Q(u,v)=(2a*u+b*v)^2+d*v^2. Integer exact coordinate bounds.
    V=isqrt(4*a*N//d)
    for v in range(-V,V+1):
        W=isqrt(4*a*N-d*v*v)
        lo=-((W+b*v)//(2*a));hi=(W-b*v)//(2*a)
        for u in range(lo,hi+1):
            if u<0 or (u==0 and v<=0):continue # choose exactly one of +/-
            n=a*u*u+b*u*v+c*v*v
            assert 0<n<=N
            out[n]+=1
    return out

def rays(q,N):
    a,b,c=q;out=Counter()
    for n in (a,c,a+b+c,a-b+c):
        for m in range(1,isqrt(N//n)+1):out[n*m*m]+=1
    return out

def run(limit=2000,N=128):
    C=Counter();bad=None
    for d in range(5,limit+1):
        if not fundamental(d):continue
        C['fields']+=1
        for q in forms(d):
            C['forms']+=1
            A=shell_counts(d,q,N);B=rays(q,N)
            assert all(B[n]<=A[n] for n in B),(d,q,A,B)
            C['shell_checks']+=N;C['four_ray_occurrences']+=sum(B.values());C['actual_occurrences']+=sum(A.values())
            if bad is None:
                # Double-credit the first ray; find a genuine multiplicity violation.
                a=q[0];bad_shell=next((m*m*a for m in range(1,isqrt(N//a)+1) if B[m*m*a]+1>A[m*m*a]),None)
                if bad_shell is not None:bad=dict(d=d,form=q,n=bad_shell,actual=A[bad_shell],duplicated=B[bad_shell]+1)
    assert bad is not None
    return dict(limit=limit,norm_cutoff=N,counts=dict(C),duplicate_ray_negative_control=bad)

if __name__=='__main__':print(json.dumps(run(),indent=2))
