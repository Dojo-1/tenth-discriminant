#!/usr/bin/env python3
"""Additional direct-form and numerical known-answer controls (not interval proof)."""
from spectral import *
from phase396 import forms,chi_prime
from math import isqrt
import mpmath as mp

def branch_witnesses():
    seen={}; ps=(2,3,5,7); X=256
    for d in range(4*X*X+1,300000):
        if not fundamental(d):continue
        sig=tuple(chi_prime(-d,p) for p in ps)
        if 0 in sig or sig in seen:continue
        direct=Counter(a for a,b,c in forms(d));sigmap=dict(zip(ps,sig));nchecks=0
        for n in range(1,X+1):
            fs=factors(n)
            if any(p not in ps for p,k in fs):continue
            expected=2**len(fs) if all(sigmap[p]==1 for p,k in fs) else 0
            assert expected==direct[n]==shell(d,n),(d,n,expected,direct[n])
            nchecks+=1
        seen[sig]=dict(d=d,signature=sig,checks=nchecks,h=sum(direct.values()))
        if len(seen)==16:break
    assert len(seen)==16
    return list(seen.values())

def analytic():
    from analytic_control import local
    mp.mp.dps=35; n=0; smallest=None
    for d in (211,427,1003,2003,10007,19991):
        assert fundamental(d); qs=forms(d)
        for c in (F(1,10),F(1,100),F(3,1000),F(1)):
            if costs(d,c) is None:continue
            s=1-mp.mpf(c.numerator)/c.denominator/mp.log(d)
            for i in sorted({0,len(qs)//2,len(qs)-1}):
                a,b,z=qs[i]; value=local(a,b,d,str(s)); P,N,E,_,_=costs(d,c)
                conv=lambda x:mp.mpf(x.numerator)/x.denominator
                bound=conv(A-DELTA-P if a==1 else max(-N,A/a-P-E))
                assert value>bound,(d,a,s,value,bound)
                gap=value-bound;smallest=gap if smallest is None else min(smallest,gap);n+=1
    return dict(local_checks=n,min_gap=mp.nstr(smallest,15),precision=mp.mp.dps,interval_proof=False)

if __name__=='__main__':
    witnesses=branch_witnesses();print(json.dumps(dict(branch_witnesses=witnesses,branch_shell_checks=sum(x['checks'] for x in witnesses),analytic=analytic(),banks_external_input=[cutoff(H,F(3,1000)) for H in (1,10,100,1000)]),indent=2))
