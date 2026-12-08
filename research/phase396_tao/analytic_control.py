#!/usr/bin/env python3
"""Numerical consistency, not rigorous interval validation of Epstein continuation."""
import json
from functools import lru_cache
import mpmath as mp
from phase396 import forms, chi, fundamental, cutoff, norm_count
mp.mp.dps=35

@lru_cache(None)
def local(a,b,d,s):
    s=mp.mpf(s); v=mp.sqrt(d)/(2*a)
    terms=mp.mpf(0)
    for m in range(1,17):
        c=sum(mp.power(m/k,mp.mpf('0.5')-s)*mp.power(k,s-mp.mpf('0.5')) for k in range(1,m+1) if m%k==0)
        terms+=c*mp.cos(mp.pi*b*m/a)*mp.besselk(s-mp.mpf('0.5'),2*mp.pi*v*m)
    B=4*mp.pi**s/mp.gamma(s)*v**(mp.mpf('0.5')-s)*terms
    if s==mp.mpf('0.5'):
        return (mp.euler+mp.log(mp.sqrt(d)/(8*mp.pi*a))+B)/mp.sqrt(a)
    return (mp.zeta(2*s)+mp.beta(s-mp.mpf('0.5'),mp.mpf('0.5'))*v**(1-2*s)*mp.zeta(2*s-1)+B)/a**s

def run():
    records=[];local_checks=0
    for d in (3,4,7,15,20,23,47,56,71,163,427):
        assert fundamental(d)
        qs=forms(d);w=6 if d==3 else 4 if d==4 else 2
        for ss in ('0.5','0.875'):
            s=mp.mpf(ss)
            L=mp.power(d,-s)*sum(chi(-d,n)*mp.zeta(s,mp.mpf(n)/d) for n in range(1,d+1))
            target=mp.zeta(s)*L
            vals=[local(a,b,d,ss) for a,b,c in qs]
            recovered=2*sum(vals)/w
            err=abs(recovered-target)
            assert err<mp.mpf('1e-23'),(d,ss,err)
            for v in vals:
                lower=-(mp.mpf('2.8')*d**mp.mpf('-0.25') if ss=='0.5' else 22*d**mp.mpf('-0.4375'))
                assert v>lower,(d,ss,v,lower)
                local_checks+=1
            records.append(dict(d=d,h=len(qs),s=ss,error=mp.nstr(err,8),global_value=mp.nstr(target,20),principal_value=mp.nstr(2*vals[0]/w,20)))
    return {'precision':mp.mp.dps,'bessel_product_cutoff':16,'checks':len(records),'local_envelope_checks':local_checks,'max_error':mp.nstr(max(mp.mpf(r['error']) for r in records),8),'rows':records,'certified_interval':False}
if __name__=='__main__':print(json.dumps(run(),indent=2))
