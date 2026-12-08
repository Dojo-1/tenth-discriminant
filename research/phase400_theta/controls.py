#!/usr/bin/env python3
"""Independent form enumeration and numerical theta normalization tests."""
from theta_breath import *
from phase396 import forms, fundamental, chi_prime, chi, norm_count
from collections import Counter
from scipy.special import gamma,gammaincc
import numpy as np
import mpmath as mp
from analytic_control import local


def witnesses():
    seen={};ps=(2,3,5,7);X=64
    for d in range(4*X*X+1,200001):
        if not fundamental(d):continue
        ss=tuple(chi_prime(-d,p) for p in ps)
        if ss in seen:continue
        P,S,hist=occupation(dict(zip(ps,ss)),X)
        ref=Counter(a for a,b,c in forms(d));checks=0
        for n in range(1,X+1):
            if any(p not in ps for p,k in factors(n)):continue
            assert hist.get(n,0)==ref[n],(d,ss,n,hist.get(n,0),ref[n])
            checks+=1
        assert P<=sum(ref.values()) and sum((F(w,n) for n,w in hist.items()),F(0))==S
        seen[ss]={'d':d,'signature':ss,'h':sum(ref.values()),'P':P,'shell_checks':checks}
        if len(seen)==81:break
    assert len(seen)==81,('missing signatures',len(seen))
    return list(seen.values())


def theta_controls():
    mp.mp.dps=35; n=0;worst=0.; worst_global=0.;min_gap=float('inf');gauge=0;global_checks=0
    rows=[];N=1024;ns=np.arange(1,N+1,dtype=float)
    for d in (15,23,31,47,163,427):
        qs=forms(d);x=2*np.pi/np.sqrt(d)
        # Independent lattice-vector counts, no class-number or analytic fit.
        rs=np.array([[norm_count(q,k) for k in range(1,N+1)] for q in qs],dtype=float)
        for s in (.5,.875,.96):
            vals=np.array([float(local(a,b,d,str(s))) for a,b,c in qs])
            all_z=float(mp.zeta(s)*mp.power(d,-mp.mpf(s))*sum(chi(-d,k)*mp.zeta(s,mp.mpf(k)/d) for k in range(1,d+1)))
            e=1-s;checkvals=[]
            for T in (.5,1.,2.):
                k1=(x*ns)**(-s)*gamma(s)*gammaincc(s,x*ns*T)
                k2=(x*ns)**(-e)*gamma(e)*gammaincc(e,x*ns/T)
                out=(rs@(k1+k2)-T**s/s-T**(-e)/e)*x**s/(2*gamma(s))
                err=float(max(abs(out-vals)));ge=abs(float(sum(out))-all_z)
                assert err<2e-10 and ge<2e-10,(d,s,T,err,ge)
                worst=max(worst,err);worst_global=max(worst_global,ge);n+=len(qs);global_checks+=1;checkvals.append(out)
            for v in checkvals[1:]:
                assert max(abs(v-checkvals[0]))<2e-10;gauge+=len(qs)
            for q,v in zip(qs,vals):
                a=q[0]
                for M in (0,1,4,16):
                    # exact theorem uses arbitrary finite selected ideals; (m)I is an explicit subset.
                    S=sum((a*k*k)**(-s) for k in range(1,M+1))
                    lower=S-x**s*(1+2*M)**e/(2*gamma(s)*s*e)
                    gap=float(v-lower);assert gap>0,(d,s,q,M,gap);min_gap=min(min_gap,gap)
            rows.append({'d':d,'h':len(qs),'s':s})
    return {'norm_cutoff':N,'scipy_precision':'float64','mpmath_decimal_precision':35,'class_theta_comparisons':n,'global_zeta_comparisons':global_checks,'scale_invariance_comparisons':gauge,'local_envelope_checks':4*sum(r['h'] for r in rows),'max_local_error':worst,'max_global_error':worst_global,'min_local_lower_bound_gap':min_gap,'interval_proof':False}


if __name__=='__main__':
    w=witnesses();print(json.dumps({'witnesses':w,'shell_checks':sum(x['shell_checks'] for x in w),'theta':theta_controls()},indent=2))
