#!/usr/bin/env python3
"""Independent numerical Hurwitz-zeta and actual-field controls, not interval proof."""
import json
from fractions import Fraction as F
import mpmath as mp
from genus_cone import chi, l_interval, field, SS, genus_factors, cone_floor
mp.mp.dps=50

def m(x):return mp.mpf(x.numerator)/x.denominator

def hurwitz(D,s):
    q=abs(D);t=m(s)
    return mp.power(q,-t)*sum(chi(D,k)*mp.zeta(t,mp.mpf(k)/q) for k in range(1,q+1))

def main():
    ds=(15,20,24,39,84,120,195,231,455,759,840,935)
    checks=0;nest=0;fieldchecks=0;min_gap=mp.inf;wide=F(0);examples=[]
    for d in ds:
        f=field(d)
        for s,row in zip(SS,f['rows']):
            v=mp.zeta(m(s))*hurwitz(-d,s)
            bound=m(F(row['margin_exact']));assert bound<v,(d,s,bound,v)
            min_gap=min(min_gap,v-bound);fieldchecks+=1
            for u,w in genus_factors(d):
                for D in (u,w):
                    lo,hi=l_interval(D,s);lo2,hi2=l_interval(D,s,1024)
                    x=hurwitz(D,s)
                    assert m(lo)<=x<=m(hi) and m(lo2)<=x<=m(hi2),(D,s,lo,hi,x)
                    assert max(lo,lo2)<=min(hi,hi2),'overlap of certified intervals'
                    wide=max(wide,hi-lo);checks+=2;nest+=1
            if d in (15,84,759):examples.append(dict(d=d,s=str(s),base=row['base'],joint=row['joint'],actual=mp.nstr(v,22)))
    print(json.dumps(dict(precision=mp.mp.dps,fields=list(ds),dirichlet_interval_checks=checks,interval_overlap_checks=nest,global_bound_checks=fieldchecks,largest_interval_width=float(wide),min_actual_minus_certified=float(min_gap),examples=examples,interval_proof=False),indent=2))
if __name__=='__main__':main()
