"""Exact matched source controls; no production Gram evaluation."""
from fractions import Fraction as F
import json

P = (7, 11, 13, 17, 19, 23)
L = (1945910, 2397895, 2564949, 2833213, 2944438, 3135494)
K = F(25000001, 1000000)
EPS = F(1, 1000000)

def coeff(p):
    return (1-EPS)/K - F(p, 1875) - F(1,p) + (F(25,3)-EPS/2)/(p*p)

def weight(R,S,p):
    m=min(S-1,(R-1)//p)
    return R*S*m-R*m*(m+1)//2-p*S*m*(m+1)//2+p*m*(m+1)*(2*m+1)//6

def proxy(R,S,p):
    return F(2*S-1,2)*(F(R*(R-1),2*p)-R)-F(R*(R-1)*(2*R-1),12*p*p)

def log_lower(p):
    y=F(p); k=0
    while y>2: y/=2; k+=1
    def series(x):
        z=(x-1)/(x+1)
        return 2*sum((z**(2*i+1)/F(2*i+1) for i in range(16)),F(0))
    return series(y)+k*series(F(2))

def main():
    checks=dict(cells=0,full_ramp=0,truncated=0,unguarded_failures=0,proxy_lower=0,residual_lower=0,full_weight_addition_rejected=0,aggregate=0,literal=0,invalid_aspect_rejected=0)
    for R in range(1,13):
        for S in range(1,9):
            for p in range(1,14):
                assert weight(R,S,p)==sum(min(r//p,t) for r in range(R) for t in range(S))
                checks['literal']+=1
    rows=[]
    for p,l in zip(P,L):
        assert 0<coeff(p) and F(l,10**6)<=log_lower(p)
        val=coeff(p)*F(l,10**6)
        rows.append(dict(p=p,logFloor=l,gainFloor1e9=val.numerator*10**9//val.denominator))
    gain=sum(F(x['gainFloor1e9'],10**9) for x in rows)
    assert gain>F(17014,100000)
    minimum=None
    for anchor in (1000000,4000000,16000000,36000000,10**12):
        for k in range(73):
            S=anchor+k; proposed=25*S+(37*k)%25
            checks['invalid_aspect_rejected']+=int(proposed>K*S)
            R=25*S+(37*k)%(1+min(24,S//10**6)); W=R*R*S
            assert 25*S<=R<=K*S
            agg=F(0)
            for p in range(1,366):
                V=weight(R,S,p); U=proxy(R,S,p)
                assert U<=V
                checks['proxy_lower']+=1
                full=3*R*S*(S-1)-p*S*(S-1)*(S+1)
                if p*S<=R:
                    assert 6*V==full
                    checks['full_ramp']+=1
                else:
                    checks['truncated']+=1
                    checks['unguarded_failures']+=int(6*V!=full)
                if p in P:
                    residual=F(2,W)*(V-U)
                    assert residual>=coeff(p)
                    agg+=residual*F(L[P.index(p)],10**6)
                    checks['residual_lower']+=1
                    # Adding all of V to the proxy is not a generally valid replacement.
                    if U>0:
                        assert U+V>V
                        checks['full_weight_addition_rejected']+=1
                    assert U+(V-U)==V
                checks['cells']+=1
            assert agg>=gain
            minimum=agg if minimum is None else min(minimum,agg)
            checks['aggregate']+=1
    assert checks['cells']==365*365 and checks['unguarded_failures']>0 and checks['full_weight_addition_rejected']>0
    return dict(checks=checks,rows=rows,gain_floor_1e9=sum(x['gainFloor1e9'] for x in rows),min_observed_floor_1e12=minimum.numerator*10**12//minimum.denominator,scope='Finite exact controls on valuationWeight and uniformValuationLower; not a new field bound or full Gram.')

if __name__=='__main__':
    print(json.dumps(main(),indent=2))
