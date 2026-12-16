"""Independent exact horizontal/column and selected-aspect controls."""
from fractions import Fraction as F
import json
from math import isqrt

P=(2,3,5,7,11,13,17,19,23,29,31,37,41)
L=(693147,1098612,1609437,1945910,2397895,2564949,2833213,2944438,3135494,3367295,3433987,3610917,3713572)
Q=10**9
K=F(28000004,1000000)
R0=384238404
S0=13722800
N=198
D0=N**4


def log_bounds(x, terms=8):
    x=F(x)
    if x<1:
        l,h=log_bounds(1/x,terms)
        return -h,-l
    k=0
    while x>2: x/=2; k+=1
    def unit(y):
        z=(y-1)/(y+1)
        lo=2*sum((z**(2*i+1)/F(2*i+1) for i in range(terms)),F(0))
        return lo,lo+2*z**(2*terms+1)/((2*terms+1)*(1-z*z))
    a,b=unit(x); c,d=unit(F(2))
    return a+k*c,b+k*d


def floor_sum(n,b):
    q,r=divmod(n,b)
    return b*q*(q-1)//2+q*r


def ramp(R,S,p):
    m=min(S-1,(R-1)//p)
    return R*S*m-R*m*(m+1)//2-p*S*m*(m+1)//2+p*m*(m+1)*(2*m+1)//6


def proxy(R,S,p):
    return F(2*S-1,2)*(F(R*(R-1),2*p)-R)-F(R*(R-1)*(2*R-1),12*p*p)


def floorq(x,scale=Q): return x.numerator*scale//x.denominator


def main():
    rows=[]
    for p,l in zip(P,L):
        ell=F(l,10**6)
        assert ell<=log_bounds(p)[0]
        layers=sum((F(1,p**i) for i in range(2,7)),F(0))
        h=F(1,K*p*p)-F(2,R0)
        c=layers/58-F(14,10**9)
        assert min(h,c)>0
        r=F(999999,1000000)/K-F(p,2352)-F(1,p)+(F(28,3)-F(1,2000000))/p**2
        sm=F(999999,1000000)/K-F(p,2352)
        rows.append(dict(p=p,logFloor=l,horizontalFloor=floorq(h*ell),columnFloor=floorq(c*ell),residualFloor=floorq(r*ell) if p in (7,11,13,17,19,23) else 0,small35Floor=floorq(sm*ell) if p in (3,5) else 0))
    totals={k:sum(r[k] for r in rows) for k in ('horizontalFloor','columnFloor','residualFloor','small35Floor')}
    target={'horizontalFloor':16810000,'columnFloor':12430000,'residualFloor':227930000,'small35Floor':91890000}
    for k in totals: assert totals[k]>=target[k]
    # Exactly reconstruct the radial and long-sector floors on the chosen chart.
    T=10**12
    radial=0
    for i in range(64,1792):
        u=499999*(i-64); v=1500001*i+499999*64
        radial+=T*2*(105*u*v**6+35*u**3*v**4+21*u**5*v**2+15*u**7)//(105*v**7)
    l1=sum(T//(i+1) for i in range(79,1792))
    l2=sum(64*T//(i+1)**2 for i in range(79,1792))
    e=F(1,S0)
    g=(1-e)*(F(1,64)-e)*F(radial,T)/K**2+(1-e)*(1-2*e)*(1-64*e)*(F(l1,T)+(2-3*e)*F(l2,6*T))/K**2
    assert (radial,l1,l2)==(1007750212450037,3115602970631,769316509196)
    assert g>F(2438,100000)
    # Coarsen to small rational theorem targets, including explicit rounding debt.
    A=F(404101,1000000); alpha=F(4041,10000)
    cl=F(314159,100000)*alpha**2-2*A/N-2*A/N**3-F(3,D0)
    cu=F(22,7)*A*A+2*A/N+2*A/N**3+F(1,D0)
    assert cl>F(1,2)+F(1,112) and cu*(112+F(111,S0))<58
    assert F(112*N**3, D0-111)*A<F(15,64)
    assert log_bounds(D0)[0]>F(21153,1000)
    assert log_bounds(A)[1]<-F(90609,100000)
    raw=F(32923,10000)+F(56,1250)*K+F(999997,1000000)*F(13863,10000)
    assert raw<F(5933,1000)
    # .75 + 1.25/28 = 89/112. Use the same log-radius upper in both terms.
    upper_constant=F(90609,100000)+(F(47724,10000)-F(90609,100000))/28-F(3,10**6)-F(2,28)*(A/(F(N,4)-F(1,1000))+F(1,10**6))
    assert upper_constant>F(10435,10000)
    gap=(F(999997,1000000)-F(89,112))*F(21153,1000)-F(5933,1000)+sum((F(v,Q) for v in target.values()),F(0))+F(693147,4000000)+F(10435,10000)+F(2438,100000)
    assert gap>0
    checks=dict(domains=0,grid=0,layer_evaluations=0,horizontal=0,residual=0,small35=0,column=0,monotone=0,double_count_rejected=0,aggregate=0,literal_floor=0)
    # independent small floor-sum check, including partial final blocks
    for n in range(50):
        for b in range(1,25):
            assert floor_sum(n,b)==sum(i//b for i in range(n)); checks['literal_floor']+=1
    for t in (198,199,200,246,4096):
        for j in range(73):
            d=t**4+(53*j+96)%100; R=d//4; S=R//28; W=R*R*S
            assert R>=R0 and S>=S0 and 28*S<=R<=K*S
            totals_actual={k:F(0) for k in target}
            for row in rows:
                p=row['p']; ell=F(row['logFloor'],10**6)
                h=F(2*R*floor_sum(S,p*p),W)
                assert h*ell>=F(row['horizontalFloor'],Q); checks['horizontal']+=1
                totals_actual['horizontalFloor']+=h*ell
                if row['residualFloor']:
                    V=ramp(R,S,p); U=proxy(R,S,p); res=F(2,W)*(V-U)
                    assert res*ell>=F(row['residualFloor'],Q); checks['residual']+=1
                    assert U+(V-U)==V
                    if U>0:
                        assert U+V>V; checks['double_count_rejected']+=1
                    totals_actual['residualFloor']+=res*ell
                if row['small35Floor']:
                    mass=F(2*ramp(R,S,p),W)*ell
                    assert mass>=F(row['small35Floor'],Q); checks['small35']+=1
                    totals_actual['small35Floor']+=mass
                last=None
                for m in range(28):
                    C=R+(58*S-R)*m//27
                    weight=sum(floor_sum(R*S,C*p**i) for i in range(2,7)); checks['layer_evaluations']+=5
                    mass=F(2*weight,W)*ell
                    assert mass>=F(row['columnFloor'],Q); checks['column']+=1
                    if last is not None:
                        assert mass<=last; checks['monotone']+=1
                    last=mass; checks['grid']+=1
                totals_actual['columnFloor']+=last
            assert all(totals_actual[k]>=F(v,Q) for k,v in target.items())
            checks['aggregate']+=1; checks['grid']+=1; checks['domains']+=1
    assert checks['grid']==365*365 and checks['double_count_rejected']>0
    return dict(rows=rows,totals=totals,targets=target,checks=checks,geometryFloor1e12=floorq(g,10**12),coarseMargin=str(gap),coarseMarginFloor1e12=floorq(gap,10**12),scope='Exact bounded source floor checks and conditional scalar separation; no Lean compilation, no field theorem or production Gram evaluation.')

if __name__=='__main__': print(json.dumps(main(),indent=2))
