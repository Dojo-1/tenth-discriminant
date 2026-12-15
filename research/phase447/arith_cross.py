"""Independent exact floor-sum control of Phase445 arithmetic transports.
Capacity C is a guarded hypothetical column count, not a counted ellipse.
No production Gram or number-field claim follows from these finite tests.
"""
from fractions import Fraction as F
import json
from pathlib import Path

P = (2,3,5,7,11,13,17,19,23,29,31,37,41)
LOG = (693147,1098612,1609437,1945910,2397895,2564949,2833213,2944438,3135494,3367295,3433987,3610917,3713572)
COLUMN = (6456593,3506695,1547030,890919,419195,316175,200294,165548,119147,79728,70988,52111,43523)
TEN = (0,0,0,1588493,792687,607083,392134,326247,237081,160149,142926,105497,88358)
K = F(25000001,1000000)
R0 = 975000000

def floors(n,q):
    a,b = divmod(n,q)
    return q*a*(a-1)//2+a*b

def log_interval(x):
    def unit(y):
        z=(y-1)/(y+1)
        n=16
        lo=2*sum((z**(2*k+1)/F(2*k+1) for k in range(n)), F(0))
        return lo,lo+2*z**(2*n+1)/((2*n+1)*(1-z*z))
    y=F(x); k=0
    while y>2:
        y/=2; k+=1
    lo,hi=unit(y); a,b=unit(F(2))
    return lo+k*a,hi+k*b

def main():
    checks={k:0 for k in ('literal_floor_replay','log_enclosures','domains','capacity_prime_cells','aggregate_cells','layer_checks','ten_checks','capacity_monotonicity','missing_p2_rejected','missing_p7_rejected','missing_layer_rejected','invalid_capacity_rejected','off_by_one_detected')}
    for n in range(129):
        for q in range(1,65):
            v=floors(n,q)
            assert v==sum(i//q for i in range(n))
            checks['literal_floor_replay']+=1
            if n>=q:
                assert floors(n+1,q)>v
                checks['off_by_one_detected']+=1
    for p,l in zip(P,LOG):
        lo,hi=log_interval(p)
        assert F(l,10**6)<=lo<=hi<=F(l+1,10**6)
        checks['log_enclosures']+=1
    # 5 fourth-root anchors, 73 distinct residues per anchor. Independent
    # deterministic residue ordering, not the Phase446 offset generator.
    offsets=tuple((53*i+7)%100 for i in range(73))
    anchors=(250,251,253,4096,10**6)
    minimum_column=None; minimum_ten=None
    worst_col_omitted=F(0); worst_ten_omitted=F(0)
    residues=set()
    for a in anchors:
        for o in offsets:
            D=a**4+o; R=D//4; S=R//25; N=R*S; W=R*R*S
            assert D>=250**4 and S>=39000000 and R>=R0 and 25*S<=R<=K*S
            checks['domains']+=1; residues.add(D%100)
            capacities=tuple(R+(52*S-R)*k//27 for k in range(28))
            assert len(set(capacities))==28
            assert capacities[0]==R and capacities[-1]==52*S
            assert not (R<=52*S+1<=52*S)
            checks['invalid_capacity_rejected']+=1
            col_lo=F(0); ten_lo=F(0); omit2_hi=F(0); omit7_hi=F(0)
            for p,l,c,t in zip(P,LOG,COLUMN,TEN):
                layers=sum((F(1,p**e) for e in range(2,7)),F(0))
                prev=None
                for C in capacities:
                    costs=[floors(N,C*p**e) for e in range(2,7)]
                    for e,v in zip(range(2,7),costs):
                        assert F(2*v,W)>=F(S,C*p**e)-F(1,R)
                        checks['layer_checks']+=1
                    coeff=F(2*sum(costs),W)
                    assert coeff>=F(S,C)*layers-F(5,R)>=layers/52-F(6,10**9)
                    assert coeff*F(l,10**6)>=F(c,10**9)
                    if prev is not None:
                        assert coeff<=prev
                        checks['capacity_monotonicity']+=1
                    prev=coeff
                    checks['capacity_prime_cells']+=1
                col_lo+=coeff*F(l,10**6)
                if p!=2:
                    omit2_hi+=coeff*F(l+1,10**6)
                if p>=7:
                    h=F(2*R*floors(S,p*p),W)
                    assert h>=F(1,1)/(K*p*p)-F(2,R0)
                    assert h*F(l,10**6)>=F(t,10**9)
                    ten_lo+=h*F(l,10**6)
                    if p!=7:
                        omit7_hi+=h*F(l+1,10**6)
                    checks['ten_checks']+=1
            # 365th observation: paired aggregate at the worst allowed C.
            assert col_lo>=F(sum(COLUMN),10**9)>F(1386,100000)
            assert ten_lo>=F(sum(TEN),10**9)>F(111,25000)
            checks['aggregate_cells']+=1
            # Upper log bounds make omitted-term controls genuine failures,
            # not merely failures of a conservative lower-bound certificate.
            assert omit2_hi<F(1386,100000)
            assert omit7_hi<F(111,25000)
            checks['missing_p2_rejected']+=1; checks['missing_p7_rejected']+=1
            # Omit e=2 for every column prime, keeping the exact other layers.
            truncated=sum((F(2*sum(floors(N,52*S*p**e) for e in range(3,7)),W)*F(l+1,10**6) for p,l in zip(P,LOG)),F(0))
            assert truncated<F(1386,100000)
            checks['missing_layer_rejected']+=1
            minimum_column=col_lo if minimum_column is None else min(minimum_column,col_lo)
            minimum_ten=ten_lo if minimum_ten is None else min(minimum_ten,ten_lo)
            worst_col_omitted=max(worst_col_omitted,omit2_hi)
            worst_ten_omitted=max(worst_ten_omitted,omit7_hi)
    cells=checks['capacity_prime_cells']+checks['aggregate_cells']
    assert cells==365*365 and checks['domains']==365
    def floor12(x):return str(x.numerator*10**12//x.denominator)
    def ceil12(x):return str(-(-x.numerator*10**12//x.denominator))
    return {'checks':checks,'cross_cells':cells,'anchors':list(anchors),'offsets':list(offsets),'residue_coverage':len(residues),'min_column_floor_1e12':floor12(minimum_column),'min_ten_floor_1e12':floor12(minimum_ten),'max_omitted_p2_ceil_1e12':ceil12(worst_col_omitted),'max_omitted_p7_ceil_1e12':ceil12(worst_ten_omitted),'scope':'365 domains x (13 primes x 28 guarded hypothetical capacities + 1 aggregate). Exact floor counts and directed logs; not actual ellipse enumeration, Gram evaluation, universal theorem or independent human review.'}

if __name__=='__main__':
    print(json.dumps(main(),indent=2))
