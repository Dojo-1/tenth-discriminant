#!/usr/bin/env python3
"""Phase424: one-sided P4 extremal remainder, exact directed half-period transport."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'phase423'))
from spectral_tail import *


def fl(q):return q.numerator//q.denominator

def L_interval(period,k,K=8):
    z=sum((Q(period[(n-1)%len(period)],n**k) for n in range(1,K+1)),Q(0));e=Q(1,(k-1)*K**(k-1))
    assert z>e
    return z-e,z+e


def fourth_bounds(d,period):
    a,b=L_interval(period,5);l,u=sqrtbounds(d**9);f=2-Q(period[1],16)
    return f*a*l/(16*PI_HI**5),f*b*u/(16*PI_LO**5)


def exact_fourth(d,period,p20):
    t=Q(d,2);mu=sum((d-n)*c for n,c in enumerate(period,1));assert mu%d==0;mu//=d
    # P4(t)-P4(0) = P2(0)t^2/2 + integral twice of F2.
    return p20*t*t/2+(Q(sum(c*(d-2*n)**4 for n,c in enumerate(period,1) if 2*n<d),16)-mu*t**4)/24


class ExtremalCover:
    def __init__(self,d,period,powers,bounds,fourth,half):
        self.d=d;self.pow=powers;self.N=Q(d,2) if half else Q(d);self.q=2 if half else 1
        self.Ni=d;self.bounds=bounds;self.fourth=fourth;self.cache={};self.count=Counter();self.fail={}
        # For odd d, include the final half interval exactly. Normalize L/s by q^s.
        A=0;self.terms=[];self.mu=sum((d-n)*c for n,c in enumerate(period,1))
        assert self.mu>0 and self.mu%d==0 and sum(period)==0
        for n in range(1,(d-1)//self.q+1):
            A+=period[n-1];self.terms.append((self.q*n,min(d,self.q*(n+1)),A))
        assert self.terms[-1][1]==d
        self.p2factor=1-Q(period[1],4) if half else -1
        self.half=half
    def endpoint(self,j,b):
        while b>1 and j%2==0:j//=2;b//=2
        key=(j,b)
        if key not in self.cache:
            lo,hi=self.pow.get(j,b);ap=an=0;N=self.Ni
            for n,m,a in self.terms:
                if a>0:ap+=a*max(0,lo[n]-hi[m])
                elif a<0:an-=a*(hi[n]-lo[m])
            self.cache[key]=(ap*b//j,ceildiv(an*b,j),self.mu*lo[N]*b//(self.d*j),lo[N],hi[N])
            self.count.update(endpoint_queries=1,finite_terms=len(self.terms))
        return self.cache[key]
    def credits(self,j,b,A,B):
        C1,C20l,C20u,C3=self.bounds;N=self.N;slo=Q(j,b);shi=Q(j+1,b)
        first=-ce(C1*A[4]/N)
        # -(s+1)*P2(N)*N^(-s-2); normalization q^-s already in endpoint powers.
        bc=fl(self.p2factor*C20l*(slo+1)*B[3]/N**2) if self.half else -ce(C20u*(shi+1)*A[4]/N**2)
        third=bc-ce(C3*(shi+1)*(shi+2)*A[4]/N**3)
        fourth=bc-ce(self.fourth*(shi+1)*(shi+2)*(shi+3)*A[4]/N**4)
        return dict(first=first,third=max(first,third),extremal=max(first,third,fourth))
    def cover(self,arm,j=1,b=2):
        self.count['nodes']+=1;A=self.endpoint(j,b);B=self.endpoint(j+1,b)
        z=B[0]-A[1]+B[2]+self.credits(j,b,A,B)[arm]
        if z>0:
            self.count['leaves']+=1;self.count['depth']=max(self.count['depth'],b.bit_length()-2);self.count['margin']=min(z,self.count.get('margin',z));return True
        if b>=2**15 or self.count['nodes']>=4096:
            self.fail=dict(j=j,b=b,lower_scaled=z);return False
        return self.cover(arm,2*j,2*b) and self.cover(arm,2*j+1,2*b)


def run(limit=5000):
    start=time.monotonic();powers=Powers(limit);C=Counter();by={k:Counter() for k in ('full_third','full_extremal','half_first','half_third','half_extremal','half_exact_boundary')};fails=[];samples={}
    for d in range(5,limit+1):
        if not fundamental(d):continue
        period=[chi(d,n) for n in range(1,d+1)]
        assert all(c==other_chi(d,n) for n,c in enumerate(period,1))
        assert period[0]==1 and period[-1]==0 and all(period[n-1]==-period[d-n-1] for n in range(1,d))
        C.update(fields=1,character_values=d)
        bounds=spectral(d,period);fl4,fu4=fourth_bounds(d,period)
        pr=primitives(period);P20=Q(pr['p20'],6*d*d);F4=exact_fourth(d,period,P20)
        assert bounds[1]<=P20<=bounds[2] and 0<fl4<=F4<=fu4,(d,F4,fl4,fu4)
        # Verify P2 half boundary identity independently using F2 polynomial.
        t=Q(d,2);p2half=P20+(Q(sum(c*(d-2*n)**2 for n,c in enumerate(period,1) if 2*n<d),4)-Q(pr['mu'],d)*t*t)/2
        assert p2half==(Q(period[1],4)-1)*P20<0
        C.update(p2_half_identity_checks=1,p4_interval_checks=1)
        records={}
        for name in by:
            half=name.startswith('half');arm='extremal' if name.endswith(('extremal','boundary')) else name.split('_')[1]
            local=name=='half_exact_boundary';B=(bounds[0],P20,P20,bounds[3]) if local else bounds
            u=ExtremalCover(d,period,powers,B,(F4 if local else fu4) if half else Q(0),half)
            ok=u.cover(arm);z=by[name];z.update(passed=ok,nodes=u.count['nodes'],endpoint_queries=u.count['endpoint_queries'],finite_terms=u.count['finite_terms'],leaves=u.count['leaves']);z['max_depth']=max(z['max_depth'],u.count['depth']);
            if ok:z['min_margin']=min(z.get('min_margin',u.count['margin']),u.count['margin'])
            else:fails.append(dict(d=d,arm=name,fail=u.fail))
            records[name]=(ok,u.count['nodes'],u.count['finite_terms'])
        for a,b in (('full_third','full_extremal'),('half_first','half_third'),('half_third','half_extremal'),('half_extremal','half_exact_boundary')):
            assert not records[a][0] or records[b][0]
            if records[a][0]:assert records[b][1]<=records[a][1]
            C[a+'_to_'+b+'_new_fields']+=records[b][0] and not records[a][0]
            C[a+'_to_'+b+'_fewer_nodes']+=records[a][0] and records[b][1]<records[a][1]
        if d in (19,43,127,163,1411,2787):samples[str(d)]=records
    return dict(limit=limit,scale=P,counts=dict(C),arms={k:dict(v) for k,v in by.items()},failures=fails,samples=samples,power_table_new_endpoints=powers.calls,elapsed_seconds=round(time.monotonic()-start,3))

if __name__=='__main__':print(json.dumps(run(int(sys.argv[1]) if len(sys.argv)>1 else 5000),indent=2))
