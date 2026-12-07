#!/usr/bin/env python3
"""Phase423: exact polynomial primitives and matched dyadic sign coverage."""
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path
from math import isqrt
import sys,json,time
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'phase422'))
from moment_sign import P,chi,other_chi,fundamental,ceildiv
from uniform_abel import Powers
from resolvent_sign import abel

ARMS=('first','second','third')

def primitives(period,primitive=True):
    d=len(period); A=[0]
    for c in period:A.append(A[-1]+c)
    assert A[-1]==0 and A[:-1]==A[-2::-1]
    mu=sum(A[:-1]); B=[d*a-mu for a in A[:-1]]
    U=[0];V=[0]
    for b in B:
        V.append(V[-1]+2*U[-1]+b);U.append(U[-1]+b)
    assert U[-1]==V[-1]==0 and U==[-u for u in U[::-1]] and V==V[::-1]
    # U=d*P1; V=2d*F2, where F2 is the uncentered integral of P1.
    w=sum(3*v+3*u+b for v,u,b in zip(V,U,B))
    # mean F2=w/(6*d^2). P2=F2-mean(F2).
    Z=[0]; c3=0; mn2=0; mx2=0
    for v,u,b in zip(V,U,B):
        c1=3*d*v-w;c2=3*d*u;c=d*b
        z=Z[-1];Z.append(z+c1+c2+c)
        # Bernstein control numerators, denominators 2d and 18d^2 respectively.
        mn2=min(mn2,v,v+u,v+2*u+b);mx2=max(mx2,v,v+u,v+2*u+b)
        c3=max(c3,abs(3*z),abs(3*z+c1),abs(3*z+2*c1+c2),abs(3*Z[-1]))
    assert Z[-1]==0 and Z==[-z for z in Z[::-1]]
    c1=max(map(abs,U)); p20=-w
    if primitive:
        # Gauss-sum Fourier norm bounds at endpoints, without floating point.
        assert 144*c1*c1<=d**5
        assert all(720**2*z*z<=36*d**11 for z in Z)
        assert p20>0 # via L(3,chi)>0; additionally checked exactly
    return dict(d=d,mu=mu,A=A[1:],c1=c1,mn2=mn2,mx2=mx2,p20=p20,c3=c3,zmax=max(map(abs,Z)))

class Cover:
    def __init__(self,pr,powers,m):
        self.pr=pr;self.pow=powers;self.N=m*pr['d'];self.A=pr['A']*m;self.cache={};self.count=Counter();self.fail={}
        assert pr['mu']>0
    def endpoint(self,j,b):
        while b>1 and j%2==0:j//=2;b//=2
        key=(j,b)
        if key not in self.cache:
            lo,hi=self.pow.get(j,b);N=self.N;d=self.pr['d'];ap=an=0
            for i,a in enumerate(self.A[:-1],1):
                if a>0:ap+=a*max(0,lo[i]-hi[i+1])
                elif a<0:an-=a*(hi[i]-lo[i+1])
            self.cache[key]=(ap*b//j,ceildiv(an*b,j),self.pr['mu']*lo[N]*b//(d*j),hi[N])
            self.count.update(endpoint_queries=1,finite_terms=N-1)
        return self.cache[key]
    def debts(self,j,b,h):
        p=self.pr;d=p['d'];N=self.N;s1=j+1+b;s2=j+1+2*b
        e1=ceildiv(p['c1']*h,d*N)
        e2=ceildiv(-p['mn2']*s1*h,2*d*b*N*N)
        # P2(0)>=0 for true odd quadratic characters. Dropping a positive
        # correction is conservative for a synthetic period with P2(0)<0.
        e3=ceildiv(max(0,p['p20'])*s1*h,6*d*d*b*N*N)+ceildiv(p['c3']*s1*s2*h,18*d*d*b*b*N**3)
        return e1,min(e1,e2),min(e1,e2,e3)
    def cover(self,arm,j=1,b=2):
        self.count[arm+'_nodes']+=1
        A=self.endpoint(j,b);B=self.endpoint(j+1,b);debt=self.debts(j,b,A[3]);idx=ARMS.index(arm)
        v=B[0]-A[1]+B[2]-debt[idx]
        if v>0:
            self.count[arm+'_leaves']+=1;self.count[arm+'_depth']=max(self.count[arm+'_depth'],b.bit_length()-2)
            k=arm+'_margin';self.count[k]=min(self.count.get(k,v),v);return True
        if b>=2**15 or self.count[arm+'_nodes']>=4096:
            self.fail[arm]=dict(j=j,b=b,lower_scaled=v);return False
        return self.cover(arm,2*j,2*b) and self.cover(arm,2*j+1,2*b)

def run(limit):
    t=time.monotonic();Pows=Powers(2*limit);C=Counter();by={1:Counter(),2:Counter()};examples={};fail=[];maxc=None
    for d in range(5,limit+1):
        if not fundamental(d):continue
        period=[chi(d,n) for n in range(1,d+1)]
        assert period[-1]==0 and period[0]==1 and all(period[n-1]==-period[d-n-1] for n in range(1,d))
        assert all(c==other_chi(d,n) for n,c in enumerate(period,1))
        p=primitives(period);C.update(fields=1,character_values=d,primitive_intervals=d,F2_nonpositive_bernstein=p['mx2']==0)
        ratio=Q(144*p['c1']**2,d**5)
        if maxc is None or ratio>maxc[0]:maxc=(ratio,d)
        # Independent direct 7/8 interval for each field.
        lo,hi,k=abel(d,period);assert hi>0
        C.update(direct_positive=lo>0,direct_unresolved=lo<=0)
        for m,Z in by.items():
            u=Cover(p,Pows,m);debt=u.debts(1,2,u.endpoint(1,2)[3]);ok=[u.cover(a) for a in ARMS]
            assert all(not a or b for a,b in zip(ok,ok[1:]))
            for i in range(2):
                if ok[i]:assert u.count[ARMS[i+1]+'_nodes']<=u.count[ARMS[i]+'_nodes']
            Z.update(fields=1,second_root_gain=debt[1]<debt[0],third_root_gain=debt[2]<debt[1],second_only=ok[1] and not ok[0],third_only=ok[2] and not ok[1],second_fewer_nodes=ok[0] and u.count['second_nodes']<u.count['first_nodes'],third_fewer_nodes=ok[1] and u.count['third_nodes']<u.count['second_nodes'])
            for a,x in zip(ARMS,ok):Z[a+'_pass']+=x
            for k,v in u.count.items():
                if k.endswith('_depth'):Z[k]=max(Z[k],v)
                elif k.endswith('_margin'):Z[k]=min(Z.get(k,v),v)
                else:Z[k]+=v
            if not all(ok):fail.append(dict(d=d,periods=m,passed=dict(zip(ARMS,ok)),fail=u.fail))
            if d in (19,43,67,163,232,1411):examples[f'{d}/{m}']=dict(nodes={a:u.count[a+'_nodes'] for a in ARMS},passed=ok,root_debts_scaled=debt)
    # Synthetic negative control from Phase422: not a character.
    d=64;period=[0]*d;period[0]=1
    for n in range(2,11):period[n-1]=-1
    for n in range(11,d//2):period[n-1]=1
    for n in range(1,d//2):period[d-n-1]=-period[n-1]
    lo,hi,k=abel(d,period);assert hi<0
    p=primitives(period,False);u=Cover(p,Pows,1);hostile=[u.cover(a) for a in ARMS];assert not any(hostile)
    return dict(limit=limit,scale=P,counts=dict(C),by_periods={m:dict(z) for m,z in by.items()},max_fourier_bound_ratio_squared={'d':maxc[1],'ratio':str(maxc[0])},examples=examples,failures=fail,hostile={'direct_interval_scaled':[lo,hi],'passed':hostile},shared_power_table_new_endpoints=Pows.calls,elapsed_seconds=round(time.monotonic()-t,3))

if __name__=='__main__':print(json.dumps(run(int(sys.argv[1]) if len(sys.argv)>1 else 2000),indent=2))
