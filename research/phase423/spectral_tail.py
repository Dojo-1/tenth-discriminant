#!/usr/bin/env python3
"""Conductor-only and eight-coefficient Fourier remainder bounds, same finite Abel sum."""
from primitive_tail import *
PI_LO=Q(314159,100000);PI_HI=Q(22,7);K=8

def sqrtbounds(n):
    z=isqrt(n);return z,z+(z*z!=n)

def spectral(d,period):
    s=sum((Q(period[n-1] if n<=d else period[(n-1)%d],n**3) for n in range(1,K+1)),Q(0));err=Q(1,2*K*K)
    a,b=s-err,s+err;assert a>0
    l,u=sqrtbounds(d**5)
    c0l=a*l/(4*PI_HI**3);c0u=b*u/(4*PI_LO**3)
    return Q(sqrtbounds(d**3)[1],12),c0l,c0u,Q(sqrtbounds(d**7)[1],720)

def ce(q):return ceildiv(q.numerator,q.denominator)

class SpectralCover(Cover):
    def __init__(self,pr,powers,bounds):
        super().__init__(pr,powers,1);self.bounds=bounds
    def debts(self,j,b,h):
        C1,_,C20,C3=self.bounds;N=self.N;s1=Q(j+1+b,b);s2=Q(j+1+2*b,b)
        e1=ce(C1*h/N);e3=ce(C20*s1*h/N**2)+ce(C3*s1*s2*h/N**3)
        return e1,min(e1,e3),min(e1,e3)

def run_spectral(limit):
    C=Counter();arms={a:Counter() for a in ('fourier_first','fourier_third','local_third')};failures=[];t=time.monotonic();powers=Powers(limit)
    for d in range(5,limit+1):
        if not fundamental(d):continue
        period=[chi(d,n) for n in range(1,d+1)];A=[0]
        for c in period:A.append(A[-1]+c)
        assert A[-1]==0 and A[:-1]==A[-2::-1]
        mu=sum(A[:-1]);p={'d':d,'mu':mu,'A':A[1:]};bounds=spectral(d,period)
        # Audit only: exact polynomial primitives are not used in Fourier arms.
        local=primitives(period);P20=Q(local['p20'],6*d*d)
        assert bounds[1]<=P20<=bounds[2]
        assert Q(local['c1'],d)<=bounds[0]
        C.update(fields=1,coefficient_checks=1,first_bound_checks=1,character_values=d)
        visits=[];results=[];debts=[]
        for name,arm in zip(arms,('first','third','third')):
            u=Cover(local,powers,1) if name=='local_third' else SpectralCover(p,powers,bounds)
            result=u.cover(arm);results.append(result);z=arms[name];visits.append(u.count[arm+'_nodes']);debts.append(u.debts(1,2,u.endpoint(1,2)[3])[ARMS.index(arm)])
            z.update(passed=result,nodes=u.count[arm+'_nodes'],leaves=u.count[arm+'_leaves'],endpoint_queries=u.count['endpoint_queries'],finite_terms=u.count['finite_terms'])
            z['max_depth']=max(z['max_depth'],u.count[arm+'_depth'])
            if not result:failures.append(dict(d=d,arm=name,fail=u.fail))
        assert not results[0] or results[1]
        C.update(spectral_new_fields=results[1] and not results[0],spectral_fewer_nodes=results[0] and visits[1]<visits[0],spectral_root_debt_gain=debts[1]<debts[0],spectral_exact_node_match=visits[1]==visits[2] and results[1]==results[2],spectral_root_better_than_exact=debts[1]<debts[2])
    return dict(limit=limit,scale=P,K=K,counts=dict(C),arms={k:dict(v) for k,v in arms.items()},failures=failures,elapsed_seconds=round(time.monotonic()-t,3))

if __name__=='__main__':print(json.dumps(run_spectral(int(sys.argv[1]) if len(sys.argv)>1 else 5000),indent=2))
