#!/usr/bin/env python3
"""Exact finite character cone tests and numerical actual-field controls."""
from fractions import Fraction as F
from itertools import product
from math import lcm
from pathlib import Path
import sys,json
ROOT=Path(__file__).resolve().parent.parent
sys.path[:0]=[str(ROOT/p) for p in ('phase396_tao','phase397_simultaneum','phase399_spectral','phase400_theta')]
from full_ray import PI_LO,PI_HI,Z2_LO,GAMMA_LO
from phase396 import forms,norm_count

# Small exact cyclotomic fields: basis 1,w with w^2=-1-w (m=3) or -1 (m=4).
def root(m,k):
    return {2:((1,0),(-1,0)),3:((1,0),(0,1),(-1,-1)),4:((1,0),(0,1),(-1,0),(0,-1))}[m][k%m]
def mul(m,u,v):
    a,b=u;c,d=v
    return a*c-b*d,a*d+b*c-(b*d if m==3 else 0)
def add(us):return tuple(map(sum,zip(*us)))
def scale(k,u):return tuple(k*x for x in u)
def model(ds):
    g=list(product(*(range(d) for d in ds))); m=lcm(*ds); h=len(g)
    exponent=lambda k,x:sum(a*b*(m//d) for a,b,d in zip(k,x,ds))%m
    C=[[root(m,exponent(k,x)) for x in g] for k in g]
    Cbar=[[root(m,-exponent(k,x)) for x in g] for k in g]
    return g,m,C,Cbar

def transform(C,r):return [add([scale(v,z) for v,z in zip(r,row)]) for row in C]

def exact():
    cases=[]
    for ds in ((2,),(3,),(4,),(2,2)):
        g,m,C,B=model(ds);h=len(g);count=0;moment_checks=0
        for r in product(range(4),repeat=h):
            hat=transform(C,r);R=hat[0][0];assert hat[0][1]==0
            # Centered inverse Fourier transform; known all nontrivial moments.
            centered=[scale(F(1,h),add([mul(m,hat[k],B[k][i]) for k in range(1,h)])) for i in range(h)]
            assert centered==[(F(x)-F(R,h),0) for x in r]
            floor=-h*min(x for x,y in centered)
            sharp=tuple(x-min(r) for x in r)
            assert sum(sharp)==floor and transform(C,sharp)[1:]==hat[1:] and min(sharp)==0
            assert R>=floor>=0
            assert all(floor**2>=a*a+b*b-(a*b if m==3 else 0) for a,b in hat[1:])
            assert transform(C,tuple(x+1 for x in r))[1:]==hat[1:]
            # Character moment matrix M[k,l]=hat[k-l] has eigenvalues h*r[x].
            for i,x in enumerate(g):
                for k,kg in enumerate(g):
                    row=[]
                    for l,lg in enumerate(g):
                        j=g.index(tuple((a-b)%d for a,b,d in zip(kg,lg,ds)))
                        row.append(mul(m,hat[j],C[l][i]))
                    assert add(row)==scale(h*r[i],C[k][i]);moment_checks+=1
            count+=1
        cases.append(dict(group=ds,states=count,moment_eigen_checks=moment_checks))
    g,m,C,B=model((2,2));r=(1,1,1,0);h=transform(C,r)
    assert h==[(3,0),(1,0),(1,0),(-1,0)]
    # Each moment alone implies only 1, all simultaneously force at least 3.
    return {'groups':cases,'total_states':sum(x['states'] for x in cases),'total_moment_eigen_checks':sum(x['moment_eigen_checks'] for x in cases),'joint_witness':{'residual':r,'moments':h,'single_moment_floor':1,'joint_floor':3},'constant_shift_counterexample':True}

def actual_fields():
    import numpy as np
    from scipy.special import gamma,gammaincc
    import mpmath as mp
    from analytic_control import local
    mp.mp.dps=35;N=2048;ns=np.arange(1,N+1,dtype=float);rows=[];worst=0.;ray_checks=0
    for d,ds in ((15,(2,)),(31,(3,)),(84,(2,2)),(39,(4,))):
        qs=forms(d);h=len(qs);g,m,C,B=model(ds);assert len(g)==h
        # Cyclic order 4: ambiguous nonprincipal class is order 2; inverse pair order 4.
        if d==39:
            ambiguous=[q for q in qs[1:] if q[1]==q[0] or q[0]==q[2] or q[1]==0]
            pair=[q for q in qs[1:] if q not in ambiguous];assert len(ambiguous)==1 and len(pair)==2
            qs=[qs[0],pair[0],ambiguous[0],pair[1]]
        if d==84:assert all(b==0 or a==abs(b) or a==c for a,b,c in qs)
        x=2*np.pi/np.sqrt(d);r=np.array([[norm_count(q,int(n)) for n in ns] for q in qs],dtype=float)
        w=np.exp(2j*np.pi/m);A=np.array([[a+b*w for a,b in row] for row in C])
        for s in (.625,.875,.96):
            e=1-s;z=np.array([float(local(a,b,d,str(s))) for a,b,c in qs]);gt=gamma(s)
            for a,Z in zip((q[0] for q in qs),z):
                T=2*a/np.sqrt(d)
                penalty=np.pi/(np.sqrt(d)*gt*e)*(d/(4*np.pi*a))**e*(1+e/(s-.5)+e*T/s)
                assert Z>float(mp.zeta(2*s))*a**(-s)-penalty;ray_checks+=1
            for T in (.5,1.,2.):
                k1=(x*ns)**(-s)*gt*gammaincc(s,x*ns*T)
                k2=(x*ns)**(-e)*gamma(e)*gammaincc(e,x*ns/T)
                pos=(r@(k1+k2))*x**s/(2*gt)
                B0=x**s/(2*gt)*(T**s/s+T**(-e)/e)
                err=float(max(abs(pos-(z+B0))));worst=max(worst,err);assert err<2e-10
                # Known single ideal contribution; classwise residual positivity.
                ell=np.maximum(0,np.array([a**(-s) for a,b,c in qs])-x**s*T**s/(gt*s))
                res=pos-ell;assert min(res)>0
                moments=A@(z+B0-ell);centered=(A.conj().T[:,1:]@moments[1:])/h
                assert max(abs(centered.imag))<2e-10
                floor=-h*min(centered.real);base=sum(ell)-h*B0
                assert abs((base+floor)-(sum(z)-h*min(res)))<2e-10
                assert sum(z)>base+floor
                rows.append(dict(d=d,s=s,T=T,base=float(base),spectral_floor=float(base+floor),actual=float(sum(z)),residual_min=float(min(res)),error=err))
    return {'fields':[15,31,84,39],'comparisons':len(rows),'class_ray_checks':ray_checks,'max_local_error':worst,'rows':rows,'interval_proof':False,'spectral_data_independent_of_zeta_vector':False}

if __name__=='__main__':print(json.dumps({'exact':exact(),'numeric':actual_fields()},indent=2))
