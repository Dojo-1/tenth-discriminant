#!/usr/bin/env python3
"""Phase421 two-sided Epstein rays. Exact directed integer/rational certificates.
Requires research/phase417 (or sibling phase417). No full class oracle in bounds.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from math import gcd,isqrt,prod
from pathlib import Path
from functools import lru_cache
import json,sys,time
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'phase417'))
from ambiguous_capacity import fundamental,forms,reduce_form,actual_signature,factors,decompositions,chi_prime
from ramified_rays import roots,class_lower,moments,l_interval,power,PI_LO,PI_HI,scale
P=10**14; S=Q(7,8); STEP=16; END=16; CUTOFF=128; CAPS=(4,8,16,32); HS=(1,2,5,10,20,50,100)

def floor(x): return x.numerator//x.denominator

def mul(a,b): return a*b//P

def egcd(a,b):
    if b==0:return abs(a),1 if a>=0 else -1,0
    g,s,t=egcd(b,a%b);return g,t,s-a//b*t

class Field:
    def __init__(self,d):
        self.d=d; self.e=d%2; self.c=(d+self.e)//4;self.id=(1,self.e,self.c);self.pairs=decompositions(d);self.g=len(self.pairs)+1;self.products=0;self.sigcache={}
    def sig(self,q):
        if q not in self.sigcache:self.sigcache[q]=actual_signature(q,self.d,self.pairs)
        return self.sigcache[q]
    def chart(self,I):return I[0],((self.e+I[1])//2)%I[0]
    def compose(self,I,J):
        self.products+=1;n,r=self.chart(I);m,s=self.chart(J)
        V=((n*m,0),(-n*s,n),(-m*r,m),(r*s-self.c,self.e-r-s));idx=0
        for i,(a,b) in enumerate(V):
            for x,y in V[:i]:idx=gcd(idx,a*y-b*x)
        assert idx==n*m
        x=y=0
        for a,b in V:
            if b==0:continue
            g,u,v=egcd(y,b);x=u*x+v*a;y=g
        assert y>0 and idx%y==0
        a=idx//y;b=x%a;t=gcd(a,b,y);assert y==t and a%t==b%t==0
        nn=a//t;rr=(-b//t)%nn;assert nn*t*t==idx
        bb=(2*rr-self.e+nn-1)%(2*nn)-nn+1;cc,rem=divmod(bb*bb+self.d,4*nn)
        assert rem==0 and gcd(nn,bb,cc)==1
        return reduce_form(nn,bb,cc)
    def subgroup(self):
        B=[self.id]
        for p in (2,3,5,7,11,13,17,19):
            if chi_prime(-self.d,p)!=1:continue
            R=roots(self.d,p);assert len(R)==2
            x=self.compose(R[0],R[0]);assert self.sig(x)==0
            if x==self.id:continue
            L=[self.id,x];y=x
            for j in range(2,65):
                y=self.compose(y,x)
                if y==self.id:
                    assert j==len(L) and len(set(L))==j
                    if j>len(B):B=L
                    break
                assert y not in L;L.append(y)
        return B
    def seeds(self,N,B):return sorted(set(B)|{x for n in range(1,N+1) for x in roots(self.d,n)})
    def partition(self,A,B):
        ix={b:i for i,b in enumerate(B)};G={self.id:{}};by=defaultdict(list)
        for x in A:
            if x in ix:G[self.id][ix[x]]=x;continue
            sig=self.sig(x)
            for r,ri in by[sig]:
                y=self.compose(x,ri)
                if y in ix:assert ix[y] not in G[r];G[r][ix[y]]=x;break
            else:
                G[x]={0:x};by[sig].append((x,reduce_form(x[0],-x[1],x[2])))
        assert sum(map(len,G.values()))==len(A)
        return G
    def norm_bound(self,I,J):
        a,r=self.chart(I);b,s=self.chart(J);t=gcd(a,b,self.e-r-s)
        assert t==gcd(a*b,a*s,a,b*r,b,r*s-self.c,self.e-r-s) and a*b%(t*t)==0
        return a*b//(t*t)

def signatures(d):
    ds=[p if p%4==1 else -p for p,k in factors(d) if p!=2];ev=-d//prod(ds)
    if ev!=1:ds.append(ev)
    fs=decompositions(d);out=[]
    for mask in range(1<<(len(ds)-1)):
        bs=[-1 if mask>>j&1 else 1 for j in range(len(ds)-1)];bs.append(prod(bs))
        out.append(sum(1<<j for j,(u,v) in enumerate(fs) if prod(c for b,c in zip(ds,bs) if u%abs(b)==0)==-1))
    assert len(set(out))==len(out)
    return out

# For 0<s<1, 1<=Gamma(s)<=1/s. For z>=0 use s*x^s lower;
# for z<0 use x^s upper, reversing the multiplier direction.
W=[floor(P*(power(Q(STEP+j,STEP),S-1)[0]+power(Q(STEP+j,STEP),-S)[0])/STEP) for j in range(1,(END-1)*STEP+1)]
DEBT=Q(1,2)*(1/(1-S)+1/S)

def tables(d):
    M=isqrt(d//3); xlo=2*PI_LO*power(d,Q(-1,2))[0]; xhi=2*PI_HI*power(d,Q(-1,2))[1]
    clo=S*power(xlo,S)[0];chi=power(xhi,S)[1]
    # (1-u/2^20)^(2^20) <= exp(-u), rounding down each multiplication.
    v=floor(P*(1-xhi/(STEP*2**20)));assert 0<=v<=P
    for _ in range(20):v=mul(v,v)
    integ=[0];q=P
    for n in range(1,CUTOFF+1):
        q=mul(q,v);z=q
        for _ in range(4):z=mul(z,z) # q^STEP, with STEP=16
        total=0
        for w in W:
            z=mul(z,q);total+=mul(z,w)
            if not z:break
        integ.append(total)
    assert all(a>=b for a,b in zip(integ[1:],integ[2:]))
    ray=[0]+[sum(integ[n*m*m] for m in range(1,isqrt(CUTOFF//n)+1)) for n in range(1,CUTOFF+1)]
    assert all(a>=b for a,b in zip(ray[1:],ray[2:]))
    def R(n):return ray[n] if 1<=n<=CUTOFF else 0
    def lower(ns):
        z=Q(sum(R(n) for n in ns),P)-DEBT
        return z*(clo if z>=0 else chi)
    old=[None]+[class_lower(d,a,S) for a in range(1,M+1)]
    one=[None]+[max(old[a],lower([a])) for a in range(1,M+1)]
    # Four distinct unoriented primitive directions; sorted diagonal pair.
    # c <= floor((d+a^2)/(4a)), min(a+c+b,a+c-b) <= a+c.
    four=[None]
    for a in range(1,M+1):
        c=(d+a*a)//(4*a);assert c>=a
        four.append(max(one[a],lower([a,c,a+c,c+2*a])))
    def exact(q):
        a,b,c=q;return max(four[a],lower([a,c,a+b+c,a-b+c]))
    def prefix(L):
        out=[None,L[1]]
        for v in L[2:]:out.append(min(out[-1],v))
        return out
    return M,old,one,four,exact,[prefix(x) for x in (old,one,four)]

@lru_cache(None)
def zeta_interval():
    lo=hi=Q(0);N=2048
    for n in range(1,N+1):
        a,b=scale(1 if n%2 else -1,power(n,-S));lo+=a;hi+=b
    hi+=power(N+1,-S)[1];a,b=power(2,1-S);assert lo>0 and a>1
    return -hi/(a-1),-lo/(b-1)

def cone(sigs,ell,I):
    shift=[sum(v*(-1 if k>>j&1 else 1) for k,v in ell.items()) for j in range(len(I))]
    R=[(a-z,b-z) for (a,b),z in zip(I,shift)]
    single=max([Q(0)]+[max(a,-b) for a,b in R]);joint=max([single]+[sum(scale(1 if k>>j&1 else -1,J)[0] for j,J in enumerate(R)) for k in sigs])
    return sum(ell.values())+joint

def run(limit):
    C=Counter();by={n:Counter() for n in CAPS};best=None;min_gap=None;positives=[];start=time.monotonic()
    directions=((1,0),(0,1),(1,1),(1,-1));assert all(gcd(*u)==1 for u in directions) and all(u[0]*v[1]!=u[1]*v[0] for i,u in enumerate(directions) for v in directions[:i])
    for d in range(5,limit+1):
        if not fundamental(d):continue
        F=Field(d);B=F.subgroup();e=len(B);C.update(fields=1,setup_products=F.products)
        M,old,one,four,exact,L=tables(d);base=min(Q(0),L[0][M]);sigs=signatures(d);I=moments(d,S);assert len(sigs)==F.g
        pending=[]
        for N in CAPS:
            Z=by[N];A=F.seeds(N,B);before=F.products;G=F.partition(A,B);cost=F.products-before
            k=Counter(F.sig(r) for r in G);cap=F.g*e*max(k.values());gain=[defaultdict(Q) for _ in range(5)];vectors=[]
            for r,obs in G.items():
                g=F.sig(r);U=[]
                for j in range(e):
                    if j in obs:
                        q=obs[j];a=q[0];u=a;V=[old[a],one[a],four[a],exact(q)]
                    else:
                        u=min([M]+[F.norm_bound(q,B[(j-i)%e]) for i,q in obs.items()]);assert 1<=u<=M
                        V=[L[0][u],L[1][u],L[2][u],L[2][u]];Z['scalar_pairs']+=len(obs);Z['unobserved']+=1
                        Z['unknown_multi_gain']+=V[2]>V[1]
                    assert base<=V[0]<=V[1]<=V[2]<=V[3];U.append(u)
                    Z['one_slot_gain']+=V[1]>V[0];Z['multi_slot_gain']+=V[2]>V[1];Z['exact_chart_gain']+=V[3]>V[2]
                    for i,v in enumerate(V):gain[i][g]+=v-base
                vectors.append((r,obs,U))
            # Stronger full-information comparison, not a certificate input.
            before=F.products;seen=set()
            for r,obs,U in vectors:
                g=F.sig(r)
                for j,b in enumerate(B):
                    x=b if r==F.id else r if j==0 else F.compose(r,b)
                    assert x not in seen and F.sig(x)==g and x[0]<=U[j]
                    if j in obs:assert obs[j]==x
                    a,bb,c=x;cm=(d+a*a)//(4*a)
                    assert a<=c<=cm and min(a+c+bb,a+c-bb)<=a+cm and max(a+c+bb,a+c-bb)<=cm+2*a
                    seen.add(x);gain[4][g]+=exact(x)-base;Z['slot_checks']+=1
            assert all(all(gain[i][g]<=gain[i+1][g] for i in range(4)) for g in sigs)
            Z.update(tests=1,membership_products=cost,audit_products=F.products-before,slots=len(seen));pending.append((N,cap,gain,seen))
        Qforms=set(forms(d));h=len(Qforms);C['forms']+=h;assert h%(F.g*e)==0
        zz=[x*y for x in zeta_interval() for y in l_interval(-d,S)];global_lo=min(zz);global_hi=max(zz)
        for N,cap,gain,seen in pending:
            assert seen<=Qforms and cap<=h;Z=by[N];fieldgain=False
            for H in sorted(set(HS+(h,))):
                q=H//(F.g*e)*e
                if F.g*q<cap:continue
                V=[cone(sigs,{g:q*base+G[g] for g in sigs},I) for G in gain]
                assert all(a<=b for a,b in zip(V,V[1:])),(d,N,H,V)
                Z.update(envelopes=1,one_gain=V[1]>V[0],multi_gain=V[2]>V[1],chart_gain=V[3]>V[2],matches_full=V[3]==V[4],positive=V[3]>0,new_positive=V[3]>0>=V[1])
                fieldgain|=V[2]>V[1]
                if h<=H:
                    assert V[4]<=global_lo,(d,N,H,V,global_lo,global_hi)
                    Z['valid_checks']+=1;gap=global_lo-V[4];min_gap=gap if min_gap is None else min(min_gap,gap)
                if V[3]>0:positives.append(dict(d=d,N=N,H=H,h=h,values=[float(v) for v in V]))
                delta=V[2]-V[1]
                if best is None or delta>best[0]:best=(delta,dict(d=d,N=N,H=H,h=h,e=e,g=F.g,values=[float(v) for v in V],gain=float(delta)))
            Z['fields_with_multi_gain']+=fieldgain
    return dict(scope='conditional two-sided completed Epstein four-ray geometry; matched Phase420 slot bounds; exact directed quadrature; full oracle validation only',limit=limit,grid=dict(scale=P,step=STEP,end=END,cutoff=CUTOFF),counts=dict(C),by_cap={n:dict(v) for n,v in by.items()},best=best[1],positive_cases=positives,min_actual_lower_gap=float(min_gap),elapsed_seconds=round(time.monotonic()-start,3))

if __name__=='__main__':print(json.dumps(run(int(sys.argv[1]) if len(sys.argv)>1 else 2000),indent=2))
