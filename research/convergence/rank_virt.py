"""Omni-Virt rank arithmetic: residue charts, exact extrema, replay.
Certifies finite inequalities, not the external rank theorem. Python stdlib.
Integer p need not be prime in arithmetic-only tests.
"""
from dataclasses import dataclass, replace
from math import isqrt
from random import Random
from time import perf_counter
from functools import lru_cache
import argparse
if not __debug__: raise RuntimeError('Assertions must remain enabled')
CONTRACT='DF-rank-paper22|B-e-mu-e|residue-chart-v1'

@dataclass(frozen=True)
class Input:
    K:int
    R:int
    J:int
    p:int
    def __post_init__(self):
        assert all(type(v) is int for v in (self.K,self.R,self.J,self.p))
        assert 1<=self.K<self.p<self.R<=self.p*self.p
        assert self.R%self.K==0 and 1<=self.J<=self.R
        assert self.J>=self.p or self.J>self.end
    @property
    def end(self):return (self.R-1)//self.p
    @property
    def dim(self):
        M=self.R*(self.R//self.K+1)//2
        return (M+self.J-1)//self.J

@dataclass(frozen=True)
class Receipt:
    inp:Input
    n:int
    margin:int
    at:int
    prev_margin:int
    prev_at:int
    charts:int
    tested:int
    contract:str=CONTRACT

def value(poly,k):
    a,b,c=poly
    return (a*k+b)*k+c

def mu(v,e):
    a,b=divmod(v.J,v.p);k=min(e+1,a)
    return k*(v.p-e)+k*(k-1)//2+(max(0,b-e+a) if e>=a else 0)

@lru_cache(maxsize=128)
def residues(v):
    pre=[0]
    for i in range(v.K):pre.append(pre[-1]+(v.R-1-v.p*i)%v.K)
    return tuple(pre)

def B(v,e):
    K,R,p=v.K,v.R,v.p
    pre=residues(v);a,b=divmod(e+1,K);s=a*pre[-1]+pre[b]
    z=2*p*(R-1)*(e+1)-(p*p+K)*e*(e+1)+2*(K-p)*s
    assert z%(2*K)==0
    return z//(2*K)

def charts(v,frame=1):
    """Disjoint charts: breakpoints of mu, then residues mod frame*K."""
    assert type(frame) is int and frame>=1
    step=frame*v.K
    a,b=divmod(v.J,v.p)
    for regime,l,h in ((0,0,a-1),(1,a,a+b-1),(2,a+b,v.end)):
        l=max(0,l);h=min(v.end,h)
        for start in range(l,min(h+1,l+step)):
            yield regime,start,(h-start)//step

def interpolate(f,m):
    c=f(0)
    if m==0:return (0,0,2*c)
    d=f(1)-c
    if m==1:return (0,2*d,2*c)
    a=f(2)-2*d-c
    return (a,2*d-a,2*c)

def critical(a,b,c,limit):
    """Enclose both real roots and both endpoints with integer candidates."""
    out={0,limit}
    if a==0:roots=[(-c)//b] if b else []
    else:
        disc=b*b-4*a*c
        if disc<0:roots=[]
        else:
            s=isqrt(disc)
            roots=[(-b+sg*h)//(2*a) for sg in (-1,1) for h in (s,s+1)]
    for r in roots:
        out.update(k for k in range(r-2,r+4) if 0<=k<=limit)
    return sorted(out)

def difference(P,Q):
    # P(k+1)Q(k)-P(k)Q(k+1), exactly quadratic.
    a,b,c=P;d,e,f=Q
    return a*e-b*d,2*a*f-2*d*c+a*e-b*d,(a+b)*f-c*(d+e)

def explicit(v,regime,e,frame=1):
    """Independent analytic chart coefficients, scaled by 2K and 2.
    Replay derives these from the period sum, not interpolated samples.
    """
    K,R,p=v.K,v.R,v.p
    pre=residues(v);u,w=divmod(e+1,K);s=u*pre[-1]+pre[w]
    g=p*p+K;step=frame*K
    P=(-g*step*step,2*p*step*(R-1)-g*step*(2*e+1)+2*(K-p)*frame*pre[-1],
       2*p*(R-1)*(e+1)-g*e*(e+1)+2*(K-p)*s)
    a,b=divmod(v.J,p)
    if regime==0:Q=(-step*step,step*(2*p-2*e-1),(e+1)*(2*p-e))
    elif regime==1:Q=(0,-2*(a+1)*step,2*a*(p-e)+a*(a-1)+2*(b-e+a))
    else:Q=(0,-2*a*step,2*a*(p-e)+a*(a-1))
    return P,Q

def minimum(poly,m):
    a,b,c=poly;xs={0,m}
    if a>0:
        k=(-b)//(2*a)
        xs.update(x for x in (k,k+1) if 0<=x<=m)
    return min((value(poly,k),k) for k in xs)

def margins(v,n,frame=1):
    """Universal positivity on the finite domain via exact quadratic minima."""
    low=None;count=0
    for g,e,m in charts(v,frame):
        P,Q=explicit(v,g,e,frame)
        assert minimum(Q,m)[0]>0
        poly=tuple(n*v.K*q-p for p,q in zip(P,Q))
        z,k=minimum(poly,m);assert z%(2*v.K)==0
        x=(z//(2*v.K),e+frame*v.K*k)
        low=x if low is None else min(low,x)
        count+=m+1
    assert count==v.end+1 and low is not None
    return low

def search(v):
    n=v.dim;tested=blocks=0
    for g,e,m in charts(v):
        P=interpolate(lambda k:B(v,e+v.K*k),m)
        Q=interpolate(lambda k:mu(v,e+v.K*k),m)
        assert minimum(Q,m)[0]>0
        for k in critical(*difference(P,Q),m):
            n=max(n,value(P,k)//value(Q,k)+1);tested+=1
        blocks+=1
    low,at=margins(v,n);prev,pat=margins(v,n-1)
    assert low>0 and (n==v.dim or prev<=0)
    return Receipt(v,n,low,at,prev,pat,blocks,tested)

def replay(r,v):
    assert r.contract==CONTRACT and r.inp==v and type(r.n) is int and r.n>=v.dim
    assert r.charts==sum(1 for _ in charts(v))
    assert r.tested>=r.charts
    assert (r.margin,r.at)==margins(v,r.n) and r.margin>0
    assert (r.prev_margin,r.prev_at)==margins(v,r.n-1)
    assert r.n==v.dim or r.prev_margin<=0
    return True

def brute(v):
    """Original sequential B recurrence and literal closed mu."""
    B0=0;n=v.dim;rows=[]
    for e in range(v.end+1):
        x=v.R-v.p*e-1;B0+=v.p*(x//v.K)+x%v.K-e
        m=mu(v,e);assert m>0
        n=max(n,B0//m+1);rows.append((m,B0))
    low,at=min((n*m-b,e) for e,(m,b) in enumerate(rows))
    prev,pat=min(((n-1)*m-b,e) for e,(m,b) in enumerate(rows))
    return n,low,at,prev,pat

def random_input(rng):
    p=rng.randrange(3,350);K=rng.randrange(1,p)
    S=rng.randrange(p//K+1,p*p//K+1);R=K*S;end=(R-1)//p
    J=rng.choice((end+1,p,min(R,p+1),rng.randrange(end+1,R+1)))
    return Input(K,R,J,p)

def controls():
    rng=Random(360331)
    for i in range(360):
        v=random_input(rng);r=search(v)
        assert replay(r,v)
        assert (r.n,r.margin,r.at,r.prev_margin,r.prev_at)==brute(v)
        frame=2+i%7
        assert margins(v,r.n,frame)==(r.margin,r.at)
        assert margins(v,r.n-1,frame)==(r.prev_margin,r.prev_at)
        e=rng.randrange(v.end+1);p,J=v.p,v.J
        assert mu(v,e)==sum(max(0,min(p,max(0,J-l*p))-e+l) for l in range(e+1))
    rejected=0
    for i in range(360):
        v=random_input(rng);r=search(v)
        if i%6==0:bad=replace(r,contract='other')
        elif i%6==1:bad=replace(r,n=r.n-1)
        elif i%6==2:bad=replace(r,n=r.n+1)
        elif i%6==3:bad=replace(r,margin=r.margin+1)
        elif i%6==4:bad=replace(r,prev_margin=r.prev_margin-1)
        else:bad=replace(r,at=(r.at+1)%(v.end+1))
        if bad==r:bad=replace(r,at=-1)
        try:replay(bad,v)
        except AssertionError:rejected+=1
        else:raise AssertionError('forgery accepted')
    assert rejected==360
    for args in ((17,300,1,31),(17,300,40,31),(17,306,1,31),(17,306,31,17),(17,306,307,31)):
        try:Input(*args)
        except AssertionError:pass
        else:raise AssertionError('bad domain accepted')
    print('PASS: 360 exhaustive matched searches, literal mu and moving-frame checks; 360 forged receipts rejected; 5 bad-domain controls',flush=True)

def primes(a,b):
    mask=bytearray(b'\x01')*(b+1);mask[:2]=b'\0\0'
    for p in range(2,isqrt(b)+1):
        if mask[p]:mask[p*p::p]=b'\0'*((b-p*p)//p+1)
    return [p for p in range(a+1,b+1) if mask[p]]

def production(full):
    K=17;S=917647058;R=K*S;J=1996799998
    ps=primes(2400000,2460000);vs=[Input(K,R,J,p) for p in ps]
    assert len(vs)==4069
    t=perf_counter();rs=[search(v) for v in vs];fast=perf_counter()-t
    t=perf_counter();assert all(replay(r,v) for r,v in zip(rs,vs));replay_s=perf_counter()-t
    required=max(r.n for r in rs);n=((required+799)//800)*800
    gap,p,e=min((m,v.p,e) for v in vs for m,e in [margins(v,n)])
    prev=min(margins(v,n-800)[0] for v in vs)
    layers=sum(v.end+1 for v in vs);tested=sum(r.tested for r in rs);blocks=sum(r.charts for r in rs)
    assert (required,n,gap,prev,layers)==(3594220974,3594221600,1248110752750,-345280068050,26123416)
    assert sum(pow(-331%p,(p-1)//2,p)==p-1 for p in ps)==2024
    print('PRODUCTION:',len(ps),'primes;',layers,'original inequalities;',blocks,'charts;',tested,'ratio candidates; n_required',required,'rounded',n,'margin',gap,'at',p,e,'previous margin',prev,flush=True)
    print('search_seconds',round(fast,4),'replay_seconds',round(replay_s,4),flush=True)
    pairs=list(zip(vs,rs));sample=pairs if full else pairs[::40]
    t=perf_counter()
    for v,r in sample:
        assert (r.n,r.margin,r.at,r.prev_margin,r.prev_at)==brute(v)
    slow=perf_counter()-t
    print('MATCHED exhaustive:',len(sample),'primes;',sum(v.end+1 for v,r in sample),'layers;',round(slow,4),'seconds',flush=True)
    if full:print('full matched baseline/search runtime ratio',round(slow/fast,3),flush=True)

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--full',action='store_true');args=ap.parse_args()
    controls();production(args.full)
