#!/usr/bin/env python3
"""D=-31. Exact conductor and Euler coefficient controls; no analytic continuation proof."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import gcd, isqrt, prod
import json, random

D=-31
PRIMES=(2,3,5,7)
N=96
STARS=((1,1,8),(2,1,4),(2,-1,4))

def check(x,msg):
    if not x: raise AssertionError(msg)

def chi(p):
    if p==2:return 1
    r=D%p
    if r==0:return 0
    return 1 if pow(r,(p-1)//2,p)==1 else -1

def prime_factors(n):
    out=[];p=2
    while p*p<=n:
        if n%p==0:
            out.append(p)
            while n%p==0:n//=p
        p+=1
    if n>1:out.append(n)
    return out

def class_formula(f):
    return int(3*f*prod(F(p-chi(p),p) for p in prime_factors(f)))

def disc(q):a,b,c=q;return b*b-4*a*c

def red(q):
    a,b,c=q;D0=disc(q)
    for _ in range(1000):
        if a>c or (a==c and b<0):a,b,c=c,-b,a;continue
        if b>a or b<=-a:
            b+=2*a*((a-b)//(2*a));check((b*b-D0)%(4*a)==0,'reduction division');c=(b*b-D0)//(4*a);continue
        check(disc((a,b,c))==D0 and gcd(gcd(a,b),c)==1,'reduction invariants');return a,b,c
    raise RuntimeError('reduction stop')

@lru_cache(None)
def forms(f):
    d=-D*f*f;qs=[]
    for a in range(1,isqrt(d//3)+1):
        for b in range(-a+1,a+1):
            c,r=divmod(b*b+d,4*a)
            if r or c<a or (c==a and b<0) or gcd(gcd(a,b),c)!=1:continue
            qs.append((a,b,c))
    check(len(qs)==class_formula(f),('class formula',f,len(qs),class_formula(f)))
    if f==1:
        check(set(qs)==set(STARS),'base class forms')
        return STARS
    return tuple(qs)

@lru_cache(None)
def neighbours(q,f,p):
    a,b,c=q
    raw=[(a,b*p,c*p*p)]+[(a*p*p,p*(b-2*a*j),a*j*j-b*j+c) for j in range(p)]
    out=[]
    for A,B,C in raw:
        g=gcd(gcd(A,B),C)
        num=f*p
        check(num%g==0,('conductor',q,f,p,g))
        f2=num//g;r=red((A//g,B//g,C//g))
        check(disc(r)==D*f2*f2,('discriminant',q,p,r))
        out.append((f2,r))
    return tuple(out)

@lru_cache(None)
def extension(q,f,p):
    """Independent ideal-extension formula, not a Hecke-neighbour search.
    Change basis to a leading coefficient coprime to p; contract b/p mod 2a.
    """
    check(f%p==0,'extension domain');a,b,c=q
    if a%p==0:
        if c%p:a,b,c=c,-b,a
        else:a,b,c=a+b+c,b+2*c,c # first column (1,1), second (0,1)
    check(a%p!=0 and disc((a,b,c))==D*f*f,'coprime chart')
    f2=f//p;d2=D*f2*f2
    # b' parity matches the order discriminant, and p*b' == b mod a.
    b2=(b*pow(p,-1,a))%a if a>1 else 0
    if (b2-d2)%2:
        check(a%2==1,'parity on even a');b2+=a
    # If a even, p odd; need b' mod 2a, not just mod a.
    if a%2==0:b2=b*pow(p,-1,2*a)%(2*a)
    check((p*b2-b)%(2*a)==0 and (b2*b2-d2)%(4*a)==0,('extension root',q,f,p,a,b,b2))
    return red((a,b2,(b2*b2-d2)//(4*a)))

@lru_cache(None)
def parent(q,f,p):
    up=[r for g,r in neighbours(q,f,p) if g==f//p]
    check(len(up)==1,('unique parent',q,f,p,up))
    r=extension(q,f,p);check(r==up[0],('independent extension',q,f,p,r,up))
    return r

def drop(q,f,ps):
    for p in ps:q=parent(q,f,p);f//=p
    return q

def conductors():
    fs=sorted({prod(ps) for k in range(len(PRIMES)+1) for ps in combinations(PRIMES,k)}|{4,8,9,12,25,31,47})
    checks=Counter();details={}
    for f in fs:
        Q=forms(f);details[f]=len(Q);checks['forms']+=len(Q)
        for p in prime_factors(f):
            # Every lift has one parent, same as exact ideal extension.
            fibers=Counter(parent(q,f,p) for q in Q)
            m=p if f//p%p==0 else p-chi(p)
            check(fibers==Counter({q:m for q in forms(f//p)}),('fiber',f,p))
            checks['parent_extension']+=len(Q);checks['fiber_sizes']+=len(fibers)
            for r in forms(f//p):
                kids=[q for g,q in neighbours(r,f//p,p) if g==f]
                check(len(kids)==m and len(set(kids))==m and all(parent(q,f,p)==r for q in kids),('descend-return',r,f,p))
                checks['descend_return']+=len(kids)
        ps=prime_factors(f)
        for p,q in combinations(ps,2):
            for r in Q:
                check(drop(r,f,(p,q))==drop(r,f,(q,p)),('commuting ascents',f,p,q,r));checks['commuting_ascents']+=1
    return fs,dict(checks),details

def joint_fiber(f,ps):
    base=f//prod(ps);Q=forms(f);maps={p:{q:parent(q,f,p) for q in Q} for p in ps}
    # The independent coordinates lie at base*p, retaining the shared root.
    coords={q:(drop(q,f,ps),tuple(drop(q,f,[r for r in ps if r!=p]) for p in ps)) for q in Q}
    check(len(set(coords.values()))==len(Q),'joint injectivity')
    pools={p:defaultdict(list) for p in ps}
    for p in ps:
        for q in forms(base*p):pools[p][parent(q,base*p,p)].append(q)
    expected={(q,tuple(c)) for q in forms(base) for c in product(*(pools[p][q] for p in ps))}
    check(set(coords.values())==expected,'joint cartesian surjectivity')
    # Check every coordinate-deletion map has exactly the same fiber as a parent.
    for i,p in enumerate(ps):
        a=defaultdict(set);b=defaultdict(set)
        for q,(r,cs) in coords.items():a[(r,cs[:i]+cs[i+1:])].add(q);b[maps[p][q]].add(q)
        check({frozenset(x) for x in a.values()}=={frozenset(x) for x in b.values()},'coordinate projection')
    # Euclidean orthogonal projection onto functions pulled back from f/p.
    index={q:i for i,q in enumerate(Q)}
    partitions={p:defaultdict(list) for p in ps}
    for p in ps:
        for q in Q:partitions[p][maps[p][q]].append(index[q])
    def E(p,v):
        out=[F(0)]*len(v)
        for ix in partitions[p].values():
            mean=sum(v[i] for i in ix)/len(ix)
            for i in ix:out[i]=mean
        return tuple(out)
    def sub(v,w):return tuple(x-y for x,y in zip(v,w))
    def dot(v,w):return sum(x*y for x,y in zip(v,w))
    rng=random.Random(398);signals=[tuple(F(rng.randrange(-17,18)) for _ in Q),tuple(F(norm_count(q,47),2) for q in Q)]
    dims={};energies=[];tests=Counter();basis_set=[tuple(i for i in range(len(ps)) if mask>>i&1) for mask in range(2**len(ps))]
    ms=[p if base%p==0 else p-chi(p) for p in ps]
    for S in basis_set:
        dims[','.join(str(ps[i]) for i in S) or 'old']=len(forms(base))*prod(ms[i]-1 for i in S)
    check(sum(dims.values())==len(Q),'dimension sum')
    for v in signals:
        for p,q in combinations(ps,2):check(E(p,E(q,v))==E(q,E(p,v)),'projector commute');tests['commutations']+=1
        parts=[]
        for S in basis_set:
            w=v
            for i,p in enumerate(ps):w=sub(w,E(p,w)) if i in S else E(p,w)
            parts.append(w)
            for i,p in enumerate(ps):check(E(p,w)==((F(0),)*len(w) if i in S else w),'joint sector');tests['sector_checks']+=1
        check(tuple(map(sum,zip(*parts)))==v,'reconstruction');tests['reconstructions']+=1
        for x,y in combinations(parts,2):check(dot(x,y)==0,'orthogonality');tests['orthogonality']+=1
        check(sum(dot(w,w) for w in parts)==dot(v,v),'energy');tests['energy']+=1
        energies.append({k:str(dot(w,w)) for k,w in zip(dims,parts)})
    # A one-fiber corrupted parent cannot be a balanced extension.
    p=ps[0];bad=dict(maps[p]);q=Q[0];bad[q]=next(x for x in forms(f//p) if x!=bad[q]);check(Counter(bad.values())!=Counter(maps[p].values()),'corruption')
    return {'f':f,'base':base,'primes':ps,'dimension':len(Q),'fibers':ms,'joint_sections':len(coords),'sector_dimensions':dims,'tests':dict(tests),'energies':energies,'corrupted_parent_rejected':True}

def norm_count(q,n):
    a,b,c=q;d=-disc(q);r=0
    for v in range(-isqrt(4*a*n//d),isqrt(4*a*n//d)+1):
        u2=4*a*n-d*v*v;z=isqrt(u2)
        if z*z==u2:r+=sum((x-b*v)%(2*a)==0 for x in {z,-z})
    return r

@lru_cache(None)
def horizontal(p):
    return tuple(tuple(sum(g==1 and q==t for g,q in neighbours(s,1,p)) for s in STARS) for t in STARS)

def mv(M,v):return tuple(sum(a*b for a,b in zip(row,v)) for row in M)
def coefficient_test(fs):
    Z=[(0,0,0)]+[tuple(norm_count(q,n)//2 for q in STARS) for n in range(1,N+1)]
    tally=Counter();examples={}
    for f in fs:
        ps=prime_factors(f);W=Z[:]
        for p in ps:
            H=horizontal(p);old=W[:]
            for n in range(1,N+1):
                u=mv(H,old[n//p]) if n%p==0 else (0,0,0)
                v=old[n//(p*p)] if n%(p*p)==0 else (0,0,0)
                W[n]=tuple(a-b+chi(p)*c for a,b,c in zip(old[n],u,v))
        Q=forms(f);roots=[STARS.index(drop(q,f,[p for p in ps for _ in range(valuation(f,p))])) for q in Q]
        for n in range(1,N+1):
            target=[0,0,0]
            if gcd(f,n)==1:
                for i,q in zip(roots,Q):
                    count=norm_count(q,n);check(count%2==0,'units');target[i]+=count//2;tally['local_coefficients']+=1
                check(tuple(target)==Z[n],('norm-preserving extension',f,n,target,Z[n]));tally['coprime_norms']+=1
            check(tuple(target)==W[n],('Euler deletion',f,n,target,W[n]));tally['class_vector_checks']+=1
        examples[f]={'n1':W[1],'n2':W[2],'n9':W[9]}
    check(Z[9]!=(0,0,0) and examples[3]['n9']==(0,0,0),'bad norm hostile')
    # Finite Euler factors are positive on the constant and mean-zero sectors at rational x in (0,1).
    for p in (2,3,5,7,11,13,31,47):
        H=horizontal(p);v=(2,-1,-1);t=mv(H,v);a=mv(H,(1,1,1));
        check(a==(1+chi(p),)*3 and t[0]%2==0 and t==tuple(t[0]//2*z for z in v),'root spectra')
        for x in (F(1,100),F(1,2),F(99,100)):
            eigen0=1-a[0]*x+chi(p)*x*x;eigenW=1-F(t[0],2)*x+chi(p)*x*x
            check(eigen0==(1-x)*(1-chi(p)*x) and eigen0>0 and eigenW>0,'positive Euler factors');tally['positive_factor_checks']+=1
    return {'N':N,'checks':dict(tally),'examples':examples,'bad_norm_control':{'f':3,'n':9,'root':Z[9],'restricted':examples[3]['n9']}}

def valuation(n,p):
    k=0
    while n%p==0:k+=1;n//=p
    return k

def cognifold():
    v=(2,-1,-1);rows=[]
    for p in (2,3,5,7,31,47):
        H=horizontal(p);hv=mv(H,v);Q=forms(p);ix={q:i for i,q in enumerate(STARS)}
        down=[v[ix[parent(q,p,p)]] for q in Q];back=[0,0,0]
        for x,q in zip(down,Q):back[ix[parent(q,p,p)]]+=x
        m=p-chi(p);check(tuple(back)==tuple(m*x for x in v),'vertical return')
        rows.append({'p':p,'chi':chi(p),'horizontal':hv,'horizontal_norm2':sum(x*x for x in hv),'descending_count_per_root':m,'descending_norm2':sum(x*x for x in down),'return':tuple(back),'renormalized_return':tuple(F(x,m) for x in back)})
    x=(F(1),F(-1),F(-1));mean=sum(x)/3;y=tuple(z-mean for z in x)
    check(max(map(abs,y))==F(4,3)>max(map(abs,x)),'sup projection counterexample')
    return {'root_seed':v,'rows':rows,'sup_norm_before':'1','sup_norm_after':'4/3'}

def main():
    fs,counts,details=conductors();result={'D':D,'conductors':fs,'class_counts':details,'counts':counts,'joint':[joint_fiber(105,(3,5,7)),joint_fiber(210,(2,3,5,7)),joint_fiber(12,(2,3))],'euler':coefficient_test(fs),'cognifold':cognifold(),'scope':'bounded exact tests, analytic identities classical inputs, no Lean build or independent human review'}
    print(json.dumps(result,indent=2,default=str))
if __name__=='__main__':main()
