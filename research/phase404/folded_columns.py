#!/usr/bin/env python3
"""Same-Gram conjugate fold with ordinary-jet column weights; exact integers."""
from math import comb,factorial,isqrt,log
from itertools import combinations
import json

def check(x,m):
    if not x:raise AssertionError(m)
def add(a,b):return a[0]+b[0],a[1]+b[1]
def scale(a,c):return a[0]*c,a[1]*c
def mul(a,b,D):return a[0]*b[0]-D*a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def conj(a):return a[0],-a[1]
def pw(a,n,D):
    b=(1,0)
    while n:
        if n&1:b=mul(b,a,D)
        n//=2
        if n:a=mul(a,a,D)
    return b
def div(a,k):
    check(all(x%k==0 for x in a),'nonintegral quotient');return tuple(x//k for x in a)
def v(n,p):
    check(n!=0,'valuation of zero');a=0
    while n%p==0:n//=p;a+=1
    return a
def weight(j,p):
    a=0;m=p*p
    while m<=j:a+=j//m;m*=p
    return a
def extra(y,p):return max(0,v(y,p)-1) if y else 0

def raw(r,s,j,z,D):
    if j>r:return 0,0
    return scale(mul(pw(z,r-j,D),pw(conj(z),s,D),D),factorial(r)//factorial(r-j))
def row_terms(r,s,S,p):
    k=min(r//p,S-1-s);l=s//(p*p)
    return k+l,[(r-p*t,s+t-(p*p-1)*u,(-1)**(t+u)*comb(k,t)*comb(l,u)) for t in range(k+1) for u in range(l+1)]
def normalized(r,s,S,p,j,z,D):
    a,terms=row_terms(r,s,S,p);res=(0,0)
    for t,u,c in terms:res=add(res,scale(raw(t,u,j,z,D),c))
    return div(res,p**a)
def gram(E,weights):
    return [[sum(a*b*c for a,b,c in zip(x,y,weights)) for y in E] for x in E]
def det(A):
    A=[row[:] for row in A];n=len(A);prev=1;sign=1
    for k in range(n-1):
        if not A[k][k]:
            i=next((i for i in range(k+1,n) if A[i][k]),None)
            if i is None:return 0
            A[k],A[i]=A[i],A[k];sign=-sign
        piv=A[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                x=A[i][j]*piv-A[i][k]*A[k][j];check(x%prev==0,'Bareiss');A[i][j]=x//prev
        for i in range(k+1,n):A[i][k]=0
        prev=piv
    return sign*A[-1][-1]

def fold_control(D,p,R,S,J,Q):
    check(set(Q)=={conj(z) for z in Q},'source not conjugation closed')
    rows=[(r,s) for r in range(R) for s in range(S)]
    slots=[(j,z,c) for j in range(J) for z in Q for c in (0,1)]
    kept=[(j,z,c) for j in range(J) for z in Q if z[1]>=0 for c in ((0,) if z[1]==0 else (0,1))]
    check(len(kept)==J*len(Q),'fold capacity')
    E=[[raw(r,s,j,z,D)[c] for j,z,c in slots] for r,s in rows]
    G=gram(E,[2 if c==0 else 2*D for j,z,c in slots])
    ix={rs:i for i,rs in enumerate(rows)};U=[];a=[]
    for r,s in rows:
        e,t=row_terms(r,s,S,p);a.append(e);U.append([(ix[u,w],c) for u,w,c in t])
    UG=[[sum(c*G[t][i] for t,c in u) for i in range(len(rows))] for u in U]
    UGU=[[sum(c*UG[i][t] for t,c in u) for u in U] for i in range(len(rows))]
    N=[{(j,z):normalized(r,s,S,p,j,z,D) for j in range(J) for z in Q} for r,s in rows]
    nc=0
    for row in N:
        for (j,z),val in row.items():
            check(row[j,conj(z)]==conj(val),'normalized conjugation')
            check(val[0]%p**weight(j,p)==0 and val[1]%p**(weight(j,p)+extra(z[1],p))==0,'column weights')
            if z[1]==0:check(val[1]==0,'real point')
            nc+=1
    unf=gram([[row[j,z][c] for j,z,c in slots] for row in N],[2 if c==0 else 2*D for j,z,c in slots])
    ws=[weight(j,p)+(extra(z[1],p) if c else 0) for j,z,c in kept]
    b=[(2 if z[1]==0 else 4 if c==0 else 4*D)*p**(2*w) for (j,z,c),w in zip(kept,ws)]
    A=[[row[j,z][c]//p**w for (j,z,c),w in zip(kept,ws)] for row in N]
    folded=gram(A,b);check(unf==folded,'weighted fold')
    check(all(UGU[i][k]==p**(a[i]+a[k])*folded[i][k] for i in range(len(rows)) for k in range(len(rows))),'same original Gram')
    dd=det(G);df=det(folded);check(dd==p**(2*sum(a))*df,'determinant identity')
    I=sum(sorted(ws)[:len(rows)]) if len(ws)>=len(rows) else 0
    if dd:check(dd%p**(2*(sum(a)+I))==0,'joint determinant budget')
    return dict(D=D,p=p,R=R,S=S,J=J,points=len(Q),normalized_checks=nc,gram_entries=len(rows)**2,raw_slots=len(slots),folded_slots=len(kept),positive_det=dd>0,det_digits=len(str(abs(dd))),column_floor=I,det_valuation=v(dd,p) if dd else None)

def weight_sum(q,p):
    t=0;m=p*p
    while m<=q:
        a,b=divmod(q,m);t+=m*a*(a-1)//2+a*b;m*=p
    return t

def select(n,J,p,counts):
    check(0<=n<=J*sum(counts.values()),'slot capacity')
    if n==0:return 0
    def active(t):
        lo,hi=0,J
        while lo<hi:
            m=(lo+hi)//2
            if weight(m,p)<t:lo=m+1
            else:hi=m
        return lo
    def count(t):return sum(c*active(t-k) for k,c in counts.items())
    lo,hi=-1,weight(J-1,p)+max(counts)
    while hi-lo>1:
        m=(lo+hi)//2
        if count(m+1)>=n:hi=m
        else:lo=m
    t=hi;used=count(t)
    check(used<n<=count(t+1),'selection threshold')
    return sum(c*(weight_sum(active(t-k),p)+k*active(t-k)) for k,c in counts.items())+(n-used)*t

def production():
    D=322**4+15;p=3;R=D//4;J=R//25;n=R*J
    lo,hi=0,D
    while hi-lo>1:
        m=(lo+hi)//2
        if (25*m)**4>=11**4*D**3:hi=m
        else:lo=m
    rho=hi;Y=isqrt(rho*rho//D);Q0=2*rho+1;counts={0:Q0};Q=Q0
    for y in range(1,Y+1):
        c=2*isqrt(rho*rho-D*y*y)+1;Q+=2*c;counts[0]+=c
        k=extra(y,p);counts[k]=counts.get(k,0)+c
    check(sum(counts.values())==Q,'production capacity')
    old=select(n,J,p,{0:2*Q});fold=select(n,J,p,{0:Q});extra_floor=select(n,J,p,counts)
    check(old<=fold<=extra_floor,'floor ordering')
    return dict(D=D,p=p,R=R,J=J,Q=Q,rho=rho,Y=Y,axis=Q0,counts=counts,raw_floor=old,fold_floor=fold,anisotropic_floor=extra_floor,normalized_fold_gain=2*(fold-old)*log(p)/(R*R*J),normalized_extra_gain=2*(extra_floor-fold)*log(p)/(R*R*J))

def main():
    # Nonreal point(s), actual original row matrix and exact determinant.
    tests=[fold_control(7,3,10,5,10,[(0,0),(1,0),(-1,0),(0,1),(0,-1),(1,1),(1,-1),(-1,1),(-1,-1)]),fold_control(3,5,5,4,6,[(0,0),(1,0),(0,1),(0,-1),(1,1),(1,-1)])]
    sharp=0;anis=0
    for p,D in ((3,7),(5,3),(7,1)):
        for j in range(2*p*p+4):
            S=j//p+3;w=weight(j,p)
            for z in ((1,1),(2,p*p),(-1,p**3),(1,0)):
                x=normalized(j,0,S,p,j,z,D);check(x==(factorial(j)//p**(j//p),0) and v(x[0],p)==w,'real sharp');sharp+=1
                y=normalized(j,1,S,p,j,z,D)
                check(y==scale(conj(z),x[0]),'imag witness')
                if z[1]%p:check(v(y[1],p)==w,'imag sharp');sharp+=1
            for r,s in ((j+1,0),(j+2,1),(j+3,min(S-1,p*p))):
                for y in (p,p*p,p**3,0):
                    a=normalized(r,s,S,p,j,(2,y),D)
                    check(a[0]%p**w==0 and a[1]%p**(w+extra(y,p))==0,'anisotropic weight');anis+=1
    brute=0;sort_checks=0
    for p in (2,3,5,7):
        for J in (1,3,8,13,31):
            for counts in ({0:1},{0:2,1:1},{0:1,2:2}):
                W=[weight(j,p)+k for j in range(J) for k,c in counts.items() for _ in range(c)]
                for n in range(len(W)+1):
                    I=select(n,J,p,counts);check(I==sum(sorted(W)[:n]),'sorted selection');sort_checks+=1
                    if len(W)<=9:
                        check(I==min(map(sum,combinations(W,n))),'exhaustive selection');brute+=1
    # Hostile: deleting an unpaired nonreal sample and doubling its weight changes Gram.
    check(gram([[1,1]],[2,14])!=gram([[1,1]],[4,28]),'asymmetric source control')
    print(json.dumps(dict(tests=tests,sharp_checks=sharp,anisotropic_checks=anis,sorted_selection_checks=sort_checks,exhaustive_selection_checks=brute,production=production()),indent=2))
if __name__=='__main__':main()
