"""HNMFA Phase 395/396: bounded exact controls, not a proof or quantum simulator.
Run: python hnmfa_audit.py. Python stdlib only. All mathematical tests exact.
"""
from fractions import Fraction as F
from itertools import combinations
from math import isqrt, prod
import hashlib, json, random

BOUND = 322**4 - 1
KNOWN = [3, 4, 7, 8, 11, 19, 43, 67, 163]
PRIMES = [p for p in range(2, 110) if all(p % k for k in range(2, isqrt(p)+1))]

def check(x, message):
    if not x: raise AssertionError(message)

def log_upper(x, n=4):
    z = (x-1)/(x+1)
    return 2*sum(z**(2*k+1)/F(2*k+1) for k in range(n)) + 2*z**(2*n+1)/((2*n+1)*(1-z*z))

def central():
    r = F(1,10**8)
    lower = sum(F(1,k) for k in range(1,129)) - 7*log_upper(F(2)) - F(1,256) - log_upper(F(8800,4949)) - 4*r/(1-r)**2
    check(lower > F(1,1000), 'central rational margin')
    check(log_upper(F(2),8) < log_upper(F(2)), 'refinement')
    # Hostile normalization: changing 8*pi to 16*pi invalidates this lower bound.
    wrong = lower - log_upper(F(2))
    check(wrong < 0, 'wrong central normalization control')
    return {'lower_decimal': float(lower), 'lower_exact': str(lower), 'wrong_normalization_lower': float(wrong)}

def chi_prime(D,p):
    if p == 2: return 0 if D%2==0 else (1 if D%8 in (1,7) else -1)
    x = D%p
    if x == 0: return 0
    return 1 if pow(x,(p-1)//2,p)==1 else -1

def fundamental(d):
    def squarefree(n): return all(n%(k*k) for k in range(2,isqrt(n)+1))
    return (d%4==3 and squarefree(d)) or (d%4==0 and (d//4)%4 in (1,2) and squarefree(d//4))

def sieve():
    # Every p <= 23 satisfies 4p < 200, so pre-filter by CRT.
    M, residues = 8, [3]  # (-d/2) = -1 iff d = 3 mod 8
    for p in PRIMES[1:9]:
        allowed = {r for r in range(p) if chi_prime(-r,p)==-1}
        # Independent local oracle: zero and squares are not inert.
        check(allowed == {r for r in range(p) if (-r)%p not in {x*x%p for x in range(p)}}, 'local residue mismatch')
        inv = pow(M,-1,p)
        residues = [a+M*((r-a)*inv%p) for a in residues for r in allowed]
        M *= p
    check(len(set(residues))==len(residues), 'CRT duplicate')
    # Independent gluing order for the same CRT product.
    M2, r2 = 8, [3]
    for p in reversed(PRIMES[1:9]):
        allowed={r for r in range(p) if (-r)%p not in {x*x%p for x in range(p)}}
        # Alternate representation: r+p*t has the desired old residue modulo M2.
        inv=pow(p,-1,M2)
        r2=[r+p*((a-r)*inv%M2) for r in allowed for a in r2];M2*=p
    check(M2==M and set(r2)==set(residues),'CRT order/coordinate mismatch')
    candidates = [d for a in residues for d in range(a,BOUND+1,M) if d>=200]
    counts = {23:len(candidates)}
    for p in PRIMES[9:]:
        allowed = {r for r in range(p) if chi_prime(-r,p)==-1}
        candidates = [d for d in candidates if 4*p>=d or d%p in allowed]
        counts[p]=len(candidates)
    check(not candidates, 'large survivor')
    small = [d for d in range(1,200) if fundamental(d) and all(4*p>=d or chi_prime(-d,p)==-1 for p in PRIMES)]
    check(small==KNOWN, 'small sieve mismatch')
    # Strict guard is essential, including at the boundary.
    check(chi_prime(-4,2)==0 and not 4*2<4, 'guard control')
    return {'upper':BOUND,'crt_modulus':M,'crt_residues':len(residues),'reverse_crt_matches':True,'counts':counts,'survivors_ge_200':candidates,'small':small}

def chi(D,n):
    c=1
    p=2
    while p*p<=n:
        while n%p==0: c*=chi_prime(D,p); n//=p
        p+=1
    return c*(chi_prime(D,n) if n>1 else 1)

def norm_count(d,n):
    b=d%2
    # 4 Q = (2u+bv)^2+d v^2. Exact finite interval, parity guard.
    total=0
    for v in range(-isqrt(4*n//d),isqrt(4*n//d)+1):
        r=4*n-d*v*v; x=isqrt(r)
        if x*x==r:
            total+=sum((y-b*v)%2==0 for y in ({x,-x}))
    return total

def coefficients():
    cases=0
    for d in KNOWN:
        w=6 if d==3 else 4 if d==4 else 2
        for n in range(1,129):
            check(norm_count(d,n)==w*sum(chi(-d,k) for k in range(1,n+1) if n%k==0),'class-one coefficient')
            cases+=1
    check(norm_count(23,2)==0 and 2*sum(chi(-23,k) for k in (1,2))==4,'nonprincipal control')
    # Transport actual norm-shell points through a changing integral chart.
    chart_checks=0
    for d in KNOWN+[23]:
        b=d%2
        for k in (-3,-1,1,3):
            for n in range(1,33):
                original={(u,v) for v in range(-isqrt(4*n//d),isqrt(4*n//d)+1) for u in range(-2*isqrt(n)-2,2*isqrt(n)+3) if (2*u+b*v)**2+d*v*v==4*n}
                moved={(u-k*v,v) for u,v in original}
                restored={(u+k*v,v) for u,v in moved}
                check(restored==original and len(moved)==norm_count(d,n),'shell chart roundtrip')
                check(all((2*(u+k*v)+b*v)**2+d*v*v==4*n for u,v in moved),'transported norm shell')
                chart_checks+=1
    return {'norm_shell_chart_checks':chart_checks,'class_one_coefficient_checks':cases,'D_minus_23_n2':[0,4]}

def I(n):return tuple(tuple(int(i==j) for j in range(n)) for i in range(n))
def tr(A):return tuple(zip(*A))
def mm(A,B):return tuple(tuple(sum(a*b for a,b in zip(row,col)) for col in zip(*B)) for row in A)
def neg(A):return tuple(tuple(-x for x in row) for row in A)
def congr(A,G):return mm(mm(tr(A),G),A)
def shear(n,i,j,k):
    A=[list(r) for r in I(n)]; A[i][j]=k;return tuple(map(tuple,A))
def frame(n,rng,steps):
    A=B=I(n)
    for _ in range(steps):
        i,j=rng.sample(range(n),2); k=rng.choice((-2,-1,1,2))
        A=mm(A,shear(n,i,j,k));B=mm(shear(n,i,j,-k),B)
    check(mm(A,B)==I(n) and mm(B,A)==I(n),'frame inverse')
    return A,B

def gram(ds):
    n=2*len(ds); G=[[0]*n for _ in range(n)]
    for k,d in enumerate(ds):
        i=2*k;b=d%2;G[i][i]=2;G[i][i+1]=G[i+1][i]=b;G[i+1][i+1]=(d+b*b)//2
    return tuple(map(tuple,G))

def frames():
    rng=random.Random(395); congruences=loops=sections=temporal=0
    for n in (4,8,16):
        ds=([7,23,4,8,11,19,43,163])[:n//2]; G=gram(ds)
        previous=None
        for epoch in range(4):
            outer,oi=frame(n,rng,3+epoch)
            fs=[]
            for chart in range(3):
                inner,ii=frame(n,rng,2+chart+epoch)
                B=mm(outer,inner); V=mm(ii,oi); fs.append((B,V,congr(B,G)))
            for i,j in [(0,1),(1,2),(2,0)]:
                B,_,Gi=fs[i];_,V,Gj=fs[j]; T=mm(V,B)
                check(congr(T,Gj)==Gi,'moving moving metric');congruences+=1
                for k in range(n//2):
                    J=tuple(tuple(int(r==2*k+c) for c in range(2)) for r in range(n))
                    Ji=mm(fs[i][1],J);Jj=mm(fs[j][1],J)
                    check(mm(T,Ji)==Jj and congr(Ji,Gi)==gram([ds[k]]),'field section lost');sections+=1
            if previous is not None:
                for i in range(3):
                    # Outer epoch and inner chart change together; compare the two paths.
                    j=(i+1)%3
                    direct=mm(fs[j][1],previous[i][0])
                    via_old=mm(mm(fs[j][1],previous[j][0]),mm(previous[j][1],previous[i][0]))
                    via_new=mm(mm(fs[j][1],fs[i][0]),mm(fs[i][1],previous[i][0]))
                    check(direct==via_old==via_new and congr(direct,fs[j][2])==previous[i][2],'temporal gluing square')
                    temporal+=1
            previous=fs
            t=lambda j,i:mm(fs[j][1],fs[i][0])
            check(mm(t(0,2),mm(t(2,1),t(1,0)))==I(n),'triple loop');loops+=1
        # A non-unimodular map cannot be accepted as an integral frame.
        H=[list(r) for r in I(n)]; H[0][0]=2; H=tuple(map(tuple,H))
        check(congr(H,G)!=G,'index-two hostile control')
    return {'dimensions':[4,8,16],'metric_transports':congruences,'field_sections':sections,'triple_loops':loops,'temporal_gluing_squares':temporal}

def higher():
    # A rational Lorentz boost in H^3; exact Minkowski form, not a field metric.
    J=tuple(tuple((1 if i==0 else -1) if i==j else 0 for j in range(4)) for i in range(4))
    B=((F(5,3),F(4,3),0,0),(F(4,3),F(5,3),0,0),(0,0,1,0),(0,0,0,1))
    check(congr(B,J)==J,'Lorentz transport')
    # Hamiltonian time-one shear in eight real phase-space coordinates.
    n=4; O=tuple(tuple((1 if j==i+n else -1 if i==j+n else 0) for j in range(2*n)) for i in range(2*n))
    A=[list(r) for r in I(2*n)]
    for i in range(n):
        for j in range(n): A[i][n+j]=i+j+1
    A=tuple(map(tuple,A));check(congr(A,O)==O,'symplectic map')
    step=tuple(tuple(F(A[i][j]-int(i==j),8)+int(i==j) for j in range(2*n)) for i in range(2*n))
    acc=I(2*n)
    for _ in range(8):
        check(congr(step,O)==O,'increment symplectic');acc=mm(step,acc)
    check(acc==A,'slow-step composition')
    # Central C2 triple witnesses from pair signs (a coboundary, not a nontrivial gerbe).
    e={(i,j):(-1 if (i+j)%3==0 else 1) for i in range(4) for j in range(i+1,4)}
    g=lambda i,j,k:e[i,j]*e[j,k]*e[i,k]
    v=[g(*t) for t in combinations(range(4),3)]
    check(prod(v)==1 and prod([-v[0]]+v[1:])==-1,'triple coherence hostile control')
    # Independent quaternion order diagnostic: i*j=k while j*i=-k.
    def qmul(a,b):
        w,x,y,z=a; W,X,Y,Z=b
        return (w*W-x*X-y*Y-z*Z,w*X+x*W+y*Z-z*Y,w*Y-x*Z+y*W+z*X,w*Z+x*Y-y*X+z*W)
    i,j=(0,1,0,0),(0,0,1,0)
    check(qmul(i,j)==(0,0,0,1) and qmul(j,i)==(0,0,0,-1),'quaternion order')
    # Synthetic quantum diagnostic, exact rational Schmidt coefficients.
    # Local real orthogonal actions preserve the determinant and purity of A A^T.
    A=((F(3,5),0),(0,F(4,5))); U=((F(3,5),-F(4,5)),(F(4,5),F(3,5)))
    det=lambda M:M[0][0]*M[1][1]-M[0][1]*M[1][0]
    A2=mm(mm(U,A),tr(U)); rho=mm(A,tr(A)); rho2=mm(A2,tr(A2))
    check(det(A)==det(A2)==F(12,25) and det(rho)==det(rho2)==F(144,625),'Schmidt invariant')
    check(det(((1,0),(0,0)))==0,'separable control')
    # Cayley step U=(I-i g X)(I+i g X)^-1; transition probability is exact.
    g=F(1,2); stay=(1-g*g)/(1+g*g); transfer=2*g/(1+g*g)
    check(stay*stay+transfer*transfer==1,'unitary probability')
    return {'synthetic_schmidt_det':'12/25','synthetic_transition_probability':str(transfer*transfer),'uncoupled_transition_probability':'0','lorentz_dimension':4,'symplectic_dimension':8,'symplectic_substeps':8,'triple_witnesses':v,'quaternion_order_control':True,'physical_quantum_experiment':False}

def provenance():
    claim={'address':['C4','analytic','epoch395','H','central-sign'],'id':'central-sign','status':'H','source':'PR302:58182c96','assumptions':['actual field character','Epstein continuation'],'remainder':['source-level analytic identity','independent review']}
    encode=lambda x:json.dumps(x,sort_keys=True,separators=(',',':')).encode()
    digest=lambda x:hashlib.sha256(encode(x)).hexdigest()
    tape=encode(claim);ret=json.loads(tape)
    check(digest(ret)==digest(claim),'roundtrip provenance')
    altered=dict(ret,status='P');check(digest(altered)!=digest(claim),'promotion tamper')
    # An empty externally controlled receipt registry fails closed. Never infer trust from a reviewer string.
    trusted=set()
    def promote(old,new,receipt):
        if old['status']==new['status']: return digest(old)==digest(new)
        if not receipt: return False
        return (receipt.get('kind')=='external-reviewed-proof' and receipt.get('claim_digest')==digest(old)
                and receipt.get('target_digest')==digest(new) and digest(receipt) in trusted)
    check(not promote(claim,altered,None) and not promote(claim,altered,{'kind':'external-reviewed-proof','claim_digest':digest(claim),'target_digest':digest(altered),'reviewer':'fake independent'}),'self/spoof promotion rejected')
    check(not promote(claim,dict(claim,assumptions=[]),None),'dropped premise')
    return {'claim_digest':digest(claim),'roundtrip':True,'promotion_tamper_detected':True,'self_promotion_rejected':True,'independent_review':False}

def main():
    result={'scope':'bounded exact controls; no Lean build or new field theorem','central':central(),'sieve':sieve(),'coefficients':coefficients(),'frames':frames(),'higher':higher(),'provenance':provenance()}
    print(json.dumps(result,indent=2,sort_keys=True))

if __name__=='__main__':main()
