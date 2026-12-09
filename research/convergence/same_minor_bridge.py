"""Directed DF17 scalar bounds, independent of the unavailable verifier.
Analytic inputs: Dusart theta estimate and paper 64 finite-jet lemma.
The large-prime and dyadic row estimates are proved in SAME_MINOR.md.
"""
from fractions import Fraction as F
from math import isqrt, comb, gcd

Q = 1 << 64

def up(a, b):
    return -(-a // b)


def log_unit(n, d):
    assert 0 <= 3*n <= d
    l, h = Q*n//d, up(Q*n,d)
    l2, h2 = l*l//Q, up(h*h,Q)
    a, b = l, h
    L = H = 0
    for k in range(24):
        L += 2*(a//(2*k+1))
        H += 2*up(b,2*k+1)
        a, b = a*l2//Q, up(b*h2,Q)
    return L, H+3*b


LOG2 = log_unit(1,3)


def logs(n):
    n=F(n);assert n>=1
    a,d=n.numerator,n.denominator
    k=max(0,a.bit_length()-d.bit_length())
    if a<d*(1<<k):k-=1
    b=d*(1<<k)
    l,h=log_unit(a-b,a+b)
    return F(l+k*LOG2[0],Q),F(h+k*LOG2[1],Q)


def sqrt_bounds(x):
    x=F(x);assert x>=0
    a=isqrt(x.numerator*Q*Q//x.denominator)
    return F(a,Q),F(a+1,Q)


def primes(X):
    a=bytearray(b'\x01')*(X+1)
    a[:2]=b'\x00\x00'
    for p in range(2,isqrt(X)+1):
        if a[p]: a[p*p::p]=b'\x00'*((X-p*p)//p+1)
    return [p for p in range(2,X+1) if a[p]]


def row_count(K,T):
    if T<=0:return 0
    h=up(T,K)
    return h*T-K*h*(h-1)//2


def r_floor(K,R,t):
    result=0; end=(R-1)//t
    for a in range(1,min(K,end)+1):
        N=(end-a)//K+1
        f0=row_count(K,R-t*a)
        result+=N*f0
        if N>=2:
            f1=row_count(K,R-t*(a+K));result+=comb(N,2)*(f1-f0)
        if N>=3:
            f2=row_count(K,R-t*(a+2*K));result+=comb(N,3)*(f2-2*f1+f0)
    return result


def sums(n,t):
    a,b=divmod(n,t)
    u=a*(a-1)//2;v=a*(a-1)*(2*a-1)//6
    return t*u+a*b,t*t*v+t*(t-1)//2*u+a*(b*a*t+b*(b-1)//2)


def weighted_s(S,t,lo=0,hi=None):
    if hi is None:hi=S
    a,b=sums(lo,t);x,y=sums(hi,t)
    return S*(x-a)-(y-b)


def powers(q,maxi,first=None):
    x=q if first is None else first
    while x<=maxi:
        yield x;x*=q


def alpha(s,q):return sum(s//x for x in powers(q,s))


def first_true(n,pred):
    a,b=-1,n
    while b-a>1:
        m=(a+b)//2
        if pred(m):b=m
        else:a=m
    return b


def ghost(K,S,J,p):
    assert p<K<=p**3
    R=K*S;q=p*p
    H,B=divmod(J-1,p)
    C=up(max(H+p*B,H-1+p*(p-1)) if H else p*B,q-1)
    d=(J-1)//p**3
    sw=first_true(S,lambda s: alpha(s,q)-s//q>=C-d)
    lo=first_true(sw,lambda s:s//q>d)
    hi=max(sw,first_true(S,lambda s:alpha(s,q)>C))
    z=weighted_s(S,q,lo,sw)-d*((sw-lo)*S-(sw-lo)*(sw+lo-1)//2)
    z+=sum(weighted_s(S,t,hi,S) for t in powers(q,S-1))
    z-=C*((S-hi)*(S-hi+1)//2)
    assert z>=0
    ss=K*S*(S-1)*(S+1)//6
    base=ss+sum(r_floor(K,R,t) for t in powers(q,R-1,p**3))
    return base+K*z,C


def column_residue(J,N):
    a,b=divmod(J,N)
    return a*N*(N-1)//2+b*(b-1)//2


def candidate_count(D,C):
    # Direct primitive enumeration by gcd; no determinant, class-number or prime oracle.
    raw=prim=0
    for y in range(1,isqrt(4*C//D)+1):
        for u in range(y%2,isqrt(4*C-D*y*y)+1,2):
            raw+=1
            if gcd((u-y)//2,y)==1 and u:prim+=1
    return raw,prim


def outward(x,d=12,upper=False):
    v=x*10**d
    n=up(v.numerator,v.denominator) if upper else v.numerator//v.denominator
    sign='-' if n<0 else '';n=abs(n)
    return f'{sign}{n//10**d}.{n%10**d:0{d}d}'


def controls():
    assert logs(2)[0] < F(693147180559945309417232121458176568,10**36) < logs(2)[1]
    for a in range(1,21):
        for b in range(1,21):
            l,h=logs(a*b);la,ha=logs(a);lb,hb=logs(b)
            assert l<=ha+hb and la+lb<=h
    nf=ng=0
    for K in (2,3,5,7,17):
        for S in (1,2,4,8):
            rows=[(r,s) for s in range(S) for r in range(K*(S-s))]
            for t in range(1,21):
                assert r_floor(K,K*S,t)==sum(r//t for r,s in rows)
                assert K*weighted_s(S,t)==sum(s//t for r,s in rows)
                nf+=1
            for p in (2,3,5,7,11,13):
                if p>=K:continue
                a=lambda r,s:min(r//p,(K*S-1-r-K*s)//(K-p))
                assert sum(a(r,s) for r,s in rows)==sum(s for r,s in rows)
                if K>p**3:continue
                for J in (1,2,p,p+1,K*S):
                    e,c=ghost(K,S,J,p)
                    q=p*p
                    assert c==max(up(p*j,q-1)-j//p for j in range(J))
                    assert e==sum(s+alpha(r//p,q)+max(0,alpha(s,q)-c,s//q-(J-1)//p**3) for r,s in rows)
                    ng+=1
    for J in range(1,50):
        for N in range(1,50):
            assert column_residue(J,N)==sum(j%N for j in range(J))
            assert 2*column_residue(J,N)<=J*(N-1)
    print('controls:',nf,'floor pairs;',ng,'ghost cases; 2401 residuals; 400 log products')


def rank_witness(D,K,R,J,n):
    def prime(p):return p>1 and all(p%d for d in range(2,isqrt(p)+1))
    assert prime(D) and D%8==3
    q=next(p for p in range(2400001,2460001) if prime(p) and pow((-D)%p,(p-1)//2,p)==p-1)
    assert K<q<R<=q*q and 1<=J<=R
    B=0;minimum=None
    a,b=divmod(J,q)
    for e in range((R-1)//q+1):
        x=R-e*q-1;B+=q*(x//K)+x%K-e
        k=min(e+1,a)
        mu=k*(q-e)+k*(k-1)//2
        if e>=a:mu+=max(0,b-e+a)
        margin=n*mu-B;assert margin>0
        minimum=margin if minimum is None else min(minimum,margin)
    print('independently checked inert rank witness',q,'inequalities',(R-1)//q+1,'minimum margin',minimum)
    return q


def geometry_guard(D,K,R,S,n,sr,ss,W,q):
    pi_lo=F('3.14159265358979323846264338327950288');pi_hi=F('3.14159265358979323846264338327950289')
    sd_lo,sd_hi=sqrt_bounds(D)
    b_lo=sqrt_bounds(n*sd_lo/(2*pi_hi))[0];b_hi=sqrt_bounds(n*sd_hi/(2*pi_lo))[1]
    dl,dh=sqrt_bounds(D+4);dl/=4;dh/=4
    rl,rh=b_lo+dl,b_hi+dh
    assert dh/b_lo<F(1,10000) and 2*rh<q
    # Prior round exact capped-slope receipt, conditional on h=1.
    sigma_lo=F('6.59423367303797');sigma_hi=F('6.59424848860663')
    Llo=logs(R/rh)[0]-sigma_hi;Lhi=logs(R/rl)[1]-sigma_lo
    assert F('5.343')<=Llo<=Lhi<=F('5.344')
    common=2*(sr+ss)/W*logs(rh)[1]
    print('radius upper',outward(rh,upper=True),'eta upper',outward(dh/b_lo,upper=True),'L',[outward(Llo),outward(Lhi,upper=True)])
    print('common radial upper',outward(common,upper=True))
    assert common<=F('12.211340368661')
    return common


def main():
    controls()
    D,K,S,P,n=331,17,917647058,13000000000,3594221600
    R=K*S;J=16*R//125;M=R*(S+1)//2;W=F(R*R*S,3);m=(D+1)//4;cap=m**4-1
    sr=K*S*(S+1)*(K*(2*S+1)-3)//12
    ss=K*S*(S-1)*(S+1)//6
    assert 12*sr==K*S*(S+1)*(K*(2*S+1)-3)
    dr=2*sr/W
    q=rank_witness(D,K,R,J,n)
    common=geometry_guard(D,K,R,S,n,sr,ss,W,q)
    X=100000
    ps=primes(X)
    # All higher-power slope: bound the infinite tail by all integers.
    sig_hi=F(0);sig_lo=F(0)
    for p in ps:
        l,h=logs(p);sig_lo+=l/(p*(p-1));sig_hi+=h/(p*(p-1))
    sig_hi+=F(X+1,X*X)*(logs(X)[1]+1)
    # Factorial integral lower with variation error 12/R + 6/S.
    primary=dr*logs(R)[0]-F(11,6)-F(12,R)-F(6,S)-dr*sig_hi
    # Drop every prime above P; P<R<2P.  Dusart theta error <= t/2500.
    assert P>=3594641 and logs(P)[0]>23 and P<R<2*P
    delta=F(1,2500);u=R-P
    fP=F(u*u,2*K)+F(u,2)+F(K,8)
    integral=F(u**3,6*K)+F(u*u,4)+F(K*u,8)
    tail=2*((1+delta)*integral+2*delta*P*fP)/W
    baseline=primary-tail
    print('primary all-prime lower',outward(primary),'tail upper',outward(tail,upper=True))
    # Replace each small primary floor by the compatible local basis.
    for p in (2,3,5,7,11,13):
        l,h=logs(p)
        old=F(sr,p)
        tower=K*sum(weighted_s(S,t) for t in powers(p*p,S-1))
        elementary=ss+F(sr-p*ss,p**3)-M+tower
        new=elementary if p==2 else max(elementary,ghost(K,S,J,p)[0])
        # new - old may be negative; use log endpoint accordingly.
        corr=2*(new-old)/W
        contribution=corr*(h if corr<0 else l)
        baseline+=contribution
        print('p',p,'correction lower',outward(contribution))
    tower=F(0)
    for p in ps:
        if p<K:continue
        if p*p>=S:break
        e=K*sum(weighted_s(S,t) for t in powers(p*p,S-1))
        tower+=2*e/W*logs(p)[0]
    baseline+=tower
    print('large-prime tower lower',outward(tower))
    print('baseline lower',outward(baseline))
    # Independently overcount capped split first-power residual by the primitive candidates.
    raw,prim=candidate_count(D,cap)
    print('cap all lattice points',raw,'nonramified primitive candidates',prim)
    assert prim==2490986
    split_res=F(n*J,1)/W*prim*logs(cap)[1]
    # For p<=X and p^k<=J use exact complete prefix residue.  For powers beyond J
    # use exact geometric tail at the first power > J, then all p>X via all-integer bound.
    residual=F(0)
    for p in ps:
        h=logs(p)[1];N=p*p
        while N<=J-1:
            residual+=h*F(column_residue(J,N),N)
            N*=p
        residual+=h*F(J*(J-1)*p,2*N*(p-1))
    residual+=F(J*(J-1),2)*F(X+1,X*X)*(logs(X)[1]+1)
    residual*=2*n/W
    col=split_res+residual
    print('split column upper',outward(split_res,upper=True),'universal higher-power residual upper',outward(residual,upper=True))
    print('complete column upper',outward(col,upper=True))
    # Prior round exact receipts; bounds here are conservative rounded inputs.
    # Charlier receipt is valid for slope L in [5.343,5.344].  The separate
    # production slope enclosure must be established for the same hypothetical h=1.
    metric=common+F('0.412416075939')+col
    debit=F('11.57595014358850');credit=F('4.28806250096632')
    gap=baseline-debit+credit-metric
    print('arch upper',outward(metric,upper=True))
    print('composed gap lower',outward(gap))
    # Nonpositive gap is an honest failure, not an assertion to be tuned away.
    print('GAP SIGN', 'POSITIVE' if gap>0 else 'NONPOSITIVE')

def replay():
    """Rebuild all three pinned components and verify the conservative receipts."""
    from pathlib import Path
    from tempfile import TemporaryDirectory
    from subprocess import run
    from hashlib import sha256
    import sys
    root=Path(__file__).resolve().parent
    pins={
        'directed_price.cpp':'4d4a5e0cab2a364143799255a303505846e56f96f8a482884194cb0bad9ece12',
        'split_loss_bands.cpp':'a18e94d4755921af0b5bf3effffa1f470d5ae7b81fc37229075543c9c338a17b',
        'charlier_metric.py':'97d2880d05c91c19e8a1f06f2210a0ee854330098615acf5079c1080a896d44f',
    }
    for path,sha in pins.items():assert sha256((root/path).read_bytes()).hexdigest()==sha
    def check(cmd,need):
        result=run(cmd,cwd=root,check=True,text=True,capture_output=True).stdout
        print(result,end='',flush=True)
        for marker in need:assert marker in result,marker
    with TemporaryDirectory() as tmp:
        for src,exe in [('directed_price.cpp','price'),('split_loss_bands.cpp','bands')]:
            run(['g++','-std=c++17','-O3','-Wall','-Wextra','-Werror',str(root/src),'-o',str(Path(tmp)/exe)],check=True)
        check([str(Path(tmp)/'price')],['proposed full slope interval=[6.59423367303797, 6.59424848860663]', 'total=[4.28806250096632, 4.28806250096633]', 'PASS: total is inside'])
        check([str(Path(tmp)/'bands'),'10000'],['primitive production count=682339694','upper with conservative ramified gross debit=[11.57595014358849, 11.57595014358850]'])
    check([sys.executable,str(root/'charlier_metric.py')],['correction [0.412223533384, 0.412416075939]', 'PASS: directed scalar metric and controls'])
    check([sys.executable,str(root/'local_valuation_controls.py')],['PASS: 36150 priced entries; 27 same-minor identities; 24 nonzero minors; 6 cap identities; 2298 bottom-order selections'])
    print('PASS: all prior pinned numerical receipts and local controls reproduced',flush=True)


if __name__=='__main__':
    import sys
    if sys.flags.optimize:raise RuntimeError('Assertions must remain enabled')
    assert sys.argv[1:] in ([],['--replay'])
    if sys.argv[1:]:replay()
    main()
