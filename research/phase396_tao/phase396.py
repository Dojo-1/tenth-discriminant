#!/usr/bin/env python3
"""Exact rational sign envelopes; classical analytic identities remain external."""
from fractions import Fraction as F
from math import comb, factorial, gcd, isqrt
from functools import lru_cache
import json

DEN=10**14
N=48
HS=(1,2,3,5,10,20,50,100,1000,2000,3000)

def root_lo(x,k):
    assert x>0 and k>0
    x=F(x); a,b=x.numerator*DEN**k,x.denominator
    lo,hi=0,DEN
    while hi**k*b<=a: hi*=2
    while hi-lo>1:
        m=(lo+hi)//2
        if m**k*b<=a: lo=m
        else: hi=m
    assert lo**k*b<=a<(lo+1)**k*b
    return F(lo,DEN)

def root_hi(x,k):return root_lo(x,k)+F(1,DEN)
def exp_lo(x,n=16):return sum(x**j/factorial(j) for j in range(n+1))
def log_unit(x,n=12):
    assert 1<=x<=2
    z=(x-1)/(x+1); lo=2*sum(z**(2*j+1)/F(2*j+1) for j in range(n))
    return lo,lo+2*z**(2*n+1)/((2*n+1)*(1-z*z))
def logs(x):
    x=F(x); assert x>0
    if x<1:
        l,u=logs(1/x);return -u,-l
    k=0
    while x>2: x/=2;k+=1
    l,u=log_unit(x); ll,uu=log_unit(F(2))
    return l+k*ll,u+k*uu

GAMMA_LO=sum(F(1,k) for k in range(1,129))-logs(F(128))[1]-F(1,256)
PI_HI=F(22,7)
R=F(1,200)
# For y>=sqrt(3)>17/10, r=e^(-pi*y)<1/200.
assert F(17,10)**2<3 and exp_lo(F(157,50)*F(17,10))>200
assert GAMMA_LO>F(577,1000)
# sqrt(y) |B_1/2| <= (4/sqrt(2))*r/(1-r)^2 < 3*r/(1-r)^2.
central_negative=2*root_hi(8*PI_HI,2)/exp_lo((GAMMA_LO+2)/2,12)+3*R/(1-R)**2
assert central_negative<F(14,5)

@lru_cache(None)
def eta(snum):
    assert snum in (3,7)
    vals=[(root_lo(F(1,j**3),4),root_hi(F(1,j**3),4)) for j in range(1,N+1)]
    if snum==7: vals=[(lo/(j+1),hi/(j+1)) for j,(lo,hi) in enumerate(vals)]
    l=u=F(0)
    for n in range(N):
        for k in range(n+1):
            v=F(comb(n,k),2**(n+1))
            lo,hi=vals[k]
            if k%2:l-=v*hi;u-=v*lo
            else:l+=v*lo;u+=v*hi
    return l,u+F(1,2**N)

def beta():
    a,b=F(3,8),F(1,2);c=e=F(1);s=t=F(0)
    for k in range(N):
        s+=c/(2**k*(a+k));t+=e/(2**k*(b+k))
        c*= (k+1-b)/(k+1);e*= (k+1-a)/(k+1)
    return root_lo(F(1,8),8)*s+root_lo(F(1,2),2)*t,root_hi(F(1,8),8)*(s+F(2,2**N)/(a+N))+root_hi(F(1,2),2)*(t+F(2,2**N)/(b+N))

Z7_LO=eta(7)[0]/(1-root_lo(F(1,8),4))
Z3_HI=eta(3)[1]/(root_lo(F(2),4)-1)
C_HI=beta()[1]*Z3_HI*root_hi(F(8),4)
assert Z7_LO>F(19,10) and C_HI<23
# z=y^(1/8): min A*z^7-C*z is -(6/7)*C*(C/(7*A))^(1/6).
# Weighted Bessel bound <= 2^(1+s)*pi^s/Gamma(s)*r/(1-r)^2 < 26*r/(1-r)^2.
seven_negative=F(6,7)*C_HI*root_hi(C_HI/(7*Z7_LO),6)+26*R/(1-R)**2
assert seven_negative<22
# At principal a=1 and d>=200, exp(-pi*sqrt(d))<10^-8.
assert F(30**10,factorial(10))>10**8
R0=F(1,10**8)

def principal_lower(d,which):
    assert d>=200
    if which=='half':
        return GAMMA_LO+logs(root_lo(F(d),2)/(8*PI_HI))[0]-4*R0/(1-R0)**2
    assert which=='seven'
    # At a=1, the unweighted Bessel prefactor <= 26 for d>=200.
    return Z7_LO-C_HI*root_hi(F(1,d**3),8)-26*R0/(1-R0)**2

def margin(d,H,which):
    if which=='half':
        cost=F(14,5)*(H-1)*root_hi(F(1,d),4)
    else:cost=22*(H-1)*root_hi(F(1,d**7),16)
    return principal_lower(d,which)-cost

def cutoff(H,which):
    lo,hi=199,200
    while margin(hi,H,which)<=0: hi*=2
    while hi-lo>1:
        m=(lo+hi)//2
        if margin(m,H,which)>0:hi=m
        else:lo=m
    assert margin(hi,H,which)>0
    if hi>200:assert margin(hi-1,H,which)<=0
    # d=653 cannot be a negative fundamental discriminant (653 mod 4=1).
    return {'exclude_from':hi,'integer_ceiling':hi-1,'margin':float(margin(hi,H,which)),
            'margin_sign_exact':1,'previous_certified':False if hi>200 else None}

def forms(d):
    assert d>0
    out=[]
    for a in range(1,isqrt(d//3)+1):
        for b in range(-a,a+1):
            if (b*b+d)%(4*a):continue
            c=(b*b+d)//(4*a)
            if a>c or gcd(gcd(a,abs(b)),c)!=1:continue
            if (abs(b)==a or a==c) and b<0:continue
            out.append((a,b,c))
    return out

def fundamental(d):
    squarefree=lambda n:all(n%(k*k) for k in range(2,isqrt(n)+1))
    return (d%4==3 and squarefree(d)) or (d%4==0 and d//4%4 in (1,2) and squarefree(d//4))

def chi_prime(D,p):
    if p==2:return 0 if D%2==0 else (1 if D%8 in (1,7) else -1)
    if D%p==0:return 0
    return 1 if pow(D%p,(p-1)//2,p)==1 else -1

def chi(D,n):
    v=1
    for p in range(2,isqrt(n)+1):
        while n%p==0:v*=chi_prime(D,p);n//=p
        if p*p>n:break
    return v*chi_prime(D,n) if n>1 else v

def norm_count(q,n):
    a,b,c=q;d=4*a*c-b*b;count=0
    # (2*a*u+b*v)^2+d*v^2=4*a*n. No search truncation.
    for v in range(-isqrt(4*a*n//d),isqrt(4*a*n//d)+1):
        z=4*a*n-d*v*v;r=isqrt(z)
        if r*r==z:count+=sum((x-b*v)%(2*a)==0 for x in {r,-r})
    return count

def coefficient_controls():
    ds=[3,4,7,8,11,15,19,20,23,24,31,40,47,56,71,84,163,427,1003,2003]
    count=0
    for d in ds:
        assert fundamental(d),d
        qs=forms(d);w=6 if d==3 else 4 if d==4 else 2
        assert qs and sum(a==1 for a,b,c in qs)==1
        for n in range(1,129):
            oracle=w*sum(chi(-d,k) for k in range(1,n+1) if n%k==0)
            assert sum(norm_count(q,n) for q in qs)==oracle,(d,n)
            count+=1
    assert norm_count(forms(23)[0],2)==0 and sum(norm_count(q,2) for q in forms(23))==4
    return {'discriminants':ds,'coefficient_checks':count,'class_counts':{d:len(forms(d)) for d in ds},'principal_only_hostile_D23':True}

def main():
    rows=[dict(H=h,half=cutoff(h,'half'),seven=cutoff(h,'seven')) for h in HS]
    result={'scope':'exact rational controls; analytic identities and zero-free inputs external','central_negative_constant_upper':float(central_negative),'seven_negative_constant_upper':float(seven_negative),'gamma_lower':float(GAMMA_LO),'zeta_7_4_lower':float(Z7_LO),'C_upper':float(C_HI),'rows':rows,'controls':coefficient_controls()}
    print(json.dumps(result,indent=2))

if __name__=='__main__':main()
