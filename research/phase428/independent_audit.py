#!/usr/bin/env python3
"""Independent square-divisor Mobius construction and direct dyadic roots."""
from array import array
from math import isqrt
from pathlib import Path
import json
HERE=Path(__file__).resolve().parent
r=json.loads((HERE/'receipt.json').read_text())
s=json.loads((HERE/'sign_receipt.json').read_text())
N=r['N']; P=int(s['scale'])
# lambda(n)=sum_{j*j|n} mu(n/(j*j)). Independent sieve for mu.
prime=bytearray(b'\x01')*(N+1);prime[:2]=b'\x00\x00'
for p in range(2,isqrt(N)+1):
    if prime[p]: prime[p*p:N+1:p]=b'\x00'*((N-p*p)//p+1)
mu=array('b',[1])*(N+1);mu[0]=0
for p in range(2,N+1):
    if not prime[p]:continue
    for n in range(p,N+1,p):mu[n]=-mu[n]
    q=p*p
    if q<=N:mu[q:N+1:q]=array('b',[0])*((N-q)//q+1)
lam=array('b',mu)
for j in range(2,isqrt(N)+1):
    q=j*j
    for k in range(1,N//q+1):lam[q*k]+=mu[k]
assert lam[1]==1 and all(abs(x)==1 for x in lam[1:])
check={x['n']:x for x in r['checkpoints']}; arms={x['first_negative_T']:x for x in s['arms']}
A=B=C=0; max_after=-N; minimum=0; at=0; count=0; coeff=0
for n in range(1,N+1):
    v=lam[n]; A+=v; B+=n*v; C+=n*n*v
    if n>=2:max_after=max(max_after,A)
    if A<minimum:minimum=A;at=n
    U=n*A-B-n; V=n*n*A-2*n*B+C-n*n
    assert A<=1 and U<0 and V<0
    if n in check:
        a=check[n];assert (A,U,V)==(a['A'],int(a['U']),int(a['V']));count+=1
    if n in arms:
        a=arms[n]; b=1<<a['k']; e=b-1; den=2*b*b*n*n
        K=(1-A)*den-2*e*b*n*U-e*(e+b)*V
        assert (K,den)==(int(a['coefficient_numerator']),int(a['coefficient_denominator']))
        lo=int(a['power_lower_scaled']);hi=int(a['power_upper_scaled'])
        assert lo**b*n**e<=P**b<=hi**b*n**e
        coeff+=1
assert (max_after,minimum,at,A)==(r['maximum_A_after_1'],r['minimum_A'],r['minimum_A_first_at'],r['A_at_N'])
# Independent direct eighth-root enclosures, every cutoff through 321.
# floor(P*n^(-7/8)) = repeated isqrt of floor(P^8/n^7).
SL=SU=A=B=C=0;cross=None;previous=None
for n in range(1,322):
    q=P**8//n**7
    lo=isqrt(isqrt(isqrt(q)));hi=lo+(lo**8*n**7!=P**8)
    assert lo**8*n**7<=P**8<=hi**8*n**7
    v=lam[n];SL+=lo if v==1 else -hi;SU+=hi if v==1 else -lo
    A+=v;B+=v*n;C+=v*n*n;U=n*A-B-n;V=n*n*A-2*n*B+C-n*n
    den=128*n*n;K=(1-A)*den-112*n*U-105*V
    # 7/8*(1+7/8)*V/(2*n*n) has numerator 105 in den 128*n*n.
    low=SL+K*lo//den; high=SU+(K*hi+den-1)//den
    if n<321:assert low>=0;previous=(low,high)
    else:assert high<0;cross=(low,high)
assert int(s['arms'][1]['lower_scaled'])<=cross[0]<=cross[1]<=int(s['arms'][1]['upper_scaled'])
print(json.dumps({'N':N,'method':'Mobius square-divisor convolution; exact independent moment formula; direct eighth roots','prefix_checks':N,'checkpoint_matches':count,'boundary_coefficient_and_power_checks':coeff,'max_prefix_after_1':max_after,'min_prefix':minimum,'first_minimum_at':at,'first_7_8_crossing':321,'direct_320_scaled':list(map(str,previous)),'direct_321_scaled':list(map(str,cross)),'scale':str(P)},indent=2))
