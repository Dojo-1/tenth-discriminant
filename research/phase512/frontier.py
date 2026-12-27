"""Exploratory rational checks for the 176^4 interval. Run with Python 3."""
from fractions import Fraction as F
from math import isqrt

def C(k):
    return F(k,k+1)**k/(k+1)

def log_lower(x):
    assert 1 <= x <= 2
    z=(x-1)/(x+1)
    return 2*sum(z**i/i for i in range(1,33,2))

def log_floor(x):
    k=x.bit_length()-1
    return k*log_lower(F(2))+log_lower(F(x,2**k))

S=8500000
A=F(28000004,10**6)
D=176**4
assert D//112>=S and D//4>=239000000
assert 27*10**6 <= 4*S
assert 64*F(402661,10**6)+F(1,20)<F(17*176,112)
assert F(402661,43999)*1000 < 9155 and F(9156,14)<655
assert F(90965,100000)+F(386275,2800000)-F(658,10**6)>=F(104693,100000)
assert log_floor(D)>F(206819,10000)
assert log_lower(F(1000,756))>F(279,1000)
for k in range(1,37):
    assert F(1,100)<=C(k)<=1
    assert (1-F(755,1000)*C(k))**(k+1)<=F(756,1000)
    if k>1:
        # log(C(k-1)/C(k)) >= 2z >= 1/k by the positive atanh series.
        assert 2*k*(C(k-1)-C(k)) >= C(k-1)+C(k)

# In section b choose largest admissible k<=3b with s<floor(b*S/k).
# Then k*T<=b*S and rho<=floor(S/3)<=T. Each gain 1/k appears once.
gain=F(0)
for b in range(1,13):
    gain+=F(279,1000)*(1-F(1,S))
    for k in range(b+1,3*b+1):
        gain+=(F(b,k)-F(2,S))**2/k
gain=2*gain/A**2
assert gain>F(19183,10**6)
print("Degree-dependent gain",float(gain))
m1=sum(10**12//i for i in range(82,1793))
m2=sum(64*10**12//(i*i) for i in range(82,1793))
u,v,w,e=F(S-1,S),F(S-2,S),F(2*S-3,S),F(S-64,S)
assert 2*u*F(25026561,10**6)/A**2>=F(63843,10**6)
assert (u*(F(1,64)-F(1,S))*F(1007750212450037,10**12)+u*v*e*(m1+w*m2/6)/10**12)/A**2>=F(2434,100000)
assert F(5,239000000)<F(21,10**9)
cols=horiz=0
for p in (2,3,5,7,11,13,17,19,23,29,31,37,41):
    ell=log_floor(p)
    cols+=int(10**9*ell*(sum(F(1,p**i) for i in range(2,7))/58-F(21,10**9)))
    horiz+=int(10**9*ell*(1/(A*p*p)-F(2,239000000)))
assert cols>=12390000 and horiz>=16810000
margin=((F(999997,10**6)-F(89,112))*F(206819,10000)-F(593066,100000)
        +F(9189+22793+1681+1239+104693,100000)+F(693147,4000000)
        +F(8370+63843+24340+19183,10**6))
assert margin>F(14,10000)
print("Conditional scalar margin",margin,float(margin))

def strip(a,b,y):
    # v=sqrt(D). Interpolate integer widths. The squared width is convex.
    def W(v):
        return sum(isqrt(402660**2*v-10**12*j*j) for j in range(-y,y+1))
    m=F(W(b)-W(a),b-a)
    def slack(v):
        return (2*v*(W(a)+m*(v-a))-508929*v*v)/10**6-(2*y+1)-30000
    candidates=[a,b]
    if 2*m>508929:
        vertex=(m*a-W(a))/(2*m-508929)
        if a<vertex<b:
            candidates.append(vertex)
    minimum=min(map(slack,candidates))
    assert minimum>0
    print(a,b,2*y+1,"rows, minimum chord slack",float(minimum))
strip(176**2,31100,70)
strip(31100,177**2,71)
