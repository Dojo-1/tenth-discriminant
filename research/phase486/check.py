"""Rational controls for the Phase497 chart. Run without -O."""
from fractions import Fraction as F
import json
if not __debug__: raise RuntimeError("Enable assertions")
t=F(1939,10)  # conservative lower bound for the fourth root
D=37616**2
assert t**4 <= D < 195**4
R=D//4
S=R//28
a=F(402492,1000000)
b=F(402493,1000000)
assert (D,R,S)==(1414963456,353740864,12633602)
assert (b-a)*t**3>=1
assert F(15*t,112)-64*b>=F(1,5)
assert b/F(48474,1000)<=F(8307,10**6)
assert F(8308,14)<=594
assert F(5,R)<=F(15,10**9)
err=2*b*(F(1,t)+F(1,t**3))+F(3,t**4)
from math import isqrt
ends=[]
for v in [37616,38025]:
    w=sum(isqrt(402492**2*v-1000000000000*y*y) for y in range(-78,79))
    ends.append(w)
    assert 2*F(w,1000000)-F(508929,10**6)*v>F(157,v)
assert ends==[9571983998,9677800578]
# The local chart must not be extrapolated to 196^4.
far=sum(isqrt(402492**2*38416-1000000000000*y*y) for y in range(-78,79))
assert 2*F(far,1000000)<F(57,112)*38416
low=F(508929,10**6)
high=F(3141593,10**6)*b*b+err
assert F(57,112)<F(508929,10**6)<=low
assert high<=F(513300,10**6)<F(115*S,2*(112*S+111))
outer=F(402571,10**6)
assert F(3141593,10**6)*outer**2+2*outer*(F(1,t)+F(1,t**3))+F(3,t**4)<=F(513300,10**6)
assert F(19800,R)<=F(56,10**6)
assert F(19999999,20000000)*F(99999999,100000000)**2>=F(9999999,10**7)
assert F(12541084,10**9)>=F(1254,10**5)
A,B,C,E=1-F(1,S),1-F(2,S),2-F(3,S),1-F(64,S)
M,N,O=[F(i,10**12) for i in (1007750212450037,3115602970631,769316509196)]
saving=(A*(F(1,64)-F(1,S))*M+A*B*E*N+A*B*C*E*O/6)/F(28000004,10**6)**2
assert saving>=F(2438,100000)
# The injected rows r=S-1-i, 0<=i<5*S//8, all lie below rho+S.
m=5*S//8
assert 8*15*S<=5*64*(S-m)
credit=F(1529,1000)*S*m-F(112,100)*m*(m-1)/2
assert credit>=F(938,1000000)*R**2
assert (F(1529,1000)-F(112*5,1600))*F(624,1000)>=F(938,1000000)*F(28000004,1000000)**2
assert F(88,100)*(S-1-(S-1))+2*(S-1)-F(30,64)*S-F(2,1000)*S>=F(1529,1000)*S
def log_bounds(x):
    z=(x-1)/(x+1)
    lo=2*sum(z**(2*j+1)/(2*j+1) for j in range(24))
    return lo,lo+2*z**49/(49*(1-z*z))
# Only the improvement over the outer estimate applies to these rows.
n=S//2
assert 2*(S-n)>=S
assert log_bounds(F(32,15))[0]>F(75,100)
assert log_bounds(F(8,5))[0]>F(44,100)
assert 2*(F(75,100)-F(44,100))==F(62,100)
assert F(62,100)*n*(n-1)/2>=F(98,1000000)*R**2
assert F(31,100)*F(499,1000)**2>=F(98,1000000)*F(28000004,1000000)**2
k=3*S//8
assert 8*(S-k)>=5*S
assert log_bounds(F(8,3))[0]>F(94,100)
assert 2*(F(94,100)-F(75,100))==F(38,100)
assert F(19,100)*k*(k-1)>=F(33,1000000)*R**2
assert F(19,100)*F(374,1000)**2>=F(33,1000000)*F(28000004,1000000)**2
assert 24380+938+98+33==25449
l,u=log_bounds(1/b)
assert F(91007,100000)<l<u<F(91010,100000)
l,u=[30*x+y for x,y in zip(log_bounds(F(2)),log_bounds(F(D,2**30)))]
assert F(210703,10000)<l<u<F(210705,10000)
tail=F(9210440367148,10**16)+F(99995001,10**12)
assert F(8646130782816-6856198325360,10**12)+tail <= F(1790954,10**6)
assert F(133259338177,10**12)+tail <= F(134281,10**6)
assert F(150001,100000)+F(1790954,10**6)+F(56,10**6) <= F(329102,100000)
assert F(329102,100000)+F(134281,3000000)*F(28000004,10**6)+F(9999999,10**7)*F(13863,10000)<=F(593061,100000)
slots=[sum(all((9937+210*k+r)%p for p in (2,3,5,7,11,13)) for r in range(210)) for k in range(143)]
assert max(slots)==42
cap=F(21078,10**8)
assert F(42,210)*F(41,4*9726)<=cap
assert F(9999,10000)*F(10332,1000)*(F(1021,10**6)-cap)>=F(8370,10**6)
margin=(F(9999999,10**7)-F(89,112))*F(210703,10000)-F(593061,100000)+F(9189+22793+1681+1254,100000)+F(25449,1000000)+F(693147,4000000)+F(8370,10**6)+F(104741,100000)
assert margin>0
assert F(91007,100000)+F(386233,2800000)-F(597,10**6)>=F(104741,100000)
assert margin-F(65,100000)<0
assert sum(isqrt(40246**2*37616-10000000000*y*y) for y in range(-78,79))*2 < F(57,112)*37616*100000
print(json.dumps(dict(slots=slots,ends=ends,D=D,R=R,S=S,count_lower=str(low),count_upper=str(high),saving=str(saving),scalar_margin=str(margin)),indent=2))
