"""Rational controls for the Phase487 chart. Run without -O."""
from fractions import Fraction as F
import json
if not __debug__: raise RuntimeError("Enable assertions")
t=194  # conservative lower bound for the fourth root
D=38000**2
assert t**4 <= D < 195**4
R=D//4
S=R//28
a=F(40257,100000)
b=F(402571,1000000)
assert (D,R,S)==(1444000000,361000000,12892857)
assert (b-a)*t**3>=1
assert F(15*t,112)-64*b>=F(1,5)
assert b/F(48499,1000)<=F(8302,10**6)
assert F(8303,14)<=594
assert F(5,R)<=F(14,10**9)
err=2*b*(F(1,t)+F(1,t**3))+F(3,t**4)
from math import isqrt
ends=[]
for v in [38000,38416]:
    w=sum(isqrt(40257**2*v-10000000000*y*y) for y in range(-78,79))
    ends.append(w)
    assert 2*F(w,100000)-F(508929,10**6)*v>F(157,v)
assert ends==[967526043,977592358]
low=F(508929,10**6)
high=F(3141593,10**6)*b*b+err
assert F(57,112)<F(508929,10**6)<=low
assert high<=F(517600,10**6)<F(58*S,112*S+111)
A,B,C,E=1-F(1,S),1-F(2,S),2-F(3,S),1-F(64,S)
M,N,O=[F(i,10**12) for i in (1007750212450037,3115602970631,769316509196)]
saving=(A*(F(1,64)-F(1,S))*M+A*B*E*N+A*B*C*E*O/6)/F(28000004,10**6)**2
assert saving>=F(2438,100000)
def log_bounds(x):
    z=(x-1)/(x+1)
    lo=2*sum(z**(2*j+1)/(2*j+1) for j in range(24))
    return lo,lo+2*z**49/(49*(1-z*z))
l,u=log_bounds(1/b)
assert F(90988,100000)<l<u<F(90990,100000)
l,u=[30*x+y for x,y in zip(log_bounds(F(2)),log_bounds(F(D,2**30)))]
assert F(210906,10000)<l<u<F(210908,10000)
margin=(F(999997,10**6)-F(89,112))*F(210906,10000)-F(5933,1000)+F(9189+22793+1681+1243+2438,100000)+F(693147,4000000)+F(8075,10**6)+F(104722,100000)
assert margin>0
assert F(90988,100000)+F(386252,2800000)-F(597,10**6)>=F(104722,100000)
assert margin+(F(999997,10**6)-F(89,112))*(F(210715,10000)-F(210906,10000))<0
print(json.dumps(dict(ends=ends,D=D,R=R,S=S,count_lower=str(low),count_upper=str(high),saving=str(saving),scalar_margin=str(margin)),indent=2))
