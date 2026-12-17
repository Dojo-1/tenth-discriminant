"""Rational controls for the proposed 195 chart. Run without -O."""
from fractions import Fraction as F
import json
if not __debug__: raise RuntimeError("Enable assertions")
t=195
D=t**4
R=D//4
S=R//28
a=F(40260,100000)
b=F(402601,1000000)
assert (D,R,S)==(1445900625,361475156,12909827)
assert (b-a)*t**3>=1
assert F(15*t,112)-64*b>=F(1,3)
assert b/F(48749,1000)<=F(8259,10**6)
assert F(8260,14)<=591
assert F(5,R)<=F(14,10**9)
err=2*b*(F(1,t)+F(1,t**3))+F(3,t**4)
from math import isqrt
ends=[]
for v in [38025,38416]:
    w=sum(isqrt(4026**2*v-100000000*y*y) for y in range(-78,79))
    ends.append(w)
    assert 2*F(w,10000)-F(508929,10**6)*v>1
assert ends==[96828300,97772754]
low=F(508929,10**6)
high=F(3141593,10**6)*b*b+err
assert F(57,112)<F(508929,10**6)<=low
assert high<=F(517304,10**6)<F(58*S,112*S+111)
A,B,C,E=1-F(1,S),1-F(2,S),2-F(3,S),1-F(64,S)
M,N,O=[F(i,10**12) for i in (1007750212450037,3115602970631,769316509196)]
saving=(A*(F(1,64)-F(1,S))*M+A*B*E*N+A*B*C*E*O/6)/F(28000004,10**6)**2
assert saving>=F(2438,100000)
def log_bounds(x):
    z=(x-1)/(x+1)
    lo=2*sum(z**(2*j+1)/(2*j+1) for j in range(24))
    return lo,lo+2*z**49/(49*(1-z*z))
l,u=log_bounds(1/b)
assert F(90980,100000)<l<u<F(90982,100000)
l,u=[30*x+y for x,y in zip(log_bounds(F(2)),log_bounds(F(D,2**30)))]
assert F(210919,10000)<l<u<F(210921,10000)
margin=(F(999997,10**6)-F(89,112))*F(210919,10000)-F(5933,1000)+F(9189+22793+1681+1243+2438,100000)+F(693147,4000000)+F(8075,10**6)+F(10471,10000)
assert margin>0
print(json.dumps(dict(ends=ends,D=D,R=R,S=S,count_lower=str(low),count_upper=str(high),saving=str(saving),scalar_margin=str(margin)),indent=2))
