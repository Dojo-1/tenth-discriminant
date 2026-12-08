#!/usr/bin/env python3
"""A 287^4 scalar candidate, not an actual-field or Lean theorem."""
from folded_columns import fold_control
from genus_capacity import F, check
from phase396 import logs
import json

def main():
    t=287;D=t**4;R=D//4;S=R//25;a=F(440001,1000000)
    Qupper=F(22,7)*a*a+2*a/t+2*a/t**3+F(1,t**4)
    check(Qupper<F(612,1000),'uniform ellipse cardinality envelope')
    # S=floor(D/100); C=|Q|. Full rank forces n<=CJ, otherwise zero determinant.
    check((F(1,100)-F(99,100*D))/F(612,1000)>F(1,62),'uniform S/C')
    check(R>=10**8 and S>=500000 and t**3>=10**6,'dimension guards')
    check(F(D-3,4)>=70*t**3 and a/70<F(63,10000),'radius guard')
    check(16895455*F(1,625000*D)<=F(1,100000) and F(42,R)<=F(1,1000000),'rounding debts')
    l287=F(56594,10000);l2=F(6931,10000);l3=F(10986,10000)
    for x,l in ((287,l287),(2,l2),(3,l3)):check(logs(F(x))[0]>=l,'log bound')
    old=F(199997,1000000)*4*l287-F(57103,10000)+F(9899,10000)+l2/4+F(4659,625000)+F(6931,1000000)+F(873747,250000000)-F(1,100000)-F(1,1000000)
    # For p=3: 2I/(R^2 S) >= S/(C*p^2) - 1/(R*C*p^2) - 2(1+1/p^2)/R.
    gain=(F(1,62*9)-F(3,10**8))*l3
    margin=old+gain;check(old<0<margin,'conditional scalar separation')
    # Nontrivial positive determinant with column floor >0.
    small=fold_control(7,3,10,5,10,[(0,0),(0,1),(0,-1),(1,1),(1,-1)])
    check(small['positive_det'] and small['column_floor']==5,'positive nonzero floor')
    print(json.dumps(dict(scope='conditional scalar certificate only; rederive Phase393 upper and row lower on 287 domain, prove folded source quotient and joint prime assembly',D=D,Qupper=str(Qupper),old=str(old),gain=str(gain),margin=str(margin),margin_decimal=float(margin),small=small),indent=2))
if __name__=='__main__':main()
