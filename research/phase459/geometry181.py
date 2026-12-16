"""Exact scalar and slice controls for the outward old-radius chart at t >= 181."""
from fractions import Fraction as F
from math import isqrt
import json

A=F(405001,1000000)
a=F(81,200)
PI_LO=F(314159,100000)
PI_HI=F(22,7)
N=181
D0=N**4
S0=D0//100

def floor12(x):
    return str(x.numerator*10**12//x.denominator)

def coefficients(t):
    return (PI_LO*a*a-2*A/t-2*A/t**3-F(3,t**4),
            PI_HI*A*A+2*A/t+2*A/t**3+F(1,t**4))

def radius(d):
    n=81**4*d**3; q=200**4; z=(n+q-1)//q
    r=isqrt(isqrt(z)); r+=r**4<z
    assert q*(r-1)**4<n<=q*r**4
    return r

def count(d,r):
    y=isqrt(r*r//d)
    return 2*r+1+sum(4*isqrt(r*r-d*k*k)+2 for k in range(1,y+1)),y

def main():
    lo,hi=coefficients(N); oldlo,oldhi=coefficients(N-1)
    assert lo>F(5108,10000) and hi<F(51999,100000)
    assert F(51999,100000)*(100*S0+99)<52*S0
    assert oldhi*(100*((N-1)**4//100)+99)>52*((N-1)**4//100)
    assert F(24,10000000)<F(3,10**6)
    assert F(15*N,100)-64*A>F(1,10)
    domains=slices=observations=old_long_inactive=0
    min_slack=min_capacity=min_area_margin=None
    max_directed_upper=F(0)
    for t in (181,182,190,200,4096):
        for k in range(73):
            d=t**4+(53*k+96)%100; R=d//4; S=R//25; rho=radius(d)
            C,Y=count(d,rho); b=isqrt(d); h=b+(b*b<d)
            lower=PI_LO*rho*rho/h-2*rho-2*Y-3
            upper=PI_HI*rho*rho/b+2*rho+2*Y+1
            assert F(5108,10000)*d<=lower<=C<=upper<=F(51999,100000)*d
            assert C>2*R+S and C<=52*S
            assert 10000000<=S and 268000000<=R and 25*S<=R<=F(25000003,1000000)*S
            assert 1000<=rho<R and 64*rho<=15*S
            old_long_inactive+=int((77*S+63)//64<rho+S)
            for j in range(365):
                i=79+1520*j//364
                row=(i*S+63)//64+(S//64-1)*((71*j)%365)//364
                assert i*S<=64*row<(i+1)*S and row<R and rho+S<=row
                observations+=1
            domains+=1; slices+=Y+1
            slack=C-2*R-S; cap=52*S-C; area=lower/d-F(5108,10000)
            min_slack=slack if min_slack is None else min(min_slack,slack)
            min_capacity=cap if min_capacity is None else min(min_capacity,cap)
            min_area_margin=area if min_area_margin is None else min(min_area_margin,area)
            max_directed_upper=max(max_directed_upper,upper/d)
    assert domains==365 and observations==365*365 and old_long_inactive>0
    return dict(threshold=D0,min_S=S0,lower=str(lo),upper=str(hi),lower_floor1e12=floor12(lo),upper_floor1e12=floor12(hi),old180_upper_floor1e12=floor12(oldhi),domains=domains,actual_slices=slices,long_activation_cells=observations,old_start77_inactive=old_long_inactive,min_actual_interpolation_slack=min_slack,min_actual_capacity_slack=min_capacity,min_directed_area_margin_floor1e12=floor12(min_area_margin),max_directed_upper_floor1e12=floor12(max_directed_upper),scope='Bounded exact controls; 181 is geometry-domain threshold, not an actual-field bound. At 180 only the sufficient upper capacity certificate fails.')

if __name__=='__main__':
    print(json.dumps(main(),indent=2))
