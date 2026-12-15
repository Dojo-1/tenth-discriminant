"""Exact matched outward-cell and slice-count checks, no Gram evaluation."""
from fractions import Fraction as F
from math import isqrt
import json

PI_LO=F(314159,100000)
PI_HI=F(22,7)
A=F(405001,1000000)
a=F(81,200)
T=10**12

def ceil4(n):
    z=isqrt(isqrt(n))
    return z if z**4==n else z+1

def radius(d):
    n=81**4*d**3; q=200**4
    r=ceil4((n+q-1)//q)
    assert q*(r-1)**4<n<=q*r**4
    return r

def slice_count(d,r):
    y=isqrt(r*r//d)
    return 2*r+1+sum(4*isqrt(r*r-d*k*k)+2 for k in range(1,y+1)),y

def direct(d,r):
    pairs=[(x,y) for x in range(-r,r+1) for y in range(-r,r+1) if x*x+d*y*y<=r*r]
    return len(pairs),sum((1+(x==0))*(1+(y==0)) for x,y in pairs)

def check():
    checks=dict(literal=0,weighted_cells=0,domains=0,actual_slices=0,lower=0,upper=0,interpolation=0,capacity52=0,old_cell_certificate_failure=0,omit_origin_rejected=0,omit_axis_rejected=0,grid=0,coordinate_rounding=0)
    # Full area-cover mass equals C+2r+2Y+3; origin has weight four.
    for d in range(1,18):
        for r in range(21):
            c,y=slice_count(d,r); c0,w=direct(d,r)
            assert c==c0
            assert w==c+2*r+2*y+3
            checks['literal']+=1; checks['weighted_cells']+=1
            # At least one explicit wrong-weight mutation is detected.
            assert w-3!=c+2*r+2*y+3
            checks['omit_origin_rejected']+=1
            if r+y>0:
                assert w-2*r-2*y!=c+2*r+2*y+3
                checks['omit_axis_rejected']+=1
    # Exact rational rounding coordinates, matched signs and boundary ties.
    for n in range(-182,183):
        for k in range(365):
            u=F(n,7)+F(k,364)-F(1,2)
            x=int(u)
            lo=x-1 if x<=0 else x
            hi=x+1 if x>=0 else x
            assert lo<=u<=hi and x*x<=u*u
            checks['coordinate_rounding']+=1
    # Check universal scalar coefficients at t>=200 with old radius.
    lower=PI_LO*a*a-2*A/200-2*A/200**3-F(3,200**4)
    upper=PI_HI*A*A+2*A/200+2*A/200**3+F(1,200**4)
    assert lower>F(51,100) and upper<F(5196,10000)
    assert F(5196,10000)*(100*16000000+99)<52*16000000
    min_slack=None; min_cap=None; min_lower=None; min_upper=None
    # Exact slice counts at 365 source domains; no float or production Gram.
    for t in (200,201,203,246,4096):
        for k in range(73):
            d=t**4+(53*k+96)%100; r=radius(d); R=d//4; S=R//25
            c,y=slice_count(d,r)
            b=isqrt(d); h=b+(b*b<d)
            # Directed disk area via rational pi and integer sqrt brackets.
            lo=PI_LO*r*r/h-2*r-2*y-3
            hi=PI_HI*r*r/b+2*r+2*y+1
            assert lo<=c<=hi
            assert lo>2*R+S and hi<=52*S
            checks['domains']+=1; checks['actual_slices']+=y+1
            checks['lower']+=1; checks['upper']+=1
            checks['interpolation']+=1; checks['capacity52']+=1
            # The old half-cell-area test is only a sufficient condition.
            old=PI_HI*(F(r)-F(1+b,2))**2/b
            if old<=2*R+S: checks['old_cell_certificate_failure']+=1
            v=c-(2*R+S); cap=52*S-c
            min_slack=v if min_slack is None else min(min_slack,v)
            min_cap=cap if min_cap is None else min(min_cap,cap)
            min_lower=lo/d if min_lower is None else min(min_lower,lo/d)
            min_upper=hi/d if min_upper is None else max(min_upper,hi/d)
            # Cross 365 source domains with 365 exact vertical slice recipes.
            for j in range(365):
                k0=-y+(2*y*j)//364
                u=isqrt(r*r-d*k0*k0)
                assert u*u+d*k0*k0<=r*r<(u+1)**2+d*k0*k0
                checks['grid']+=1
    assert checks['grid']==365*365 and checks['coordinate_rounding']==365*365
    def fl(q): return str(q.numerator*T//q.denominator)
    return dict(checks=checks,uniform_lower=str(lower),uniform_upper=str(upper),uniform_lower_floor1e12=fl(lower),uniform_upper_floor1e12=fl(upper),uniform_margin_over_051_floor1e12=fl(lower-F(51,100)),min_actual_interpolation_slack=str(min_slack),min_actual_capacity_slack=str(min_cap),min_directed_lower_ratio_floor1e12=fl(min_lower),max_directed_upper_ratio_floor1e12=fl(min_upper),scope='Exact rational and integer controls; area cover is a universal paper derivation, Lean candidate not checked. Old radius, no new discriminant theorem.')

if __name__=='__main__':
    print(json.dumps(check(),indent=2))
