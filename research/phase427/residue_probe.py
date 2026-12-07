#!/usr/bin/env python3
"""Numerical Mellin residue diagnostic; not rigorous interval arithmetic."""
import mpmath as m
import json
m.mp.dps=42
C=lambda z:m.pi/(2*m.gamma(1+z)*m.sin(m.pi*z/2))
a=m.mpf(5)/2; A=C(a)/(2*m.zeta(m.mpf(1)/2)); rows=[]; mags=[]; maxerr=m.mpf(0); maxder=m.mpf(0); maxzero=m.mpf(0)
for i in range(1,25):
    r=m.zetazero(i); t=r.imag; dz=m.diff(m.zeta,r); c=C(3-r)*m.zeta(2*r)/dz/A; v=abs(c); mags.append(v)
    closed=m.sqrt(m.pi/2)/m.sqrt((t*t+m.mpf(1)/4)*(t*t+m.mpf(9)/4)*(t*t+m.mpf(25)/4)); e=abs(abs(C(3-r))/closed-1); maxerr=max(e,maxerr)
    h=m.mpf('1e-12'); sec=(m.zeta(r+h)-m.zeta(r-h))/(2*h); maxder=max(maxder,abs(sec/dz-1));maxzero=max(maxzero,abs(m.zeta(r)))
    rows.append([i,m.nstr(t,24),m.nstr(c.real,24),m.nstr(c.imag,24),m.nstr(v,24)])
print(json.dumps({'precision_digits':42,'zero_count':24,'A':m.nstr(A,24),'rows':rows,'max_normalized_residue':m.nstr(max(mags),24),'double_abs_sum':m.nstr(2*sum(mags),24),'first_three_sum_squares':m.nstr(sum(v*v for v in mags[:3]),24),'first_three_star_min_eigenvalue':m.nstr(1-m.sqrt(sum(v*v for v in mags[:3])),24),'max_closed_weight_relative_difference':m.nstr(maxerr,10),'max_derivative_secant_relative_difference':m.nstr(maxder,10),'max_zero_residual':m.nstr(maxzero,10)},indent=2))
