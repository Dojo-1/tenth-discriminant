"""Independent numerical representation control, NOT certified interval arithmetic."""
import json
import mpmath as mp
from hnmfa_audit import chi, KNOWN

mp.mp.dps = 45

def check(d):
    s=mp.mpf('0.5')
    # Hurwitz-zeta continuation of Dirichlet series, independently of Epstein formula.
    L=mp.power(d,-s)*sum(chi(-d,a)*mp.zeta(s,mp.mpf(a)/d) for a in range(1,d+1))
    dedekind=mp.zeta(s)*L
    b=d%2
    # Group Bessel double series by nk; no unit normalization is silently dropped.
    R=4*sum(sum(1 for k in range(1,n+1) if n%k==0)*(-1)**(b*n)*mp.besselk(0,mp.pi*mp.sqrt(d)*n) for n in range(1,21))
    principal_half=mp.euler+mp.log(mp.sqrt(d)/(8*mp.pi))+R
    w=6 if d==3 else 4 if d==4 else 2
    principal=2*principal_half/w
    return {'d':d,'dedekind':mp.nstr(dedekind,28),'principal':mp.nstr(principal,28),'abs_difference':mp.nstr(abs(principal-dedekind),10)}, abs(principal-dedekind)

if __name__=='__main__':
    rows=[]
    for d in KNOWN:
        row,error=check(d); assert error<mp.mpf('1e-36'),row; rows.append(row)
    hostile,error=check(23); assert error>mp.mpf('0.01'),hostile
    print(json.dumps({'mpmath':mp.__version__,'decimal_precision':45,'bessel_product_cutoff':20,'known_fields':rows,'nonprincipal_control':hostile,'status':'numerical consistency only'},indent=2))
