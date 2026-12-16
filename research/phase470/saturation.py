"""Independent exact quotient-remainder saturation controls; no Gram evaluation."""
import json
from fractions import Fraction as F


def valuation(R, S, p):
    m = min(max(S-1, 0), R//p)
    return R*S*m - R*m*(m+1)//2 - p*S*m*(m+1)//2 + p*m*(m+1)*(2*m+1)//6


def proxy(R, S, p):
    return (F(S)-F(1,2))*(F(R*(R-1),2*p)-R)-F(R*(R-1)*(2*R-1),12*p*p)


def delta(R, S, p):
    return 2*(valuation(R,S,p)-proxy(R,S,p))


def main():
    checks = dict(cells=0, saturated=0, full_only=0, overlap=0,
                  literal=0, affine_forward=0, residue_positive=0,
                  missing_residue_rejected=0, backward_extension_rejected=0,
                  backward_extension_holds=0, positive_slope=0,
                  zero_radius=0, zero_depth=0, q_zero=0)
    for S in (1,2,7,13,31):
        for R in range(73):
            for p in range(1,366):
                checks['cells'] += 1
                q,e = divmod(R,p)
                V = valuation(R,S,p)
                if R <= 24 and p <= 8:
                    assert V == sum(min(r//p,t) for r in range(R) for t in range(S))
                    checks['literal'] += 1
                d = delta(R,S,p)
                d0 = delta(R,q,p)
                slope = R + F(R,p) + F(e*(p-e),p)
                assert slope >= 0
                checks['positive_slope'] += int(slope > 0)
                checks['zero_radius'] += int(R==0)
                checks['q_zero'] += int(q==0)
                pred = d0+(S-q)*slope
                if S>=q:
                    checks['saturated']+=1
                    assert d == pred
                    assert delta(R,S+1,p)-d == slope
                    checks['affine_forward']+=1
                    if S==q:
                        checks['overlap']+=1
                    if e>0 and S>q:
                        assert d != d0+(S-q)*(R+F(R,p))
                        checks['missing_residue_rejected']+=1
                    checks['residue_positive']+=int(e>0)
                    assert d>=0
                else:
                    checks['full_only']+=1
                    checks['backward_extension_holds' if d==pred else 'backward_extension_rejected']+=1
                # Explicit zero-depth boundary: q=0 admits the same affine identity.
                if q==0:
                    assert delta(R,0,p)==d0
                    checks['zero_depth']+=1
    assert checks['cells']==365*365 and checks['missing_residue_rejected']>0
    assert checks['backward_extension_rejected']>0
    # Large chart anchors: exact tail contribution of the already-retained primes.
    prime=[True]*10001; prime[:2]=[False,False]
    for p in range(2,101):
        if prime[p]: prime[p*p::p]=[False]*((10000-p*p)//p+1)
    P=[p for p in range(29,10001) if prime[p]]
    rows=[]
    for t in (198,200,246,4096,10**6):
        D=t**4; R=D//4; S=R//28; W=R*R*S
        # Directed rational log lower: log p >= floor(log2 p) * 0.693147.
        mass=F(0); min_mass=None
        for p in P:
            q,e=divmod(R,p)
            assert 0<q<=S
            d=delta(R,S,p)
            slope=R+F(R,p)+F(e*(p-e),p)
            assert d==delta(R,q,p)+(S-q)*slope
            assert d>0
            # Use only the affine increment; base residual remains uncredited.
            m=F((S-q),W)*slope*F((p.bit_length()-1)*693147,10**6)
            mass+=m
            min_mass=m if min_mass is None else min(min_mass,m)
        rows.append(dict(t=t,retained_tail_primes=len(P),increment_floor1e18=mass.numerator*10**18//mass.denominator))
    return dict(checks=checks,tail_rows=rows,scope='Finite exact controls on the original valuation and proxy; no uniform positive tail constant, new divisor, field cutoff or Lean verification.')


if __name__=='__main__': print(json.dumps(main(),indent=2))
