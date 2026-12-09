"""Directed scalar replay of Mira Cairn paper 22, (8.11)-(8.19).
Only the metric correction, conditional on the supplied slope/radial guards.
Uses decimal endpoints (Python Decimal ln/exp correctly rounded to nearest,
expanded by one ulp); all ordinary arithmetic rounds outward.
"""
from decimal import Decimal as D, Context, ROUND_FLOOR, ROUND_CEILING, ROUND_HALF_EVEN
from dataclasses import dataclass

P = 60
DOWN = Context(prec=P, rounding=ROUND_FLOOR)
UP = Context(prec=P, rounding=ROUND_CEILING)
NEAR = Context(prec=P, rounding=ROUND_HALF_EVEN)

@dataclass(frozen=True)
class I:
    lo: D
    hi: D
    def __post_init__(self):
        assert self.lo.is_finite() and self.hi.is_finite() and self.lo <= self.hi
    @staticmethod
    def make(x):
        return x if isinstance(x,I) else I(D(x),D(x))
    def __add__(a,b):
        b=I.make(b); return I(DOWN.add(a.lo,b.lo),UP.add(a.hi,b.hi))
    __radd__=__add__
    def __neg__(a): return I(a.hi.copy_negate(),a.lo.copy_negate())
    def __sub__(a,b): return a+-I.make(b)
    def __rsub__(a,b): return I.make(b)+-a
    def __mul__(a,b):
        b=I.make(b); pairs=[(x,y) for x in (a.lo,a.hi) for y in (b.lo,b.hi)]
        return I(min(DOWN.multiply(x,y) for x,y in pairs),max(UP.multiply(x,y) for x,y in pairs))
    __rmul__=__mul__
    def __truediv__(a,b):
        b=I.make(b); assert b.lo>0 or b.hi<0
        return a*I(DOWN.divide(D(1),b.hi),UP.divide(D(1),b.lo))
    def __rtruediv__(a,b): return I.make(b)/a
    def ln(a):
        assert a.lo>0
        return I(NEAR.next_minus(NEAR.ln(a.lo)), NEAR.next_plus(NEAR.ln(a.hi)))
    def exp(a): return I(NEAR.next_minus(NEAR.exp(a.lo)),NEAR.next_plus(NEAR.exp(a.hi)))
    def sq(a):
        if a.lo>=0: return I(DOWN.multiply(a.lo,a.lo),UP.multiply(a.hi,a.hi))
        if a.hi<=0: return (-a).sq()
        return I(D(0),max(UP.multiply(a.lo,a.lo),UP.multiply(a.hi,a.hi)))
    def sqrt(a):
        assert a.lo>=0
        return I(NEAR.next_minus(NEAR.sqrt(a.lo)) if a.lo else D(0),NEAR.next_plus(NEAR.sqrt(a.hi)))
    def pow(a,b): return (a.ln()*b).exp()
    def show(a,places=12):
        q=D(1).scaleb(-places)
        return f'[{DOWN.quantize(a.lo,q)}, {UP.quantize(a.hi,q)}]'


def metric(K,S,J,n,L,eta):
    R=K*S; M=R*(S+1)//2
    assert 0<J<=R and n*J>=M and eta.lo>0
    a=I.make(27)/50; beta=I.make(-9)/10
    eps=I.make(J)/R; invR=I.make(1)/R; invS=I.make(1)/S
    u=beta.exp(); q0=(eta/(1+eta)).sq(); A=(1+eta).sq(); B=eta*(1+eta)
    assert (a*I.make(1).exp()).lo>1 and beta.hi<0 and q0.hi<u.lo
    guard=K*(-L).exp()+(-2*L-beta/K).exp()/a
    assert guard.hi<=1
    p=2-I.make(1)/K; r=I.make(3)/2-I.make(1)/K
    # Evaluate powers of u via beta directly; exact same analytic expression.
    delta=A*(-beta-1+u)-B*(-2*beta-4+4*(beta/2).exp())
    T=A*((u.sq()-q0.sq())/2+(beta/K).exp()*(1-(beta*p).exp())/p)-B*(I.make(2)/3*((I.make(3)/2*beta).exp()-q0*q0.sqrt())+(beta/K).exp()*(1-(beta*r).exp())/r)
    cdelta=eps/K-eps*(eps-invR)/(2*K)
    assert cdelta.lo>0
    def Dstar(d,t):
        h=I.make(S).ln()/R+d/K+a*t
        v=2*L+a.ln()-d/K
        return eps*h+eps.sq()*eps.ln()/2-3*eps.sq()/4+eps*(eps-invR)*v/2+eps/R*(2-eps.ln()+I.make(R+1).ln())
    # Dstar(1)-Dstar(q0), cancel all q-independent terms exactly.
    endpoint=cdelta*(-beta)+eps*a*((beta/K).exp()-q0)
    assert endpoint.lo>0
    row=-I.make(11)/12-a.ln()/2+9*a/R+beta/(2*K)*(1-invS.sq())+3*(1+invS)/(2*R)*(I.make(R+1).ln()+1)
    kappa=-I.make(S).ln()/R+(-2*L).exp()/a+2*(-L+beta/2).exp()
    full=3*I.make(n)/S*Dstar(delta,T)
    complement=3*I.make(n*J-M)/(R*S)*kappa
    radial=3*endpoint/S
    correction=row+full+radial+complement
    return dict(guard=guard,cdelta=cdelta,mean_delta=delta,mean_T=T,row=row,full=full,radial=radial,complement=complement,correction=correction)


def geometry(Dfield,K,S,n):
    R=K*S; M=R*(S+1)//2; W=I.make(R*R*S)/3
    # Standard rigorous pi enclosure; even 3.14159265358979..580 suffices.
    pi=I(D('3.14159265358979323846264338327950288'),D('3.14159265358979323846264338327950289'))
    b=(n*I.make(Dfield).sqrt()/(2*pi)).sqrt()
    debt=I.make(Dfield+4).sqrt()/4
    rho=b+debt
    sum_r=(K*K*S*(S+1)*(2*S+1)//6-K*S*(S+1)//2)//2
    sum_s=K*S*(S+1)*(S-1)//6
    degree=2*I.make(sum_r+sum_s)/W
    return dict(rho=rho, eta_required=debt/b, degree=degree,
                physical_log=(I.make(R)/rho).ln(), common=degree*rho.ln())


def residue_sum(J,N):
    # Sum_{0<=j<J}(j mod N); no loop over derivative orders.
    assert J>=0 and N>=1
    a,b=divmod(J,N)
    return a*N*(N-1)//2+b*(b-1)//2


def column_upper(K,S,J,n,weights):
    """For a supplied list (N,w_N>=0), sigma=sum w_N/N.
    h_j=sum w_N (j mod N)/N. Return 2*n*sum h_j/W,
    an upper bound for ANY selected column set (even nonprefix).
    It does not construct or certify the source's prime-power weights.
    """
    W=I.make((K*S)**2*S)/3
    result=I.make(0)
    for N,w in weights:
        w=I.make(w); assert N>=1 and w.lo>=0
        result+=w*residue_sum(J,N)/N
    return 2*n*result/W


def controls():
    # Interval arithmetic must enclose mixed signs and reject a zero divisor.
    a=I(D('-2'),D('3')); b=I(D('-4'),D('-1'))
    assert (a*b)==I(D('-12'),D('8'))
    assert a.sq()==I(D(0),D(9))
    try: I.make(1)/a
    except AssertionError: pass
    else: raise AssertionError('zero-containing divisor accepted')
    assert I.make(2).ln().lo < D('0.693147180559945309417232121458176568075500134360255254120680') < I.make(2).ln().hi
    # Independent quadrature sanity check (float, not a proof).
    import math
    K=17; eta=0.0001; beta=-0.9
    n=100000
    d=t=0.0
    for k in range(n):
        q=((math.sqrt((k+0.5)/n)+eta)/(1+eta))**2
        de=max(0,math.log(q)-beta)
        d+=de; t+=q*math.exp(-de/K)
    x=metric(17,917647058,1996799998,3594221600,I.make('5.3435'),I.make('0.0001'))
    assert abs(float(x['mean_delta'].lo)-d/n)<2e-8
    assert abs(float(x['mean_T'].lo)-t/n)<2e-8
    for J in range(40):
        for N in range(1,30):
            assert residue_sum(J,N)==sum(j%N for j in range(J))
    # Nonprefix selection: normalized whole-inventory residual is an upper
    # bound because every column cost is nonnegative, even with repeated nodes.
    from itertools import combinations
    from fractions import Fraction
    K,S,J,n=2,2,3,2
    weights=[(2,I.make(2)),(3,I.make(3))]
    h=[Fraction(2*(j%2),2)+Fraction(3*(j%3),3) for j in range(J)]*n
    upper=column_upper(K,S,J,n,weights)
    W=Fraction((K*S)**2*S,3)
    assert Fraction(upper.lo)<=2*sum(h)/W<=Fraction(upper.hi)
    assert all(2*sum(h[j] for j in ids)/W<=Fraction(upper.hi)
               for ids in combinations(range(n*J),4))
    # Falsify an invalid slope input instead of silently evaluating it.
    try: metric(17,917647058,1996799998,3594221600,I.make('1'),I.make('0.0001'))
    except AssertionError: pass
    else: raise AssertionError('invalid monotonicity guard accepted')


def main():
    controls()
    K,S,J=17,917647058,1996799998
    L=I(D('5.343'),D('5.344')); eta=I.make('0.0001')
    reference=geometry(331,K,S,3594221600)
    for n in (3594221600,3668436000):
        g=geometry(331,K,S,n)
        # Hold the implied source slope fixed while changing n.
        Ln=L if n==3594221600 else L+g['physical_log']-reference['physical_log']
        print('n=',n,'slope-matched L interval=',Ln.show(9))
        assert g['eta_required'].hi<=eta.lo
        assert (2*g['rho']).hi<800000
        x=metric(K,S,J,n,Ln,eta)
        for k,v in g.items(): print(k,v.show())
        for k,v in x.items(): print(k,v.show())
        print('common plus correction (before column debts)',(g['common']+x['correction']).show())
        print('implied slope interval, not independently certified',(g['physical_log']-Ln).show())
        if n==3594221600:
            first=g['common']+x['correction']
        else:
            saving=g['common']+x['correction']-first
            assert saving.lo>D('0.030') and saving.hi<D('0.032')
            print('higher-window metric saving',saving.show())
    print('PASS: directed scalar metric and controls; slope/radial theorem imported')

if __name__=='__main__': main()
