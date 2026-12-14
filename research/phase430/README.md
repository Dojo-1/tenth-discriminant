# Phase 430 — fixed-strip class-number inequality

14 December 2026: reconstruct and persist the 8 December Phase 430 calculation. Parent Phase429 at 4d7b39361d9166ae13d25d041b97d826d98396e4. Scope: paper-level consequence of classical theta, gamma, zeta and class-number identities; an explicit real-zero premise; exact scalar certificates. Not a new Lean theorem, independent human review, zero-exclusion proof, or novelty claim.

## Protocol
Freeze s=7/8, Y=sqrt(d)/2>=12, d=|disc(K)| for an imaginary quadratic field, h=h(K), and the identical principal-class rational rays from Phase429. Retain the -1/2 term in the short-interval Poisson transformation, bound its positive residual before using it, and obtain an explicit polynomial in t=Y^(1/8). Test the same H grid {1,2,3,5,10,20,50,100}; require exact lower margin >0 at each first excluded integer and exact upper margin <=0 at its predecessor. Fail on any incorrectly directed constant, root bracket, or monotonicity check. The guard is sufficient, not optimal; the previous failed integer is not a field counterexample. No CI or Lean changes. This protocol restates the earlier calculation; the endpoints were known before this reproduction.

## Derivation
For d>4 the unit factor is 2. Retain the principal rays +/-m in the two-sided theta identity in Phase429/THEOREM.md. Write v for the integration variable, x=pi/Y, delta=1-s, S(v)=sum_{m>=1} exp(-x*m^2*v). The nonnegative retained contribution is
    I=int_1^infty S(v)*(v^(s-1)+v^(-s)) dv.
Using the full one-dimensional Poisson identity on 0<v<=1 gives exactly
    int_0^1 S(v)*v^(s-1) dv
      = sqrt(Y)/(2*(s-1/2)) - 1/(2*s) + E,
    E=sqrt(Y)*sum_{m>=1} int_0^1 exp(-pi*Y*m^2/v)*v^(s-3/2) dv >= 0.
Since exp(-u)<=24/u^4 for u>0, Tonelli gives
    E <= 24*zeta(8)/(pi^4*Y^(7/2)*(s+7/2))
      < (48*8)/(81*5184*35) = 2/76545 < 1/10000
at s=7/8, Y>=12; use zeta(8)<2, pi>3, Y^(7/2)>=12^3*3=5184. No exponential residual has been discarded with the wrong sign.
For the complementary integral on 1<=v<=Y, keep the nonnegative Poisson main term (sqrt(Y/v)-1)/2. Subtract the short integral from the full gamma integral and add this complementary lower estimate:
    I >= Gamma(s)*(Y/pi)^s*zeta(2*s)
      -Y^delta/(2*(s-1/2)) -(Y^delta-1)/(2*delta)
      +1/(2*s)-E.
Consequently
    Gamma(s)*(Y/pi)^s*zeta_K(s) >= I-h/(2*s*delta).
Use zeta_K(s)=zeta(s)L(s,chi_{-d}), zeta(s)<0 on (0,1).
If L(7/8,chi_{-d})>=0, the left side is nonpositive, so h>=2*s*delta*I. A sufficient premise is that there is no real zero on (7/8,1): continuity and L(1)>0 give nonnegativity at the endpoint, even if it is itself a zero. This condition is NOT proved here.

## Exact constants
Euler gamma >= H_1000-log(1001)>576/1000 follows from the decreasing upper/increasing lower harmonic-log enclosures and exp(6909/1000)>1001. The classical series log Gamma(1-u)=gamma*u+sum_{k>=2}zeta(k)*u^k/k for 0<u<1, with u=1/8, yields a lower sum from k=2..5. Use zeta(2)>16449/10000, zeta(3)>6/5, zeta(4)>108/100, zeta(5)>1. Positive Taylor terms certify Gamma(7/8)>10894/10000. Directed fourth roots, a 256-term sum and the integral from 257 to infinity certify zeta(7/4)>1962/1000. From pi<22/7, (7/22)^7>(3671/10000)^8 proves pi^(-7/8)>3671/10000. Their product is >3923/5000. The rational pi bounds are classical external facts; the remaining comparisons are executable BigInt arithmetic.

With t=Y^(1/8)=(d/4)^(1/16), we obtain
    h >= P(t) = (7/32)*[(3923/5000)*t^7 - (16/3)*t + 32/7 - 1/10000].
Since 7*(3923/5000)>16/3, P is strictly increasing for t>=1. At all d>=576, strict positivity of P(t)-H excludes h<=H subject to the above L-sign premise. Equivalently, if h<=H and d reaches the certified threshold, L(7/8)<0 and there is a real zero in (7/8,1). This is zero forcing, not exclusion.

## Exact results
| H | Conditional upper d |
|---:|---:|
| 1 | 663 |
| 2 | 2235 |
| 3 | 4800 |
| 5 | 13165 |
| 10 | 55256 |
| 20 | 244873 |
| 50 | 1848761 |
| 100 | 8744143 |

Reproduce: node research/phase430/fixed_strip.mjs
The function body was executed in JS code mode during this round and its identical body exported with a Node invocation. No separate Node shell or Lean build is claimed. Receipt includes directed exact predecessor and threshold margins. A decimal rendering is not a proof. The result uses no determinant ceiling, so applies to all class numbers in the stated sign regime, not just h=1. No assertion that this is a novel or best known analytic inequality.
