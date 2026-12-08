# Phase 396 — All-ideal-class Epstein sign envelopes

Research only, parent a0747dc52c1d620327392c78bbcac2b58260f5bf. No theorem promotion or new Lean check. Mainline 322^4, research 301^4, candidate 288^4, and independent review #50 remain separate.

Let -d be an actual negative fundamental discriminant, d>4, K its imaginary quadratic field, w=2, and Q=(a,b,c) one reduced primitive positive form for each ideal class. Classical ideal counting and absolute convergence give zeta_K(s)=sum_Q E_Q(s)/w=zeta(s)L(s,chi_-d), continued by the classical Poisson/Epstein formula. These are external mathematical inputs, not new Lean proofs.

Set y=sqrt(d)/a, v=y/2; reduced forms imply y>=sqrt(3). At s=1/2 the local contribution E_Q(s)/2 equals d^(-1/4) sqrt(y)[gamma+log(y/(8*pi))+B_Q], with B_Q=4 sum_{n,k>=1} cos(pi*b*n*k/a) K_0(pi*y*n*k). The global minimum of the weighted main term is -2 sqrt(8*pi) exp(-(gamma+2)/2). Since K_0(x)<=sqrt(pi/(2*x))exp(-x), sqrt(y)|B_Q|<= (4/sqrt(2))*r/(1-r)^2, r=exp(-pi*y)<1/200. Exact rational enclosures certify the local lower bound -(14/5)d^(-1/4).

At s=7/8 the expansion is a^(-s)[zeta(2s)+B(s-1/2,1/2)*v^(1-2s)*zeta(2s-1)+R_Q]. Here R_Q=4*pi^s/Gamma(s)*v^(1/2-s)*sum_{n,k>=1} n^(1/2-s)k^(s-1/2)cos(pi*b*n*k/a)K_(s-1/2)(2*pi*v*n*k). Set A=zeta(7/4), C=2^(3/4)B(3/8,1/2)|zeta(3/4)|. The weighted main term is A*z^7-C*z, z=y^(1/8), with global minimum -(6/7) C (C/(7*A))^(1/6). K_(3/8)<=K_(1/2); the remaining powers of n and k are <=1. Gamma(s)>1/2 by integrating on [0,1]. Consequently y^s|R_Q|<26*r/(1-r)^2. Exact rational enclosures certify the local lower bound -22*d^(-7/16).

Keep the stronger principal contribution a=1 and bound H-1 remaining classes. For d>=200 the principal r0=exp(-pi*sqrt(d))<10^-8. The principal lower at 1/2 uses gamma+log(sqrt(d)/(8*pi))-4*r0/(1-r0)^2. At 7/8 it uses A-C*d^(-3/8)-26*r0/(1-r0)^2. Subtract the respective H-1 local costs. Once the lower envelope is positive at the exact threshold it stays positive by monotonicity. A positive Dedekind value implies negative L(s0), since zeta(s0)<0. L(1)>0 follows from L(2)>=1/4, nonvanishing on [1,2], reality and continuity. Hence an interior real zero is forced. The zero-free interval is an external assumption for the conditional discriminant ceiling, not a result of these sign bounds.

## Reproduce

    python phase396.py
    python -m pip install mpmath==1.3.0
    python analytic_control.py
    python finite_control.py

Python 3.13.5. Exact rational/integer acceptance; displayed decimals are not interval claims. The numerical comparison uses 35 digits, product cutoff 16, not interval arithmetic. 2560 all-class coefficient checks on 20 fields, including units at d=3,4. 22 analytic comparisons, 58 local-envelope checks, maximum observed discrepancy 4.8148249e-35. Finite reduced-form control to 60421, 456 fields with 1<=h<=10; crosschecks for every one and 156 further sampled fundamental discriminants. Principal-only D=-23 hostile check. Both algorithms are AI-authored, not independent human validation.

Tao's challenge: https://terrytao.wordpress.com/2026/10/20/an-experimental-ai-math-challenge-using-tenth-discriminant-bounds-to-explore-arguments-ruling-out-siegel-zeroes/

Tao's polynomial sketch: https://terrytao.wordpress.com/2026/10/19/a-sketch-of-the-proof-of-non-existence-of-siegel-zeroes/

Platt/Trudgian arXiv:2610.29018 reports odd-character real-axis nonvanishing to 10^10, not global. Kimura arXiv:2610.21511 reports h<=2000 classification using an explicit zero gap 0.00058; Jaswal DOI 10.5281/zenodo.23251443 reports h<=3000 using a stronger input. These external results were not independently reproduced. Do not equate fixed zero-free intervals to c/log q. Do not claim priority, new unconditional classification, or proof of general zero exclusion. Mainline determinant route uses h=1; general adelic inert-prime estimate without that assumption remains separate.

Next: actual-field primitive-character conductor, reduced-ideal-class coefficient identity, endpoint positivity, source-level analytic envelopes, independent human review. No external comment posted.
