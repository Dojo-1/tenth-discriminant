# Phase 406 — binary ordinary-jet layer and genus-bucket ray clocks

Research only. Base Phase405 365cf8001f2a32500123c18e9f218ee548d58d02. No classification shortcut. No Work. New integrated Lean CI and independent semantic review are pending.

## Determinant source and binary factor

The actual Phase331 bidirectional row polynomial is Z^(r-4k)(Z^4-Z^2)^k W^(s-4l)(W^4-W^2)^l, with k=floor(r/4), l=floor(s/4), W fixed during ordinary Z differentiation. The constant term of (F(z+T)/2), F(Z)=Z^4-Z^2, is integral by the existing binary null value lemma; its linear and cubic terms are integral and only the quadratic and quartic terms can have denominator 2. In the compact polynomial divided by 2^(k+l), a degree-j coefficient therefore has denominator dividing 2^floor(j/2). Multiplying by j! gives the integral column quotient with weight w2(j)=sum_{a>=2} floor(j/2^a). The proof is in the torsion-free integer quadratic order embedded in its rational scalar extension. No invertibility of a source coordinate is required. The normalized quotient inherits conjugation by uniqueness of division. Odd primes use Phase404's normalized Frobenius expansion with denominators only at degree p.

Use the same original Gram, folded by the Phase209 identity; real points contribute one channel, nonreal conjugate pairs two. Extract trace 2 once per row at p=2, with folded residual diagonal weights 1,2,2D. If n=RS, the candidate binary exponent is n+2*sum(rowweights)+2*I2. I2 is the minimum selection weight over injective selections of n retained columns. Use the existing Phase394 weighted Cauchy-Binet argument, NOT a product of two independently known 2-primary divisors. The same replacement rule applies to the twelve selected odd primes. New Lean source Phase406JointColumnReplacement encodes conditional binary extraction and prime-product assembly; it is not the yet-missing source quotient/fold/injection proof. Root import is intentionally audited.

## Uniform scalar target 256^4 (conditional)

Keep R=floor(D/4), S=J=floor(D/100), t=D^(1/4) and choose rho=ceil(.405*t^3). For t>=256, delta/t^3=(1+t^2)/(2*t^3)<.001954; pi>157/50. Thus |Q|/D>3.14*(.405-.001954)^2=.51008068528424>.51 >= (2R+S)/D. The same ellipse satisfies C=|Q|<.519D and S/C>1/52. R>=63.999*t^3 via D<=4R+3. rho/R<.00633, log(D)/R<=1e-6; the endpoint debt remains .00051 since .08*(.00633+.000001)<.00051. The generic tight original Gram upper (NOT the old radius-specific bound) has constant at least .96*.90386+.201883=1.0695886, hence U<=.8 log D-1.06958. The Phase393 row lower envelope must be rederived on this smaller domain, not transported as a 288-domain theorem.

For each prime p in {2,3,5,7,11,13,17,19,23,29,31,37,41}, use q_p=sum_{a=2}^6 p^-a. Sorting injective selected derivative slots by order gives I>=sum_{i=0}^{n-1}sum_{a=2}^6 floor(i/(C*p^a)) >= q_p*n*(n-1)/(2*C)-5*n. Hence 2I/(R^2*S)>=q_p*S/C-q_p/(R*C)-10/R >= q_p/52-11/1e8. The prime log lower enclosures multiply nonnegative factors. Exact rational lower margin +0.0003756795341898939 at 256^4=4294967296. Removing binary gain or fold, or evaluating the same conservative lower certificate at 255, yields negative margins. Negative lower margins do not prove impossibility of a stronger certificate.

## Multi-ray analytic negative result

For actual D=-d, d>4, 1/2<s<1, put x=2*pi/sqrt(d), c=x^s/(2 Gamma(s)). Distinct primitive ideals have disjoint rational-multiple rays, even within a single ideal class: equality mI=nJ determines the rational content, so m=n and I=J. For any selected class ray collection, the Mellin lower bound is the sum of full ray masses zeta(2s)*N(I)^(-s) minus c*[T^s/s+T^(s-1)/(1-s)+sqrt(pi/x)*sum N(I)^(-1/2)*T^(s-1/2)/(s-1/2)]. Derivative vanishes at T+b*sqrt(T)=1, where b=sqrt(pi/x)*sum N(I)^(-1/2); the unique global minimum has sqrt(T)=2/(sqrt(b^2+4)+b). This follows by the sign of the derivative, not a physical adiabatic claim.

For a genus bucket and upper m=floor(H/g) on its number of classes, use common T and add all known primitive rays in that genus, taking independent max(0, finite ray with M=1,4,16,64, full ray) at this T. Since base subtraction is positive, padding unknown classes to m only weakens the lower bound. Independently factorized nontrivial genus moments give the Phase402 cone on these bucket lower bounds. Take componentwise max with the Phase404 selected distinct-class baseline, never adding overlapping estimates. Classical ideal factorization, genus theory, Poisson/Mellin, Dedekind zeta factorization and composite primitive-character identification remain external mathematical dependencies.

Directed BigInt intervals at s=7/8, d<=1000, N<=64, 19 clocks T=2^-k for 0<=k<=18: 303 fields, 901 arithmetic contradictions, 1454 envelopes, 1450 valid independently checked against global eta times centered-periodic Dirichlet intervals, 1027 cone gains. Zero shared-clock improvements, zero new combined gains and zero positive envelopes. Keep Phase404's individual clocks as baseline. No real-zero exclusion, no general higher-class-number discriminant result. Reopen common-clock extension only with a new discriminator, e.g. anchor-sensitive robust allocation; no decorative lift.

## Reproduce

    node research/phase406/exact_scalar.js
    node research/phase406/binary_controls.js
    node research/phase406/multiray_controls.js

All three source algorithms were executed directly in Chat code mode. Exact integer binary controls: 36000 translation, 36000 quotient, 36000 conjugation checks; 38215 nonzero channels, 2725 attaining the weight. Two positive original-Gram controls D=7 and 20, rows 50 and 36, I2=50 and 16, actual binary valuations 450 and 259, proven finite lower exponents 250 and 116. No production-size determinant constructed. Scalar code additionally checks 3328 finite five-floor inequalities. Independent representations and acceptance intervals, not independent human authorship. Main untouched.

Next gates: prove the actual retained-column quotient and fold in Lean, derive injection bound from folded per-order cardinality, rebuild uniform smaller radius upper and row lower, exact source log and actual-field return. Keep character/analytic/Hecke/Smith and issue #50 review distinct. No promotion without fresh Lean and independent review.
