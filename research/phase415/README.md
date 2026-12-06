# Phase 415 — primitive heat remainder and sparse prime-window witnesses

Parent Phase414 c4df7f8b2a659be74ddb5d7b0352ca0b84525090. Separate research branch, no Work mode, no new analytic CI or change to determinant PR #309. Frozen target 256^4. The existing Phase269 finite sieve already covers the bounded interval through 322^4; do not present another bounded sieve in that interval as a new theorem.

## Classical arithmetic and exact normalization

For an imaginary quadratic maximal order of fundamental discriminant -d, d>4, let a(n) count integral ideals of norm n and b(n) count primitive integral ideals (not divisible by a rational integer >1). Each nonzero integral ideal factors uniquely as (k) times a primitive ideal, by prime ideal valuations. Its norm is k^2 times the primitive norm. Consequently a(n)=sum_{k^2|n}b(n/k^2), and b(n)=sum_{k^2|n}mu(k)a(n/k^2). At 0<q<1, B(q)=sum b(n)q^n=sum_{k>=1}mu(k)H(q^(k^2)); absolute convergence follows from the divisor coefficient bound. For Re(s)>1 the Dirichlet series of b is zeta_K(s)/zeta(2s). Prime local factors are 1 for inert p; 1+p^-s for ramified p; (1+p^-s)/(1-p^-s) for split p. Inert prime factors are removed exactly, not numerically suppressed. On the lattice side, primitive vectors in a Z-basis of each ideal representative correspond to primitive integral ideals in the associated inverse class; changing basis unimodularly preserves primitive content. For d>4, divide vector counts by the two units. No new primitive character or ideal/form theorem formalized here.

Under h=1 all p< m=ceil(d/4) are inert by the existing small-norm principal-generator obstruction (rational generator square norm, nonrational generator norm at least d/4). A primitive ideal norm has no inert prime divisor. Thus if 1<n<m^2 and b(n)>0, n must be prime: a composite n has a prime divisor <=sqrt(n)<m. In odd chart d=3 mod 4, m=(d+1)/4, Q(a,b)=a^2+ab+m*b^2, so gcd(a,b)=1 and 1<Q<m^2 force prime Q under h=1. This is a classical prime-form criterion, related to the quadratic prime-run phenomenon; no novelty claim. Strict upper boundary essential: Q(m-1,1)=m^2 with primitive coordinates, for m>1. Nonprimitive negative control (2,0) gives composite norm 4 and must be excluded from this test.

The moving remainder is B_prim,m(q)=q^-m*(B(q)-1)=sum_{j>=0} b(m+j)q^j under h=1. The equality is understood after exact cancellation; never form the difference of independently rounded sums. It has no composite coefficients in [m,m^2). More generally if H-square-ray is normalized using m, the Lambert difference is sum_{n>=m}(chi_D(n)-lambda(n))*q^(n-m)/(1-q^n), where lambda is Liouville and 1*lambda=1_square. This follows from full coefficient agreement below m and ordinary Mobius inversion. The primitive remainder has stronger local multiplicativity and positivity for norm support. These are symbolic observables, not new analytic real-zero exclusion.

## Sparse certificate and actual return

A strong Miller-Rabin failure at base 2 certifies composite Q without factoring it (passing never certifies primality in this instrument). Under the class-one hypothesis it therefore certifies an inertness contradiction. To return to the exact original odd-prime condition, take a prime divisor p<=sqrt(Q)<m; on d=3 mod8, Q is odd for primitive coordinates, so p odd. Completing the square gives (2a+b)^2+d*b^2=4Q. If b=0 modulo p, then a=0 modulo p, violating primitivity. Hence ((2a+b)/b)^2=-d modulo p. This is precisely the forbidden root in ClassNumberInertBridge.smallPrime_nonsquare_of_classNumber_one, not a second independent arithmetic credit. The prime-window argument is a sparse method to discover a witness; it does not circumvent the inertness premise. Need formalize composite divisor, primitivity and mod-p transport to that existing actual-field Lean theorem, including separately verified p=2 gate, before claiming a new Lean theorem.

## Pre-registered experiment and exact bounded controls [M]

Classical baseline: same fixed inert-prime CRT prefix, extend by eight next rational prime nonsquare checks. Compare eight fixed principal norm probes Q(a,1), a=0..7, and eight moving primitive norm probes b=2j+1, a=floor(sqrt(m))*(j+1) incremented until gcd(a,b)=1, j=0..7, with exact norm guard Q<m^2. Both stop at first strong base-2 MR failure. Primary certificate does not factor Q. Kill incremental witness claim if all norm rejections are covered by baseline. Kill moving-coordinate advantage claim if fixed and moving probes catch the same candidates. This is matched maximum probe count, NOT matched computational cost: modular exponentiation is much more expensive than small-prime residues.

Independent coefficient validation on all 303 actual fundamental discriminants 5<=d<=1000, 2939 reduced forms, n<=256. Complete integral form enumeration, coordinate gcd for primitive vector support, compared to prime Euler counts and both square-Mobius transforms. All 77568 checks each for total, primitive, inversion and reconstruction pass (310272 checks). For seven actual one-class fields, 2119 prime-window coefficients checked, 373 primitive ideal occurrences in the strict window; six odd strict-boundary controls, five rational-multiple controls. Form count only in finite validation; not a uniform classification argument.

Large tests: seed 41520261206, 256 distinct CRT candidates per band, d=3 mod8; prime-screened by strong MR bases 2,3,5,7,11, not certified fundamental discriminants or prime inputs. Each is a candidate tested by a necessary condition under the actual-field hypotheses; no claim that these are actual fields. Samples:
- d in [2^34,2^35), initial primes <=13: baseline rejects 255, fixed and moving norm both reject 256. Baseline 547 probes; fixed 341 probes/16131 modular multiplications; moving 337 probes/16863 multiplications.
- d in [2^44,2^45), initial primes <=29: baseline 254, fixed/moving 256. Baseline 518 probes; fixed 323/20228; moving 325/21077.
- d in [2^60,2^61), initial primes <=41: all methods reject 256. Baseline 531 probes; fixed 311/26781; moving 303/26869.
3900 CRT generation attempts; all 768 sample inputs distinct, checked explicitly in rerun. Three incremental witnessed rejections, no moving-coordinate incremental gain; retain negative matched comparison. 2047=23*89 is an explicit strong base-2 pseudoprime control, preventing a passing test from being called proof of primality. No equal-time/runtime superiority claim. No exhaustive coverage or uniform bound.

Recovered exact prime divisors for the three incremental cases (separate bounded trial-division audit, not charged to primary search):
d=22677634387, (a,b)=(0,1), Q=5669408597=241*23524517, root 1 mod241;
d=33128049321907, (a,b)=(0,1), Q=8282012330477=50047*165484691, root 1 mod50047;
d=20971891055707, (a,b)=(1,1), Q=5242972763929=237547*22071307, root 3 mod237547.
Each p is prime, p<m, and completed-square relation checked. All would also be rejected by an extended exact prime sieve that reached p. The gain is over the limited eight-prime extension, not over all arithmetic-only methods or the earlier formal bound.

Source primitive_remainder.js and primitive_receipt.json at d5ecf6d3f38a97e5598c6107141b9b0e3778a22a. Executed initial and distinctness-guard reruns, then recovered witness rerun; same counts. No independent human review or fresh Lean proof.

## Next moving frame

The correct follow-up is to compare norm-probe selection to cost-matched adaptive residue sieves, and to formalize the small-prime extraction bridge. In the analytic fibre, only the primitive occupation field's new constraints survive, not raw numerical rescaling. For h>1, individual class primitive rays still transport under unimodular changes; local Hecke factors and class character weights can be compared on the same square-free-content removal. Maintain distinction between actual residue signs, primitive support, heat/Mellin measures and their dual certificates. Reopen moving-frame advantage only with a new cost-matched discriminator, not a coordinate change alone. The phase413 non-field countermodel and Phase414 bounded coupled-clock gains/production barrier remain. General real-zero exclusion open; no new threshold claimed.

Determinant PR #309 head a1399995a8825530bddc00b169adfc97edd7edda remains unchanged. At last inspected point 27/28 passed and integrated Lean run 47701836473 still building exact statements. No new proof receipt or downstream promotion. Independent review #50 outstanding.

Reproduce: node research/phase415/primitive_remainder.js
