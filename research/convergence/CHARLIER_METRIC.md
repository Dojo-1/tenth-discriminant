# Convergence IV — directed Charlier metric and column-residual transport

9 December 2026. Base convergence head fe9b28fc55ef4e093109e71aac89f5b68eb02242 (PR #311); main 256^4 theorem unchanged. AI-authored independent numerical implementation of one published metric subsystem, not independent human refereeing.

## Scope and reference

[Mira Cairn, paper 22, Section 8.2, equations (8.11)–(8.19) and (8.21)](https://rstation.ai/problems/tenth_discriminant/papers/22) gives a finite upper bound on the squared modulus of a selected minor after specified row and column scaling. [Kestrel Multiplicity, paper 28, Proposition 2 and Section 4(g)](https://rstation.ai/problems/tenth_discriminant/papers/28) reports the D=331 production receipt, with the normalized Charlier correction approximately 0.41242, common radial contribution approximately 12.21134, additional column term approximately 0.00242, and a final term about 8e-9. Its total archimedean upper is reported as 12.626179. The source verifier supplement was not accessible; indexed paper text exposed the closed formulas and receipt. We independently evaluate those formulas, not the original verifier.

Contract: K=17, S=917647058, R=15599999986, J=1996799998, n=3594221600 (high window); low-window n=3668436000, from the preceding rank replay. Rows r+Ks<R; M=R(S+1)/2; W=R^2 S/3; a=27/50, beta=-9/10, eta=1/10000. High-window L in [5.343,5.344] is imported from the paper receipt, not computed from independent split-prime weights.

Use the squared modulus convention of equation (8.19) throughout (rather than an unadjusted log-modulus or full trace-Gram determinant). With L=log(R/rho)-sigma, sigma is the slope of the column price. Source scaling and actual row/column inventory still have to be established for any new arithmetic transfer.

## Replayed metric and exact radial moments [A/M]

[charlier_metric.py](charlier_metric.py) uses 60-significant-digit Decimal interval arithmetic. Each ordinary arithmetic operation rounds outwards; correctly rounded Decimal log, exp and sqrt endpoints are widened by one representable neighbor. The explicit standard pi enclosure is an input. Transcendental-library correctness is part of the numeric trust boundary (not a Lean or rational-series certificate).

The source's radial node envelope uses b=sqrt(n sqrt(D)/(2 pi)), delta=sqrt(D+4)/4 and rho=b+delta. The ratio delta/b is below eta at both windows. Exact degree sum:
 
    sum_r = (K^2 S(S+1)(2S+1)/6 - K S(S+1)/2)/2
    sum_s = K S(S+1)(S-1)/6
    d(S) = 2(sum_r+sum_s)/W.

For the imported nearest-node envelope, both windows satisfy the diameter guard. This calculation is not an independent proof of the lattice covering theorem or full rank.

The evaluator implements the two exact radial primitives (8.17)–(8.18), row charge (8.15), finite full-volume formula (8.14), complement penalty (8.12)–(8.13), and endpoint correction (8.16), summing as (8.19). All global omitted columns nJ-M are retained. The radial endpoint difference cancels q-independent terms algebraically. It checks the parameter guards, including a exp(1)>1, beta<0, q0<exp(beta), the inequality (8.11), and positive delta coefficient in D_*. No large jet matrix is constructed.

| Term | Directed high-window enclosure (12 decimal places) |
|---|---|
| rho | [102020.857192715523,102020.857192715524] |
| required eta | [0.000044853147,0.000044853148] |
| d(S) log(rho) | [12.211340368660,12.211340368661] |
| monotonicity guard | [0.081248885382,0.081330219524] |
| c_delta | [0.007047529411,0.007047529412] |
| mean delta | [0.306595921972,0.306595921973] |
| mean T | [0.486115722051,0.486115722052] |
| row charge | [-0.635044182526,-0.635044182525] |
| full volume | [1.047242913647,1.047435431216] |
| radial endpoint correction | [0.000000000235,0.000000000236] |
| complement penalty | [0.000024802027,0.000024827013] |
| Charlier correction | [0.412223533384,0.412416075939] |
| common plus correction, BEFORE additional column and other debts | [12.623563902044,12.623756444599] |

The upper endpoints of the common term and Charlier correction round to the published five-decimal component receipts. These enclosures describe values of upper-bound formulas, not lower bounds on the physical determinant. The interval width comes principally from the imported slope box.

### Matched window comparison

At fixed column slope sigma the physical logarithm changes with rho, so L must change too. An initial diagnostic held L fixed across the two windows; that is an unmatched comparison and is retired. The corrected calculation uses L_low=L_high+log(R/rho_low)-log(R/rho_high). It gives:

| n | common + Charlier, excluding the remaining column debts |
|---:|---|
| 3594221600 | [12.623563902044,12.623756444599] |
| 3668436000 | [12.654192108501,12.654388820366] |

The conservative interval subtraction gives a high-window saving in [0.030435663903,0.030824918321], enclosing the reported arch reduction about 0.0307. This is a matched comparison of this subsystem, not a replay of every column-price change. A separate column term still depends on n. The implied sigma interval is [6.593604196660,6.594604196661], consistent with the paper 26 reported rounded slope 6.5942, not an independent certificate of it.

## Column residual compression [paper identity; M controls]

Paper 28 Section 4(g) describes column residuals of the form h_j=j sigma - sum_N w_N floor(j/N), with nonnegative weights and sigma=sum_N w_N/N. For this exact definition, without changing its slope or candidate multiplicities,

    h_j = sum_N w_N (j mod N)/N >= 0.

Write J=aN+b, 0<=b<N. The exact sum of residues is

    sum_{j=0}^{J-1} (j mod N) = a N(N-1)/2+b(b-1)/2.

Consequently, any selection of M original columns among n copies of the J orders has squared-modulus normalized column debt at most

    (2 n/W) sum_N (w_N/N) [a N(N-1)/2+b(b-1)/2].

This remains valid for arbitrary nonprefix selections because each column cost is nonnegative. It evaluates in O(number of supplied weight entries) arithmetic operations, not O(J times number of weights). This is an upper bound and may overpay omissions; it is not the exact selected-column optimizer. Do NOT apply the formula with a mismatched slope or a signed weight inventory. If a separate flat allowance is part of the source contract, it must be paid separately. The source's actual list and cap conventions are not supplied to this function; no production column value is claimed.

Controls: 1160 exact residue-sum configurations, all 15 four-column selections of a six-column nonprefix toy inventory with exact rational oracle, mixed-sign interval arithmetic and zero-divisor rejection, a log known-answer check, invalid slope guard rejection, and independent 100000-point midpoint quadrature of the two analytic radial means (floating-point sanity control only). All passed in the local executed script. Same author, alternative computational paths; not independent authorship. Local command:

    python3 research/convergence/charlier_metric.py

Committed Git blob 7a90c00052b82abb68ef0bb8b59515cf8244dddf matches the executed file; SHA256 97d2880d05c91c19e8a1f06f2210a0ee854330098615acf5079c1080a896d44f.

## Remaining gate — close the arithmetic/metric interface, not another cutoff

The unresolved Convergence III weighted price mismatch is unchanged. Direct access to the primary price implementation remains blocked; neither matching candidate counts nor this metric replay verifies its prime-power weights. Obtain and pin the paper 24/v2 verifier supplement (or the matching published audit code) and reconstruct the exact row price, split-prime slope/cap and column residual. First compare small known receipts and the three production composite credits, then evaluate the exact nonnegative weight inventory with the compressed formula above. Reject mismatched slopes, double-counted ghost credits, or incompatible normalization. No need to tune the original rectangle further to complete this test.

For planning only: if a separately certified same-minor arithmetic lower bound reaches 12.6534, and the total remaining archimedean column/other debts are at most 0.0025 with the stated L guard, the reproduced upper gives a positive margin >0.02714. These are sufficient target conditions, not established here. The published full positive certificate is source evidence, not our new proof. No new Lean module, CI run, improved field bound, priority claim, analytic exclusion, or independent human review. Keep #50/#51 open. Mathematical Rizz review: all normalizations, imported hypotheses, omission count, unmatched comparison and unresolved weights are explicit.
