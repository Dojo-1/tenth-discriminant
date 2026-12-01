# Phase393 — direct thin-radius 288^4 research candidate

**2026-12-01 · Research-only · Lean source authored, NOT compiled.**
Parent: exact Phase364 research head c86f31b24296d36ad921079690702238daf21530 (#275). Independent source-to-field review #50 remains open. Public main's determinant-route 322^4 theorem and the separate existing class-number classification are not replaced.

## Result and provenance

The [pre-registration](PRE_REGISTRATION.md) freezes the original source and the expected 288/287 scalar separation before source authoring. Four new Lean modules rederive the guards, arithmetic lower, geometric upper and actual NumberField.discr transport on D>=288^4. All are reachable from the unchanged root audit; no allowlist or workflow exemption. The original source is Q=ellipsePairs D (thinRadius D), R=floor(D/4), S=J=floor(R/25), ordinary Z derivatives with W held fixed, both original integer channels and original trace metric. The new field declaration is `TenthDiscriminant.Threshold288.totallyComplex_degree_two_classNumber_one_discriminant_bound_288`, not a theorem inferred from classification or from the 301-domain inequality. No new prime valuation from Phase392 is used.

### 1. Arithmetic, same Phase331 prime budget

Use the existing generic rawPrimeMassLower_aspect_ratio theorem for K=25.0001. Actual R<=25S+24 and S>=500000 imply R<=K*S. For R>=10^8, D<=4R+3 and 0<D, log(D/(4R))<=D/(4R)-1<=1/1000000. The rational log2 enclosure .693147<=log2<=.693148 implies log R>=log D-1.3863; R<=D/4 and the older log2>=.6931 yield log R<=log D-1.3862.

The generic raw constant is 3.294+.0448*K+.999997*1.3863=58003003211/10000000000<=5.8004. The already checked generic +.0901 recovery yields recovered lower .999997 log D-5.7103. The old joint Phase331 source exponent and all normalization terms are reused without extra factors:

\[
L(D)=.999997\log D-5.7103+\tfrac14\log 2+
\tfrac{4659}{625000}-\tfrac{16895455}{625000D}
+\tfrac{6931}{1000000}-\tfrac2R
+\tfrac{873747}{250000000}-\tfrac{40}R .
\]

### 2. Direct original thin analytic estimate

For t=D^(1/4)>=288, thin radius r=ceil(.44*t^3)<=.440001*t^3 (since 1<=t^3/10^6); log r<=.75 log D-.8209 by the checked positive-log enclosure for 1000000/440001 and reciprocal identity. The floor R>=70t^3 follows from D<=4R+3 and t>=288. Then log D=4log t<=4t<=R/10^6.

The existing ellipse padded count expression at **thin radius itself** is pi*r^2/t^2+2r+2Y+1 with Y=floor(r/t^2). Using r<=.6t^3 and pi<4, its ratio to D is <=1.44+1.2/t+1.2/t^3+1/t^4<4. Set n=4D only as cardinality majorant; it is not the number of source points or a new Gram. The 14^4 positivity and interpolation theorem covers this domain. The count logarithm is <=3/10^8+2/10^6<=3/10^6 after normalization. Since 2(S-1)/R<=.08 and r/R<=.0063, the endpoint error is <=.08(.0063+.000001)<=.00051.

Use exactly the existing normalized Ender-B formula (the upperB_normalized theorem). With x=S/R<=.04,
\[
B/(R^2 S) \le .75\log D-.8209 +x(1.25\log D-3.9515)+.000513.
\]
The coefficient of x is positive in this domain. Thus B/(R^2 S)<=.8logD-.978447<=.8logD-.9784. Apply the existing generic normalized_integer_upper_tight to this SAME thin Q, with subtraction .0115, giving U(D)=.8logD-.9899. No application of a 301-domain upper bound below its hypothesis, no separate padded-radius saving and no double credit for the tight radial term.

### 3. Exact scalar budget and hostile boundary

Using log288>=5.6629, log2>=.6931, and old rounding debts bounded above by 1/100000 and 1/1000000, the lower gap is
\[
L(D)-U(D)\ge 2491083/2500000000 >0.
\]
The same selected envelopes FAIL to separate at 287^4: log287<=5.6595, log2<=.6932, ignoring the nonnegative rounding debts gives gap <= -843763/500000000<0. This does not rule out a better derivation at 287. The encoded actual-field return still needs all four new Lean modules to compile and pass full-root/source/transitive axiom/negative controls and independent review.

## Executed independent BigInt controls

Run `node research/phase393/exact_controls.js`. The same algorithm was executed during the research session before commit e7f21912ea135cc92daeaae6ffb7a2a9853500b7.

- Four independent rational odd-power log enclosures: PASS (288,287,2,1000000/440001).
- Exact arithmetic and analytic envelope constants, 288 scalar margin, and 287 negative scalar control: PASS.
- Seven exact integer-slice source tests: PASS, spanning D=288^4 through D=1000^4+3. At D=288^4=6,879,707,136, R=1,719,926,784, S=68,797,071, thin radius=10,510,664, |Q|=4,184,157,889, and interpolation margin=675,507,253. These are geometric controls, not class-number-one examples or a computed production determinant.

## Formal and integration status

- P-paper relative to previously encoded generic source theorems: numerical derivations above; M/exact finite controls recorded.
- H: exact-head Lean compilation of all new source declarations and independent field/source reconstruction. No new root build or fresh CI result in this round; skip-ci commits used. Candidate kept on a separate research branch.
- R: extrapolating the previous affine envelopes to 287; interpreting a tighter scalar comparison as a verified field theorem before checking the source proof.
- Other lines: Phase392 column weights, Phase389 cubic and higher Smith interfaces, Phase390 chart audit, E30/E41, analytic Dirichlet bridge, Masullo/Hecke/Conductor/Ihara, and provenance governance retain their earlier scopes and gates. This direct analytic route is complementary; do not promote those lines on the strength of the new endpoint candidate. No merges or pruning of those lines in this round.

## Reproduction gate

On a host with available CI credits and the existing pinned Lean/Mathlib toolchain, run `lake build TenthDiscriminant.Phase393Field288Candidate`, `lake build TenthDiscriminant`, then the existing `python3 audit.py` and `python3 negative_controls.py` from lean/. Print axioms for the exact upper, lower, 287 falsifier and actual field theorem. Do not repair by adding axioms, changing source, bypassing audit or using classification. Formal promotion requires the actual receipts.
