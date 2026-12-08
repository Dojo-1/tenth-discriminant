# Phase 408 — exact selection and uniform source-to-field candidate

Research continuation from Phase407 d9d7f3d55ffd9a869ae289f82373e5c42dd7d101. Work mode off. Threshold frozen at 256^4. All new Lean code is candidate source, NOT compiled in this round. No classification shortcut. Main unchanged.

## Selection arithmetic
Let C be the folded point count, n=R*S, B=C*p^a, n=B*q+r, 0<=r<B. The complete derivative range J has n<=C*J. From the injection threshold dual at lambda=q, the deficit is C times sum_{j<J} max(q-floor(j/p^a),0). Terms beyond j=q*p^a vanish, and twice the deficit is B*q*(q+1). The minimum cost is floorSum(n,B)=B*q*(q-1)/2+q*r. The same ordered prefix realizes all five minima. The exact rounding identity 2*B*I=n^2-B*n+r*(B-r) proves n^2<=2*B*I+B*n. Summing a=2..6 and dividing by R^2*S yields (2*I_p)/scale >= (S/C)*sum p^-a -5/R. This replaces the earlier 11e-8 error by 1/200000000 at R>=10^9, once the new uniform capacity C<=52*S is verified.

## Uniform geometry and source budget
The new radius is ceil((81/200)*D^(3/4)); R=floor(D/4), S=J=floor(R/25). At t=D^(1/4)>=256, the old cell half-diagonal error <= (977/500000)*t^3. Hence |Q|/D >= (157/50)*(201523/500000)^2 > .51. The original interpolation and Gram positivity criterion applies. The padded upper count is at most .519D via pi<=22/7 and the radius upper .405001*t^3. Thus C<=52*S and R>=10^9. The original analytic upper is rederived at this radius from the generic normalized Hadamard bound plus the existing tight radial saving: U<=.8 log D-1.06958. The existing row lower is rederived from the generic aspect-ratio/prime-mass theorem at the same domain, NOT imported with a 288/301-domain premise.

A single replacement product, proved from the original source joint local divisors, contains the old row budget and new binary plus twelve odd column budgets exactly once. Its logarithm is the sum of those contributions. The normalized column gain exceeds .01386 using thirteen explicit rational log intervals. The final candidate field statement has only field/degree/class-number premises at its interface, but its proof chain is uncompiled. Do not equate absence of explicit extra premises in the target statement with a completed proof.

## Executed exact scalar controls
node research/phase408/scalar_audit.js
32832 exact integer rounding identities (B=1..64,n=0..512), all pass. Eight-term rational atanh series enclose all thirteen prime logs and log(1000000/405001). Sharper uniform column lower receipt .013867985289119896; previous .013864483658189894; gain .00000350163093. Using conservative log D>=32*.693147 (instead of the prior independently rounded log256), exact combined scalar gap .00037838117711989385. The deliberately rounded column floor .01386 retains positive scalar gap .000370395888. Numbers are decimal presentations of exact rational comparisons. No production matrix assembled.

## Source and verification gates
Modules: Phase408ExactSelection, Phase408Guards256, Phase408Geometry256, Phase408DirectUpper256, Phase408RowLower256, Phase408JointSelectionLog, Phase408UniformColumnGain, Phase408Field256Candidate. All imported by the audited library root. Exact theorem target Threshold256.totallyComplex_degree_two_classNumber_one_discriminant_bound_256. This is a first integrated candidate, not an accepted result. Compiler diagnostics, actual proof repair, root import/source audits, standard axiom checks, negative controls and independent review remain mandatory. At latest inspection PR #308 (Phase406) had 27/28 workflows successful, root run 47677708116 still building. Do not credit those workflows to Phase407/408. Skip-CI commits on existing isolated branch preserve the Phase406 exact head. No workflow or audit policy changes.

## Other research fibers
Keep the Phase404 genus/class-clock baseline and Phase406 failed shared-clock comparison (no analytic gain); preserve composite primitive-character, Epstein/Dedekind, Hecke/conductor/Smith, and real-zero exclusion as distinct open or prior-evidence lines. This round allocates compute to the exact determinant bridge. No new analytic or zero-exclusion theorem claimed.
