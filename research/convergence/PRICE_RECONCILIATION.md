# Convergence V — directed composite-price reconciliation (9 December 2026)

Status: numerical reproduction of a reconstructed component (M), with conditional mathematical interpretation (A/H). Main's checked 256^4 theorem is unchanged. No new discriminant exclusion or external source-code equivalence is asserted.

## Frozen production contract

D=331, P=13,000,000,000, m=(D+1)/4=83, K=17, S=917,647,058, R=15,599,999,986, J=1,996,799,998, n=3,594,221,600. Triangle Lambda={ (r,s): r,s>=0, r+Ks<R }, M=R(S+1)/2, W=R^2 S/3. Normalize squared-modulus (norm) logs by W, not by the full trace-Gram determinant.

Sources: [rStation paper 26](https://rstation.ai/problems/tenth_discriminant/papers/26) (price decomposition and slope cap); [paper 28](https://rstation.ai/problems/tenth_discriminant/papers/28) (production receipts and numerical audit intervals); [paper 22](https://rstation.ai/problems/tenth_discriminant/papers/22) (local Hasse and metric mechanisms). The full paper 24/v2 verifier supplement was not accessible. These implementations reconstruct a proposed weight model from published formulas and receipts; they do not execute the original verifier.

## Corrected composite model

Let F_r(t)=sum_Lambda floor(r/t), F_s(t)=sum_Lambda floor(s/t).
Let T=floor(M/n), b=M-nT. Here T=1,991,431,761, b=3,464,232,987.
B(t)=n sum_{0<=j<T} floor(j/t)+b floor(T/t).
For any M selected slots among n copies of J derivative orders, B(t) is a lower bound for the sum of floor(j/t), attained by taking the smallest orders. This follows by sorting the nondecreasing list with repetitions.

The reconstructed coefficient is
    E(t)=F_r(t)-sum_{ell>=0} F_s(t^(2ell+1))-1_{t>cap} B(t),
    cap=m^4-1=47,458,320.
Its price is 2 E(t) log(t)/W.

Rationale: at a split prime the falling factorial in the conjugate coordinate W has valuation at least v_p(s!) in each unramified factor, with no Z-derivative charge. Subtract the retained odd tower relative to the all-inert even tower. This argument needs the correct integral triangular row basis and compatible local scalings on the selected minor; its application to the complete published price ledger is not yet established. Above the cap the flat column term must be reversed. Under the hypothetical class-number-one UFD premise, primitive nonreal factors support the formal multiset accounting. This does not claim D=331 actually has class number one. Ramification is handled conservatively below.

The previous gross price diagnostic is superseded for the composite component, not erased. Reversing flat credit at all higher powers rather than only at t gave a different total (4.28806088538); that variant does not reproduce the reference. The full proposed model still has an unresolved split-loss discrepancy (below).

## Directed arithmetic implementation

[directed_price.cpp](directed_price.cpp) aggregates exact integer coefficients over each unordered formal multiset, using log(product)=sum log(factor). Repeated factors receive repeated coefficients. Nonramified relative orientation multiplicities are retained. The final ledger uses Boost cpp_int; 128-bit accumulators are checked where combined. Integer fixed point Q=2^56 and 24 atanh-series terms bound log(x), reducing x to [1,2). For z in [0,1/3], the remainder after these terms is bounded by 3 z^49. Integer endpoints round outward. No floating log enters the directed result (square-root seeds for counting are corrected by integer comparisons).

| factors | exact multiset count | directed normalized credit |
|---|---:|---|
| 2 | 177862574 | [3.88430854183354,3.88430854183356] |
| 3 | 18303141 | [0.39637056106903,0.39637056106904] |
| 4 | 397599 | [0.00738339806374,0.00738339806375] |
| Total | 196563314 | [4.28806250096632,4.28806250096633] |

The interval lies inside paper 28's separately reported audit interval [4.288062500878,4.288062501055]. This is a strong component match, not a proof of equality of every individual source weight.

The proposed capped slope is the nonramified primitive candidate sum of log(t)/t up to the cap, less corresponding composite contributions, plus sum_p log(p)/(p(p-1)). With cap<m^4, only lengths 2 and 3 contribute. Candidate count 2490986, composite count 548262, weighted orientations 1127502. The split first-power interval is [5.83886806223753,5.83886806227973]. Enumerate primes through X=10^6 and majorize the positive remaining sum by (X+1)(log(X)+1)/X^2, using the decreasing integer summand bound and integral. The resulting universal higher-power interval is [0.75536561080043,0.75538042632691]. Combined slope [6.59423367303797,6.59424848860663] matches the reported rounded 6.5942. The D=19, cap=624 control agrees by interval overlap with direct splitting-law enumeration. A rounded match is not source identity; the full selected-column residual and higher-power inventory still need reconciliation.

## Compressed primitive-norm inventory and split-loss bands

[split_loss_bands.cpp](split_loss_bands.cpp) replaces enumeration of every primitive candidate by exact counting. Let A(B) count all normalized nonreal lattice points (u,y), y>0, u>=0, u congruent to y mod 2, u^2+D y^2<=4B, including the pure-imaginary representative. Then
    C(B)=sum_{d<=sqrt(B/m)} mu(d) A(floor(B/d^2)).
This follows by inversion on gcd((u-y)/2,y); each common divisor rescales the norm by its square. Equal floor quotients are grouped using Möbius prefix sums. Count in each closed integer band [a,b] is C(b)-C(a-1). The cap and D are explicit band boundaries.

Within one band, each nonnegative row sum and each retained debt is separately nonincreasing. Bound E from below by F_r(b)-debt(a), and above by F_r(a)-debt(b); do not assume E itself monotone. Check the nonnegative bounds for each nonempty band, and multiply by the corresponding directed log endpoints and exact counts. This provides a numerical enclosure of the reconstructed price model.

Exact production count: 682339694, matching the source. 300 direct small candidate enumeration controls passed.

| band divisor | bands | directed reconstructed split debit | conservative upper with ramified gross charge |
|---|---:|---|---|
| 2000 | 32454 | [11.57065955824536,11.57783353404644] | 11.57886777805298 |
| 10000 | 146475 | [11.57356969619126,11.57491589958195] | 11.57595014358850 |

Ramified gross means the unique norm-D representative receives the full inert row charge with neither split retention nor flat credit. The fine interval excludes the published split-loss audit interval [11.564817640031,11.564817640360]. This mismatch is **unresolved**. The production count and composite credits are reproduced, but the complete split price is not. Do not silently identify the proposed price with the source or interpret the discrepancy as a source error.

## Conditional scalar check

If the same selected-minor arithmetic admits baseline A>=19.93018, the conservative reconstructed split debit is valid, the directed composite credit is admissible, and the complete compatible norm-log upper is U<=12.62619, the scalar margin is at least
    19.93018 - 11.57595014358850 + 4.28806250096632 - 12.62619
    = 0.01610235737782 > 0.0161.
The A and U thresholds are conservative conditional inputs informed by the published production receipt, NOT independently proved here. Nor has the proposed replacement debit been established as the requisite lower-bound transfer on the same minor. This is a sufficient-condition calculation, not a new exclusion of D=331 or a new discriminant bound.

## Reproduction and corrections

From research/convergence/:
    g++ -std=c++17 -O3 -Wall -Wextra -Werror directed_price.cpp -o /tmp/td-price
    /tmp/td-price
    g++ -std=c++17 -O3 -Wall -Wextra -Werror split_loss_bands.cpp -o /tmp/td-bands
    /tmp/td-bands 2000
    /tmp/td-bands 10000

Executed locally: 187 literal floor checks, 10000 log-product overlap checks, log(2) known-answer containment, coefficient/multiset oracle, D=19 slope control, 300 primitive-count oracle checks. All passed. These are same-author alternative checks, not an independent mathematical referee. Initial array-index warning repaired by checked indexing and explicit depth guard before -Werror build. A broader direct full candidate scan timed out and supplied no complete result. Compression replaces that attempt. Earlier floating composite diagnostic: 23.31 s. Final directed composite+slope executable: 9.56 s, 273908 KiB RSS. Coarse band run: 1.98 s; fine run: 9.53 s, 1920 KiB RSS. Single local environment; not a controlled comparison with the source verifier.

Executed source hashes:
- directed_price.cpp SHA256 4d4a5e0cab2a364143799255a303505846e56f96f8a482884194cb0bad9ece12; Git blob 0f8e2a70905405f23eeb54698e97edb5a578bd5d.
- split_loss_bands.cpp SHA256 a18e94d4755921af0b5bf3effffa1f470d5ae7b81fc37229075543c9c338a17b; Git blob 52cfeb867880ef09a3098443978f3a4dc177bba0.

Both blobs were re-fetched and matched after upload. No production Lean changes or full-root CI. Mathematical review: count is exact, coefficient evaluation is directed, external theorem/price interpretation remains conditional. Preserve the previous failed price diagnostic and this unresolved discrepancy.

Next gate: independently justify the baseline and reconstructed debit on the same minor, including the split/ramified local transitions, cap/flat accounting and exact residual. Recover the actual source weights if possible. Kill the conditional transfer if any lower-bound direction fails or its complete directed gap becomes nonpositive. No priority claim, complete external proof, or independent human review. #50 and #51 remain open.
