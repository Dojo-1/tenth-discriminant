# Convergence III — production factor inventory and finite-jet arithmetic

9 December 2026. Continuation of PR #311 at 6508a9d72ed9c1b0c1e1ff15966d7340f8819fe2; checked main theorem unchanged. AI-authored independent numerical implementation, not independent human review.

## 1. Exact production candidate and factor counts [M]

The frozen contract is the D=331, P=13000000000, K=17 singleton in [Kestrel Multiplicity, paper 28/v2](https://rstation.ai/problems/tenth_discriminant/papers/28), using the source verifier of [Severi Jet, paper 24/v2](https://rstation.ai/problems/tenth_discriminant/papers/24/v2). Paper 28 and [paper 26/v2](https://rstation.ai/problems/tenth_discriminant/papers/26) supply the count receipt and formal price convention. Search-index text of those publications was available; direct access to the primary supplement and full price implementation was not available in this session. No claim of replaying the source verifier.

Let m=(D+1)/4, F=floor(P/m), and use the maximal-order chart (u+y sqrt(-D))/2, with u>=0, y>0, u congruent to y modulo 2. Primitivity means gcd((u-y)/2,y)=1, and the norm is (u^2+D*y^2)/4. For these prime odd D>4, the convention takes one representative modulo units and conjugation, including the pure-imaginary ramified element (0,2). All reducible primitive nonreal elements factor into two nonreal primitive nonunits: a rational nonunit or nonprimitive factor would divide the element by a rational integer. One factor has norm at most sqrt(F). Enumerate these factors and both relative conjugation signs, mark primitive products by their normalized coordinate pair, and retain every unmarked candidate. This is an exact finite element-factorization inventory, not an assumption that all irreducibles are prime.

Under the hypothetical h=1 premise, unique factorization implies every such irreducible has prime norm; ramified factor at most once in a primitive product, and d distinct nonramified generators give 2^(d-1) relative orientations. Outside h=1, these are FORMAL multiplicities, not distinct actual products. The multiset count ignores these orientation weights. Enumerate sorted indices with repetitions, keeping norm products at most P. For the last factor, a binary search counts the entire eligible suffix without enumerating it. Repeated indices do not multiply the relative orientation count.

The [C++ count replay](price_count.cpp) matches the paper 28 production receipt:

| Quantity | Exact replay |
|---|---:|
| F | 156626506 |
| primitive nonreal normalized candidates at most F | 8220993 |
| G, unmarked irreducible candidates | 4998615 |
| formal 2-multisets | 177862574 |
| formal 3-multisets | 18303141 |
| formal 4-multisets | 397599 |
| formal multiset total | 196563314 |
| corresponding orientation weights (2,3,4) | 354402430, 71161041, 2676330 |
| orientation-weighted total | 428239801 |

The initial comparison failed: 428239801 was compared against 196563314. Preserve both quantities; the latter is the unweighted multiset count in the source receipt. The corrected assertion matches. The preliminary counting run took 1.41 seconds on the local container; the final committed version took 1.99 seconds for enumeration and counts, excluding optional price diagnostics. No speed claim about the full published verifier.

Controls: literal all-pair marking on 12 small inventories, exhaustive sorted multiset recursion on 3996 small cases, and prime-norm controls at D=19 versus D=331. The same-author alternative code paths are algorithmic controls, not independent authors. Integer norm, parity, primality, and marking computations are exact; a floating square-root seed is corrected using integer comparisons.

## 2. Price-weight mismatch [R: proposed identification retired]

The source paper 28 reports component credits 3.8843, 0.3964, 0.0074 for k=2,3,4. The optional diagnostic in price_count.cpp uses the primary plus pure-conjugate tower row charge from the local arithmetic family (compare [paper 20](https://rstation.ai/problems/tenth_discriminant/papers/20)):

    e(t) = sum over Lambda of (floor(r/t)+sum_{i>=1}floor(s/t^(2i))).
    trial_weight(t) = 2 e(t) log(t) / W, W=R^2 S/3.

The exact floor summations are independently compared to literal triangular enumeration. For the production composites, this diagnostic returns 4.30754078706, 0.442124560211, 0.00791294260018 (floating logs; not directed). These do NOT match the source credits. The identification of this trial charge with the published weight is rejected; do not use the excess as a certificate improvement. Possible differences in the source price or product range remain to be inspected, not guessed. Candidate counts do not verify price semantics.

Truncation: paper 28 explicitly checks that for P>=m^5 the formal k<=4 debit is conservative under h=1. The omitted higher products retain a nonnegative debit, rather than a false equality with the full splitting-law price. For this D, m=83 and m^5=3939040643, below P. Keep this condition when aligning the four prices of paper 26.

## 3. Higher finite-jet row bonus [A/M: imported theorem, exact evaluation]

Use [Mira Cairn, paper 64, Theorem 4, equations 14–18](https://rstation.ai/problems/tenth_discriminant/papers/64), which imports the all-order ghost index from paper 25. On the original external triangle, with the original weighted Hasse column price floor(j/p), for an inert p in the chamber p<K<=p^3, put q=p^2 and alpha(t)=sum_{i>=1}floor(t/q^i). Its all-order row leading-denominator credit is s+alpha(floor(r/p)). The published finite-budget bonus is the alternative maximum

    b_p(s,J)=max(0, alpha(s)-C_p(J), floor(s/q)-floor((J-1)/p^3)),

where C_p(J)=max_{0<=j<J}(ceil(p*j/(q-1))-floor(j/p)). Its triangular sum is B_p=K sum_{s=0}^{S-1}(S-s)b_p(s,J).

The independent [ghost-floor evaluator](ghost_floor.py) computes these finite sums exactly, grouping floor layers into residue progressions and locating the monotone crossover between the two nonzero credit profiles by binary search. The difference alpha(s)-floor(s/q) is nondecreasing. After splitting at the crossover and positivity thresholds, the remaining sums use ordinary arithmetic-progressions and square sums. The exact finite C_p formula is checked by literal derivative-order enumeration; the all-order index and finite bonus are checked by literal triangle and row sums on 1620 contracts, all PASS.

The original DF17 contract has S=917647058, R=15599999986, J=1996799998. At p=3,5,7,11,13 the middle-chamber condition holds; these primes would be inert under h=1 because they lie below m=83. Do not claim that all are inert in the actual field. p=2 is excluded: K=17>2^3. Do not replace its separate dyadic mechanism.

| p | finite extra exponent B_p | lower normalized norm-log contribution |
|---:|---:|---:|
|3|5670904601687689814979267|0.000167387557|
|5|16436043220468788663172830|0.000710718925|
|7|14928319184119469739206407|0.000780476935|
|11|9418052449786828981295729|0.000606761049|
|13|7522250233458170773337886|0.000518385624|

Rational enclosures use the atanh series for log on [1,2], power-of-two reduction, and a positive geometric remainder bound. The sum of 2 B_p log(p)/W lies between 0.002783730091 and 0.002783730092. This is the norm-log credit above the stated all-order baseline in this chamber. It is not necessarily extra relative to paper 28 or any later optimized verifier, and cannot be added to overlapping column/row bounds or the published 0.027253 margin. The finite theorem itself is imported, not re-proved in Lean. No new cutoff.

## 4. Reproducibility

```sh
g++ -std=c++17 -O3 -Wall -Wextra research/convergence/price_count.cpp -o /tmp/td-price
/tmp/td-price
# Optional deliberately unmatched floating price diagnostic:
/tmp/td-price 331 13000000000 weights
python3 research/convergence/ghost_floor.py
```

Compiler supports 128-bit integers; keep assertions enabled. Use the default production contract (other supported parameters can require substantial memory). Committed and locally executed blobs match:

| Script | Git blob | SHA256 |
|---|---|---|
| price_count.cpp | 7465a2532a29f2a7086aa85ebb1535f3a3501564 | c1cc7f7fa0296383c038a62434fc636fb0b13390544fe95c005804f1c921a920 |
| ghost_floor.py | f964f9a120a267dff37fcb685379bbd343d9d493 | 5aabc2d71f3ffee2800eb0033447a96e2ce32b3ae17b83d6b162c4773f07839a |

No production Lean edits or full-root CI; no independent human review. Review the exposition for reconstructability: distinction between the h=1 conditional combinatorics and actual field, exact versus diagnostic numerical outputs, factor two in norm logs, and non-additive alternatives.

## 5. Next decision gate

Freeze the matching production counts and the directed ghost calculation. Recover and pin the source weight implementation from paper 24/v2 or an authorized copy before continuing a weighted price replay. First require a small source-receipt comparison, then all three production component credits and the exact source's selected-column Legendre charge. Kill any transfer that compares different normalization or price scopes, or counts the same local bonus twice. Only after matching the arithmetic on the same inventory use the directed Charlier bound. The checked main 256^4 endpoint and #50/#51 remain unchanged.
