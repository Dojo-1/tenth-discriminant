# Phase403 · One discriminant for the character and the original prime gate

This research pass starts at Phase402 commit `41dc4b70b3e34225bfa2e43a5b4afec5d5371bcf`. It builds a primitive-character evaluator for the actual maximal order and uses genus signatures to select distinct ideal rays. The argument below invokes classical quadratic reciprocity, ideal and genus theory, and the analytic class number formula. The finite controls are exact except where the receipt identifies a numerical cross-check.

## The actual character and its analytic return

Let `D = disc(K) < 0` for an imaginary quadratic field and `d = |D|`. Factor `D` into pairwise coprime prime discriminants. Each odd prime contributes `p* = (-1)^((p-1)/2) p`. The remaining factor is one of `1, -4, 8, -8`. Quadratic reciprocity gives the Legendre character `(n/p)` for the odd block. The even blocks use the usual signs `(-1)^((n-1)/2)` and `(-1)^((n²-1)/8)` on odd inputs and zero on even inputs. The product is the Kronecker character `χ_D`. Each odd block is primitive at its prime. The `-4` block takes opposite signs at 1 and 3, and each conductor-eight block takes opposite signs at 1 and 5. CRT lets one vary the chosen block while fixing all others at 1. This witnesses failure to descend modulo every `d/p`, and hence primitivity modulo `d`. The product has `χ_D(-1) = -1`, so its period sums to zero.

For `Re(s) > 1`, the ideal Euler factors give `ζ_K(s) = ζ(s)L(s,χ_D)`. Dirichlet summation with the bounded periodic partial sums gives the real Dirichlet series on `s > 0` and agrees with analytic continuation there. In particular its imaginary part vanishes on the real axis. The residue at 1 gives `L(1,χ_D) = 2π h(K)/(w(K)√d) > 0`. Thus a positive lower bound for `ζ_K(s₀)` at a real `0 < s₀ < 1` implies an interior zero in `(s₀,1)`, using `ζ(s₀)<0`. The zero implication still needs an independently justified sign bound on the intended domain. [Quadratic zeta factorization and class number formula](https://openmaths.org/courses/NT-ANT/the-dedekind-zeta-function-and-the-analytic-class-number-formula.html).

For `NumberField.discr K = -p` with `p` prime and `p = 3 mod 4`, [the focused Lean proof](PrimeDiscriminantCharacter.lean) constructs the complex character at conductor `|disc(K)|`, compares its values with the Jacobi symbol on positive odd inputs and the supplementary sign at 2, and invokes [Phase388](../../lean/TenthDiscriminant/Phase388SchwarzReflection.lean) for real-axis reality. The general composite-conductor construction, Dedekind factorization, class number formula and theta continuation above remain paper-level inputs.

## Common arithmetic input to the sieve, Gram, and genus sectors

Put `b = D mod 2` and `ω = (b + √D)/2`. The maximal-order polynomial is `X² - bX + (b-D)/4`. Its number of roots modulo a prime `p` is `1 + χ_D(p)`, including at 2 by direct reduction. At odd `p` the completed-square identity is `4f(X) = (2X-b)²-D`. This is the same nonsquare test used by the guarded sieve in the odd maximal-order chart. Where the original Gram row argument calls for inertness, use the same zero-root gate and keep its other hypotheses. Ramified primes have a root and split primes have two. This bridge provides the prime eligibility test for the original determinant argument. An extra genus-weighted determinant lower bound would require a map on the original integer jet rows and a new divisibility proof.

For a coprime genus factorization `D = uv`, `u > 1), the genus eigenvalue of the actual prime-ideal sum is `χ_u(p) + χ_v(p)`, from the prime coefficient of the genus L-product. At a split prime the two inverse ideal classes share the same real genus signature, with coordinates `χ_u(p)`. Consequently, one split prime per distinct nonprincipal signature supplies ideal rays in distinct classes, to which the principal norm-one ray can be added. This gives another way to certify the class distinctness required by the [Phase401 ray bound](../phase401_spectral/README.md). Prime rays use the finite and full ray bounds for their actual ideal norms. Other classes receive the common no-ray lower bound. If a genus sector is represented by several tested primes, the pilot takes its smallest tested norm. A computed class number supplies the unselected class count in the finite pilot. A uniform use would require an independently justified upper bound for that count. The class-number-one case has only the principal genus signature.

## Reproduce the bounded slice

Run from the root with Python 3.11 or later.

```text
python research/phase403_character/character_controls.py
```

For `3 ≤ d ≤ 1000`, the controls cover 305 actual fields, 151,384 full-period coefficient comparisons, 590 conductor witnesses, 3,355 polynomial root checks, 3,355 prime ideal count checks, and 3,960 genus eigenvalue checks. At `s = 7/8`, 318 extra rays improve the matched principal-only floor in 212 fields. No floor crosses zero. The exact centered-tail intervals certify all 305 tested `L(1)` values positive and certify no tested `L(1/2)` value negative. Over radicands `0 ≤ d < 20,000`, the polynomial-root sieve agrees with the existing source mirror. The nine-radicand certificate stays restricted to `[0,653)`. Radicand 10987 passes the eight-prime mirror and splits at 29. A ramified odd prime, a ramified prime over 2, and the nonmaximal order discriminant `-36` are hostile controls.

The [focused prime-gate proof](QuadraticPrimeGate.lean) checks the odd-characteristic equivalence and the characteristic-two counterexample. See the [verification receipt](VERIFICATION.md) for frozen trees, commands and phase-specific checks. [Independent semantic review #50](https://github.com/Dojo-1/tenth-discriminant/issues/50) remains open.
