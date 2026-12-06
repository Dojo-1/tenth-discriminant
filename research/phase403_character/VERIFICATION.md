# Phase403 verification receipt · 6 December 2026

These are local observations from isolated checkouts. Source correspondence checks the recorded source digest and 250 endpoint pairs. The import counts are the static preflight of `lean/audit.py`. A full permitted-axiom pass additionally requires the compiled project environment.

| Checkout | Commit | Tree | Endpoint pairs | Import coverage |
|---|---|---|---:|---:|
| Phase402 | `41dc4b70b3e34225bfa2e43a5b4afec5d5371bcf` | `93ca4bdf732377842f4b34bc12da01e614b952f6` | 250 pass | 487 reachable |
| [#304](https://github.com/Dojo-1/tenth-discriminant/pull/304) | `f16a36748671f0a9643c806ad390fe3846c18529` | `d098b07885e4bcee45e36a56575651e8bd9bc0d1` | 250 pass | 451 reachable |
| [#305](https://github.com/Dojo-1/tenth-discriminant/pull/305) | `b47e0e79279a9cab2154f04307306439de5f452e` | `2ddd1c09ea62d8f522790adb392cd516e1fe2ae2` | 250 pass | 449 reachable |

Public main was `0fa1187974e3cb4a76b40697c01085fb387887cc`. Both candidate PRs had base `c86f31b24296d36ad921079690702238daf21530`. GitHub returned no push or pull-request workflow runs indexed under the three exact source SHAs in the table. The historical parent checks in the [Phase402 integration record](../phase402_integration/README.md) keep their original scope.

## Kernel and source commands

Run within each frozen checkout, with Lean `v4.19.0` and Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`.

```text
cd lean
lake exe cache get
python verify_sources.py
lake build
python audit.py
python negative_controls.py
```

The initial Windows cache setup failed fetching or unpacking ProofWidgets. The repair reused the existing pinned Mathlib cache and extracted the JavaScript from the pinned ProofWidgets release with Windows tar. Git-tracked Lean, verifier and workflow sources were unchanged by that repair. The initial integrated axiom run reached static coverage and failed to import the unbuilt root. The exact negative-control scheduler unit tests passed 8/8. The integrated build resumed after the cache repair. The separate candidate builds also reached compilation after that repair and were interrupted to avoid contention with the integrated build. Those starts and the static preflight carry no full-root or transitive-axiom result.

The new Phase403 proof files are standalone focused checks. From `lean/`:

```text
lake env lean ../research/phase403_character/QuadraticPrimeGate.lean
lake env lean ../research/phase403_character/PrimeDiscriminantCharacter.lean
```

Both passed. The printed dependencies of the character and prime-gate endpoints are `propext`, `Classical.choice` and `Quot.sound`. The two-adic counterexample elaborated in the same prime-gate check. The initial prime-character attempts exposed cast elaboration, qualified lemma names, and a reversed reciprocity equality. The accepted version changes those proof steps and checks the actual-field wrapper.

| Focused input | Git blob |
|---|---|
| `QuadraticPrimeGate.lean` | `10b8c3b76755acdeff10669cfe306828a23d1a43` |
| `PrimeDiscriminantCharacter.lean` | `5ac7c9c7a1374bf6119f704a8b3c7cb9470429d6` |
| `character_controls.py` | `5bd991e6f8957a97f88d5c07a2cf5a0f12ed2bff` |

## Finite and candidate checks

```text
# Phase402 checkout plus the Phase403 additions
python research/phase403_character/character_controls.py
python research/phase402_genus/genus_cone.py
python research/phase402_genus/interval_control.py
python research/phase381/sieve_source_mirror.py
python research/phase396_tao/finite_control.py

# Separate candidate checkouts
#304: node < research/phase393/exact_controls.js
#305: node < research/phase394/exact_controls.js
#305: node < research/phase394/shifted_controls.js
```

Python 3.11.16 and mpmath 1.3.0 ran the finite controls. Phase402 reproduced 11,520 genus coefficient checks and 648 rational lower bounds with zero new positive floors. The numerical interval replay reproduced 384 Dirichlet comparisons, 192 interval-overlap tests and 36 global lower-bound comparisons. The sieve mirror reproduced the 653-input certificate and the (d=10987) range control. The separate reduced-form enumeration reproduced 456 low-class-number comparisons through absolute field discriminant 60,421, plus 156 seeded comparisons of additional fundamental discriminants.

The Node 20.10.0 candidate controls ran via stdin to avoid Windows path resolution. #304 reproduced the positive (288^4) margin `2491083/2500000000`, the negative (287^4) upper margin `-843763/500000000`, and seven source slices. #305 reproduced all 160 generic matrices, 11,000 source coordinate comparisons, the 899-digit determinant with (v_3=340) versus the joint floor of 244, and the shifted-precision and one-digit-less controls.

At #305's exact source, a focused Lean check of `Phase394WeightedColumnGram.lean` failed at two goals in the Leibniz expansion. The reused GramDivisibility source and pinned dependencies matched the candidate byte for byte. Normalizing the integer cast of the permutation sign via `Int.cast_id` repaired both. The repaired file elaborated and its four printed theorem closures contain only permitted axioms. The repair is evidence for that focused module. The candidate-wide gates and the divided-column witnesses remain separate obligations.

At [#303](https://github.com/Dojo-1/tenth-discriminant/pull/303) head `661112323f83206b3f5c3e7865619640016a0e76`, the 13 tests in `python -m unittest research.phase390.test_independent_source_oracle -v`, the independent-source oracle, and the manifest topology check passed. The D=163 full 36×36 original Gram reproduced valuations (216,36,21) at (2,3,5). Both source charts used the same samples. The exact boundary split at 41 and the invalid maximal-order sample substitution remain negative controls.

[Independent semantic review #50](https://github.com/Dojo-1/tenth-discriminant/issues/50) remains open.
