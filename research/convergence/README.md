# Convergence I: matched jet inventories, not another cutoff

**Latest continuation:** [Omni-Virt X–XI — dual-rotation certified search](OMNI_VIRT_SWIRL.md). Exact variable elimination and moving-frame quadratic rank charts, fully matched production arithmetic, replay and adversarial controls; no new theorem promotion.

**Earlier continuation:** [Convergence IX — uniform prime profile, both discriminant signs](UNIFORM_PROFILE.md). Explicit uniform proof candidate, exact constant ledger, both-sign determinant controls and strengthened real-zero corollaries. No independent review or Lean theorem yet.

**Earlier continuation:** [Convergence VIII — ideal-class and real-zero interface](IDEAL_CHARACTER_BRIDGE.md). Exact all-class counts and finite determinant profiles; conditional explicit real-zero gap via imported C1 and classical Hadamard. The uniform profile proof remains an explicit dependency.

**Earlier continuation:** [Convergence VII — direct prime-norm pricing and seven singleton contracts](PRIME_NORM_BRIDGE.md). All seven finite candidate gaps positive at P=1e6; matched true-class-one negative control and explicit guard failures. Conditional composition with external 331 cutoff, no new independently verified global result.

**Earlier continuation:** [Convergence VI — alternative same-minor certificate](SAME_MINOR.md). Independent baseline and column bound, elementary valuation and cap transport, positive directed D=331 margin under specified imported lemmas. No new global cutoff or Lean theorem.

**Earlier continuation:** [Convergence V — directed composite-price reconciliation](PRICE_RECONCILIATION.md). Composite audit interval reproduced, exact candidate count compressed, remaining split-price discrepancy and conditional scalar gap documented.

**Earlier continuation:** [Convergence IV — directed Charlier metric and column-residual transport](CHARLIER_METRIC.md). The geometry subsystem now reproduces published component values with directed intervals; the exact arithmetic price and column inventory remain open.

**Earlier continuation:** [Convergence III — production factor inventory and finite-jet arithmetic](PRODUCTION_ARITHMETIC.md). Exact published counts match; composite price weights remain unresolved.

**Continuation:** [Convergence II — production rank, source transport and triangular valuation](PRODUCTION_RANK.md). The external 331 rank subsystem has now been independently replayed at its actual production parameters; the full certificate remains open. This page preserves the initial pilot.


Base: 42ad6096f57510669460b1a73ca0d7db1fac1a20. Existing 256^4 theorem unchanged.
AI-authored research, not independent human review. Relates to #51 and #50.

## Exact transport (paper argument, not a new Lean declaration)

For a fixed inventory of nodes and ordinary Z jets with W held fixed, let A be its complex evaluation matrix (rows are monomials, columns are node/order pairs). Let H be its Hasse version. A = H diag(j!). For each maximal column subset I, det A_I = (product of j! over I) det H_I. In particular valuations must subtract the actual selected factorial charge when moving from ordinary to Hasse; no independent multiplication of overlapping row and column factors is licensed.

The original trace Gram is G = AA* + conjugate(A) A^T. Cauchy–Binet on [A | conjugate(A)] gives the sum of squared absolute maximal minors of the augmented matrix. If the inventory is conjugation-closed (same derivative orders), conjugate(A) is a column permutation of A, so det G = 2^m sum_I Norm(det A_I). Outside this guard, complex rank and trace rank need not coincide. One minor's upper bound does not bound the full sum. However, if every complex minor is divisible by a fixed nonzero integer L in the maximal order and one minor is nonzero, its norm is at least L^2. The selected-minor route can therefore avoid bounding the full Gram, provided an upper bound on that particular minor is proved. E42 already handles integral coordinate minors; the complex-order assertion requires its own compatible row extraction.

## Executed finite experiment [M]

Run python3 research/convergence/bridge.py (standard library only). Exact arithmetic, D=19, nodes +/-1 and +/-sqrt(-19), orders 0,1,2. Rectangular rows 0<=r<4, 0<=s<2; weighted triangular subset r+2s<4. These are illustrative matched inventories, NOT external papers' production parameter sets.

| Inventory | Rows | Rank mod inert 3 | Rank mod inert 13 | All minors | Nonzero | Selected norm (mod 13 witness) |
|---|---:|---:|---:|---:|---:|---:|
| Rectangular | 8 | 7 | 8 | 495 | 462 | 589824000000 |
| Triangular | 6 | 5 | 6 | 924 | 554 | 9216 |

Ordinary norm sums: 764934105367314432 and 251831255040; Hasse norm sums: 97138406233276416 and 166660595712. Original trace determinants: 195823130974032494592 and 16117200322560. All 1419 selected-subset factorial identities, all-minor divisibility by 6 in the maximal order (ordinary), norm divisibility by 36, and both Gram identities passed. Pivot determinants independently checked by Leibniz enumeration instead of Bareiss. Same author, different computational path, not independent replication. Executed locally with Python; exact committed script blob 870372583a7f8fb709aa501d9df3ea4e27fe1943.

Negative controls: Frobenius row Z^3-W is divisible by 3 on these jets, so rank mod 3 drops; rank mod 13 survives. At 2, Z^2-W is divisible in the maximal order on ordinary jets but not on Hasse order 2, and suborder coordinate divisibility is strictly stronger. The factorial alone can account for the ordinary factor 2. A two-row one-column non-conjugate-closed matrix has complex rank one but positive real trace determinant. No scalar cutoff inference.

## Next gate [H]

Reproduce an external rank certificate on its exact inventory (not the toy triangular subset here). Source entry points: [twinheterodox v0.7.0](https://github.com/twinheterodox/tenth-discriminant/blob/v0.7.0/versions/v7/proof.tex), [DualverseAI/rStation](https://github.com/dualverse-ai/tenth_discriminant), [Tao's challenge](https://terrytao.wordpress.com/2026/10/20/an-experimental-ai-math-challenge-using-tenth-discriminant-bounds-to-explore-arguments-ruling-out-siegel-zeroes/). Credit their methods; no external certificate reproduced yet. Compare the support, node set, derivative normalization, field chart, prime roles and determinant upper/lower on the same minor. Stop if factorial charges or support changes invalidate the claimed transfer. No new field bound, Lean build or analytic exclusion; production Lean remains untouched. 
