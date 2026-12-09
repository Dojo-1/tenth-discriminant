# Adversarial Peer-Review Audit — Consolidated `256⁴` `main` Head (`43a91c29`)

**Date:** 2026-12-08  
**Target SHA:** `43a91c29bf049bf81a4d56d4691a0e174439a58f` (`main`, after merging all 47 open PRs `#229`–`#309`)  
**Target declaration:** `TenthDiscriminant.Threshold256.totallyComplex_degree_two_classNumber_one_discriminant_bound_256` in [`lean/TenthDiscriminant/Phase408Field256Candidate.lean`](../lean/TenthDiscriminant/Phase408Field256Candidate.lean)  
**CI receipt on exact target SHA:** [Lean proof checks run 48159435135](https://github.com/Dojo-1/tenth-discriminant/actions/runs/48159435135) (job `147807820657`) — **SUCCESS** across `verify_sources.py`, `lake build` (`[7160/7161]`), `audit.py` (`507` modules reachable, `10,060` logical declarations, `8,429` theorems, permitted axioms `[propext, Classical.choice, Quot.sound]`), and `negative_controls.py`; all 5 accompanying workflows (`CodeQL`, `README mathematical Markdown sanity`, `Human-facing mathematical Markdown`, `Phase161`, `Phase162`) also completed `SUCCESS`.

> **Disclosure of reviewer status (`AGENTS.md` Rule 8):** This is an **AI-authored adversarial code-and-mathematics audit** executed inside the repository's own session, **not** an independent human peer-referee report. Independent human semantic reconstruction ([Issue #50](https://github.com/Dojo-1/tenth-discriminant/issues/50)) and cross-method alignment ([Issue #51](https://github.com/Dojo-1/tenth-discriminant/issues/51)) remain open. No mathematical priority, new classification of the nine class-number-one fields, or unconditional Siegel-zero exclusion is claimed.

---

## Executive Verdict

- **`FATAL` (false theorem statement, contradictory source objects, or invalid inference):** **0 found** in the consolidated `256⁴` actual-field proof chain.
- **`GAP` (unproved mathematical step in `256⁴` determinant route):** **0 found** in the formal encoded derivation relative to Lean 4.19.0 / Mathlib `c44e0c8` and `[propext, Classical.choice, Quot.sound]`.
- **`GAP` (separate research lines merged onto `main`):** **Open `H`** on the analytic zero-free / Epstein / primitive-character / Dedekind-zeta factorization bridge (`#288`–`#293`, `#300`–`#302`, `Phase403`–`#406`), which the `256⁴` determinant-route theorem does **not** use.
- **`SLOPPY / NIT`:** **3 found** (stale "uncompiled / candidate" docstrings in `Phase407`–`Phase408` Lean files, duplicated row-lower assembly in `Phase408RowLower256.lean` vs `Phase408Field256Candidate.lean`, and minor tactic/linter warnings in CI).

---

## Seam-by-Seam Independent Audit

### Seam 1 — Source Definition, Ordinary Jets, and Determinant Positivity (`AGREE`)

**Files audited:** [`IntegerTraceGram.lean`](../lean/TenthDiscriminant/IntegerTraceGram.lean), [`FactorJetBudget.lean`](../lean/TenthDiscriminant/FactorJetBudget.lean), [`JetCountGram.lean`](../lean/TenthDiscriminant/JetCountGram.lean), [`Interpolation.lean`](../lean/TenthDiscriminant/Interpolation.lean), [`LatticeEllipse.lean`](../lean/TenthDiscriminant/LatticeEllipse.lean), [`Phase408Guards256.lean`](../lean/TenthDiscriminant/Phase408Guards256.lean), [`Phase408Geometry256.lean`](../lean/TenthDiscriminant/Phase408Geometry256.lean).

1. **Exact same source object across both routes:**
   - $R(D) = \lfloor D/4 \rfloor$, $S(D) = J(D) = \lfloor R(D)/25 \rfloor$.
   - Source radius $\rho_{256}(D) = \lceil \frac{81}{200} D^{3/4} \rceil$, sample set $Q_D = \{(x,y)\in \mathbb{Z}^2 : x^2 + D y^2 \le \rho_{256}(D)^2\}$ (`ellipsePairs D (Tuned.radius256 D)`).
   - Ordinary $Z$-derivatives with $W$ fixed: `integerDerivativeRow D r s j p` computes $(r)_{\underline{j}}\, z^{r-j}\bar{z}^s$ (`0` for $j > r$) in `Zsqrtd (-D)`, verified equal to complex `derivativeRow r s j (pairEval D p)` via `integerDerivativeRow_eval`.
   - Trace metric $B$: `integerPairTrace D a b = 2(a_1 b_1 + D a_2 b_2)`, verified equal to $2\mathrm{Re}(z\bar{w})$ (`integerPairTrace_cast`, preserving the factor $2$ and $(2, 2D)$ channel weights).
2. **Positivity without a hidden PD premise:**
   - At $t = D^{1/4} \ge 256$, the cell half-diagonal $\delta = (1 + \sqrt{D})/2 = (1+t^2)/2$ satisfies $\delta \le \frac{977}{500000} t^3$ (`cell_error_le_256`), and $\rho_{256} - \delta \ge \left(\frac{81}{200} - \frac{977}{500000}\right) t^3 = \frac{201523}{500000} t^3$.
   - With $\pi > 157/50$, the cell-covering area lower bound (`rational_cell_gap_256`) checks
     $$\frac{157}{50}\left(\frac{201523}{500000}\right)^2 = \frac{6376008566053}{12500000000000} = 0.51008068528424 > \frac{51}{100}.$$
   - Since $2(R-1)+(S-1) < \frac{2R+S}{D} D \le \frac{51}{100} D$, `radius256_interpolation_count` proves $2(R-1)+(S-1) < |Q_D|$.
   - `FactorJetBudget.badParameters_card_le` proves a nonzero bivariate polynomial $F(Z,W)$ of $Z$-degree $\le R-1$ and $W$-degree $\le S-1$ has at most $2(R-1)+(S-1)$ bad parameters $w = \bar{z}$ (zero fibers or excessive $Z$-contact multiplicity, using Sylvester resultant for irreducible factors and factor induction for repeated factors). Hence $\det G_D > 0$.

### Seam 2 — Same-Gram Analytic Hadamard Upper Bound (`AGREE`)

**Files audited:** [`RadialOperator.lean`](../lean/TenthDiscriminant/RadialOperator.lean), [`SharpRadialDetBound.lean`](../lean/TenthDiscriminant/SharpRadialDetBound.lean), [`TightRadialSaving.lean`](../lean/TenthDiscriminant/TightRadialSaving.lean), [`Phase408DirectUpper256.lean`](../lean/TenthDiscriminant/Phase408DirectUpper256.lean).

1. **Invariant determinant under radial framing:** `RadialOperator.matrix R S a` (with $a = \lfloor \rho_{256}^2/2 \rfloor$) is lower-triangular in row-major order with diagonal $1$ (`determinant_one`), so `gram_det` proves $\det(T_a G_D T_a^{\mathsf{T}}) = \det(G_D)$ over $\mathbb{Z}$ for the unchanged `ellipsePairs D (radius256 D)`.
2. **Padded cardinality is used only as a count majorant:** `count_le_sharp_256` proves $|Q_D| \le \frac{519}{1000} D \le 4D$ from $\pi \le 22/7$ and $\rho_{256} \le \frac{405001}{1000000} D^{3/4}$; the padded set never replaces $Q_D$ in `integerRectangularTraceGram`.
3. **Analytic upper on the $256^4$ domain:** Combining `TightRadialSaving.normalized_integer_upper_tight` ($\frac{23}{2000}$ saving from center factor $63/100$ using $676 S (R-9S) - 17 R^2 = (S-t)(191S+17t) \ge 0$ and $\log(100/63) \ge \frac{231}{500}$) with `log_radius256_factor` ($\log(405001/1000000) \le -\frac{90386}{100000}$), `thin_original_gram_upper_256` proves
   $$\frac{\log\det G_D}{R^2 S} \le \frac{4}{5}\log D - \frac{106958}{100000}.$$

### Seam 3 — Joint Row + Folded-Column Arithmetic Lower Bound (`AGREE`)

**Files audited:** [`Phase209WholeGramFold.lean`](../lean/TenthDiscriminant/Phase209WholeGramFold.lean), [`Phase228CombinedBasis.lean`](../lean/TenthDiscriminant/Phase228CombinedBasis.lean), [`BinaryNullBidirectionalTraceGram.lean`](../lean/TenthDiscriminant/BinaryNullBidirectionalTraceGram.lean), [`Phase394WeightedColumnGram.lean`](../lean/TenthDiscriminant/Phase394WeightedColumnGram.lean), [`Phase406JointColumnReplacement.lean`](../lean/TenthDiscriminant/Phase406JointColumnReplacement.lean), [`Phase407IntegralCoefficientFiltration.lean`](../lean/TenthDiscriminant/Phase407IntegralCoefficientFiltration.lean), [`Phase407FoldedColumnTransport.lean`](../lean/TenthDiscriminant/Phase407FoldedColumnTransport.lean), [`Phase408ExactSelection.lean`](../lean/TenthDiscriminant/Phase408ExactSelection.lean), [`Phase408JointSelectionLog.lean`](../lean/TenthDiscriminant/Phase408JointSelectionLog.lean), [`Phase408RowLower256.lean`](../lean/TenthDiscriminant/Phase408RowLower256.lean), [`Phase408UniformColumnGain.lean`](../lean/TenthDiscriminant/Phase408UniformColumnGain.lean).

Checked the five main anti-cheating hazards:

1. **No double-counting between row and column $p$-adic budgets:** `CoeffBudget p k P` requires $p^{k - \lfloor j/p \rfloor} \mid \mathrm{coeff}_j(P)$ under Taylor shift $Z \mapsto z + T$ (`Phase407IntegralCoefficientFiltration`). Multiplying by $j!$ to recover the ordinary derivative $\partial_Z^j P(z)$ contributes $v_p(j!) \ge \lfloor j/p \rfloor + \text{fiveWeight}(p,j)$, where $\text{fiveWeight}(p,j) = \sum_{e=2}^6 \lfloor j/p^e \rfloor$. The $\lfloor j/p \rfloor$ cancellation preserves the full row budget $k+\ell$ and adds $\text{fiveWeight}(p,j)$ strictly on top.
2. **Folding precedes division (resolves conjugation symmetry and capacity):** `original_gram_eq_folded_columns` folds conjugate sample orbits first (`FoldPoint Q` assigns $1$ coordinate with weight $2$ to $y=0$, and $2$ coordinates with weights $4, 4D$ to $y>0$), so `ellipse_folded_point_card` proves `Fintype.card (FoldPoint Q) = Q.card` (capacity $C = |Q_D| \le 52 S$, not $2|Q_D|$), and `folded_row_action` commutes `combinedBasisMatrix` / `binaryNullBidirectionalBasisMatrix` directly into the folded integer columns before dividing by $p^{a_i + \text{fiveWeight}(p,j)}$.
3. **Trace factor $2$ extracted once at $p=2$:** `binary_folded_joint_dvd` uses `weightedGram_double_metric` to factor `Matrix.diagonal (fun _ => 2)` once outside `weightedGram A b 2 w`, proving $2^{RS + 2\sum a_i + 2I_2} \mid \det G_D$.
4. **Injective column selection & threshold dual:** `Phase394WeightedColumnGram.det_rect_product_expansion` expands $\det(AC)$ over all maps $f : \mathrm{Fin}(RS) \to \mathrm{FoldSlot}(Q_D, S)$ without dividing by factorials; non-injective maps vanish identically (`selection_det_zero_of_not_injective`); and `Phase408ExactSelection.layer_floorSum_le_selection` proves $\sum_i \lfloor (f(i)).1/p^e \rfloor \ge \mathrm{floorSum}(RS, C p^e)$ via the threshold dual at $\lambda = \lfloor RS/(C p^e) \rfloor$. Using $C \le 52 S$ and $R \ge 10^9$ (`radius256_capacity`), `normalized_extraMass_lower` certifies total column mass $\ge \frac{1386793}{100000000} \ge \frac{1386}{100000}$ across the 13 primes $\{2,3,5,7,11,13,17,19,23,29,31,37,41\}$.
5. **Single coprime replacement product:** `replaced_original_factor_dvd` uses `joint_replaced_prime_product_dvd` (`binaryOddLocalProduct_dvd`) so each prime in $\{2\} \cup \text{oddPrimesBelow}(R)$ enters the divisor product exactly once.

### Seam 4 — Exact Rational Scalar Contradiction at $D \ge 256^4$ (`AGREE`)

**File audited:** [`Phase408Field256Candidate.lean`](../lean/TenthDiscriminant/Phase408Field256Candidate.lean) (`no_scalar_overlap_256`).

Independent Python `fractions.Fraction` evaluation of the exact terms in `no_scalar_overlap_256` at the domain boundary $D_0 = 256^4 = 4,294,967,296$, $R_0 = 1,073,741,824 \ge 10^9$, with `log_two_sharp` ($\log 2 \ge \frac{693147}{1000000}$) and `log_floor_from_256` ($\log D \ge 32\cdot\frac{693147}{1000000} = \frac{693147}{31250}$):

- Lower RHS floor at $D_0$: $\frac{521104829809}{31250000000} = 16.675354553888$
- Upper LHS ceiling at $D_0$: $\frac{20843729}{1250000} = 16.6749832$
- Slope coefficient difference: $\frac{999997}{1000000} - \frac{4}{5} = \frac{199997}{1000000} > 0$
- Certified gap: $\frac{11604809}{31250000000} = +0.000371353888 > 0$.

### Seam 5 — Maximal-Order Charts, Inertness Cutoff, and Field Return (`AGREE`)

**Files audited:** [`QuadraticFieldChart.lean`](../lean/TenthDiscriminant/QuadraticFieldChart.lean), [`PrincipalIdealBridge.lean`](../lean/TenthDiscriminant/PrincipalIdealBridge.lean), [`ClassNumberInertBridge.lean`](../lean/TenthDiscriminant/ClassNumberInertBridge.lean), [`EvenClassNumber.lean`](../lean/TenthDiscriminant/EvenClassNumber.lean), [`QuadraticDiscriminant.lean`](../lean/TenthDiscriminant/QuadraticDiscriminant.lean), [`ImaginaryQuadraticRepresentation.lean`](../lean/TenthDiscriminant/ImaginaryQuadraticRepresentation.lean), [`Phase408Field256Candidate.lean`](../lean/TenthDiscriminant/Phase408Field256Candidate.lean).

1. **Odd chart ($d \equiv 3 \pmod 4$):** `halfOrderEquivRingOfIntegers` establishes $\mathbb{Z}[(1+\sqrt{-d})/2] \simeq \mathcal{O}_K$ for $K = \mathbb{Q}[X]/(X^2-X+(d+1)/4)$, `half_actual_discr` computes $\mathrm{disc}(K) = -d$, and `smallPrime_nonsquare_of_classNumber_one` proves every odd prime $p < (d+1)/4$ satisfies $\neg \mathrm{IsSquare}(-d \bmod p)$ when $h(K)=1$. The strict bound $R = \lfloor d/4 \rfloor < (d+1)/4$ (`strict_inertness`) avoids the $p = (d+1)/4$ split boundary (confirmed on $D=163, p=41$ in [`Phase390FullJetMaximalChart.lean`](../lean/TenthDiscriminant/Phase390FullJetMaximalChart.lean)).
2. **Even chart ($d \equiv 1, 2 \pmod 4$):** `even_classNumber_one_only_one_or_two` rules out $h(K) = 1$ for all squarefree $d > 2$ using the norm-$2$ kernel of `evenOrderResidueTwo` and `EvenMaximalOrder`, leaving $|\mathrm{disc}(K)| = 4d \le 8 < 256^4$.
3. **General field transport:** `exists_squarefree_root_of_totallyComplex_degree_two` constructs a canonical squarefree $d > 0$ from any totally complex degree-2 field $K$ (`antiInvariantProjection` over the non-identity Galois involution), and `NumberField.discr_eq_discr_of_algEquiv` transfers the bound to $|\mathrm{disc}(K)| < 256^4$.

---

## Independent Finite Controls Re-Executed During Audit

All executed cleanly on `43a91c29` (`M`, bounded finite witnesses):

- `node research/phase406/binary_controls.js`: 36,000 translation, 36,000 quotient, 36,000 conjugation checks, plus $D=7, 20$ full Bareiss trace-Gram valuations ($450 \ge 250$ and $259 \ge 116$).
- `node research/phase407/filtration_controls.js`: 1,300 product cases, 12,781 source jet/conjugation checks, 13 negative controls, 25 fold checks, 376,014 subset checks.
- `node research/phase407/exact_capacity.js`: 22,194 small checks + production-scale $t=256$ slice verification ($|Q| = 2,213,154,045$, interpolation margin $+22,720,725$).
- `node research/phase409/odd_gram_controls.js`: full Bareiss determinants for $D=7, p=3$ ($v_3 = 52 \ge 18$) and $D=3, p=5$ ($v_5 = 224 \ge 46$), plus split-prime negative control ($p=3, D=2$).
- `python3 -m unittest research/phase390/test_independent_source_oracle.py`: 13/13 tests OK (matching 6 source-chart vs maximal-order Grams and rejecting enlarged-lattice resampling).

---

## Detailed Findings Ledger

| ID | Severity | Location | Finding |
| :--- | :--- | :--- | :--- |
| `F-01` | `NIT` | `Phase407*.lean`, `Phase408ExactSelection.lean`, `Phase408JointSelectionLog.lean`, `Phase408Field256Candidate.lean` | Module docstrings retain pre-CI wording (`"Candidate Lean source, not a fresh compilation receipt"`, `"uncompiled"`) even though all modules compiled and passed `audit.py` in runs `47762480184` and `48159435135`. |
| `F-02` | `NIT` | `Phase408RowLower256.lean` vs `Phase408Field256Candidate.lean` | `original_source_joint_normalized_lower_256` proves the row-only $256^4$ lower bound in `Phase408RowLower256.lean`, while `original_source_joint_selection_lower_256` re-inlines the same steps with `extraMass` rather than composing via a helper lemma. Both are kernel-checked and use identical constants. |
| `F-03` | `NIT` | `Phase408Geometry256.lean:85`, `Phase408UniformColumnGain.lean:42`, `Phase394WeightedColumnGram.lean:28`, `Phase387QuadraticReality.lean:16` | Non-fatal Lean linter/tactic warnings (`tac1 <;> tac2` and unused section variables) emitted during `lake build` in run `48159435135`. |

---

## Smallest Next Obligations

1. Obtain an **external human mathematician's** semantic review of Seams 1–5 (especially the ordinary-jet Taylor filtration, canonical folding, and maximal-order field chart correspondence) under open [Issue #50](https://github.com/Dojo-1/tenth-discriminant/issues/50).
2. Keep the separate analytic zero-free / Epstein / primitive-character modules explicitly marked `H` (not used by `Threshold256`) until a formal Dedekind-zeta / primitive-character construction closes them.

---

## Addendum — Second-Pass Re-Review (2026-12-09, same target `43a91c29`)

The first-pass text above is preserved unchanged; corrections are recorded here instead of silently rewriting it. This second pass is again an **AI** pass, not an independent human referee (`#50` stays open). Target Lean tree unchanged: `main` head `42ad6096` touched only Markdown (`[skip ci]`).

### What was re-checked against source rather than read from the first pass

1. **Every backticked Lean identifier cited above** was searched for a declaration under `lean/TenthDiscriminant/` (scratch checker; 43 project declarations found). The two not declared in the project are expected: `NumberField.discr_eq_discr_of_algEquiv` is Mathlib, and `EvenMaximalOrder` is a module (`import TenthDiscriminant.EvenMaximalOrder`), not a declaration.
2. **Pins:** `lean/lean-toolchain` is `leanprover/lean4:v4.19.0`; `lean/lakefile.toml` pins Mathlib `rev = "c44e0c8ee63ca166450922a373c7409c5d26b00b"`.
3. **Seam 4, recomputed from the literal hypotheses of `no_scalar_overlap_256`** (lines 104–111 of `Phase408Field256Candidate.lean`), using `log_floor_from_256` ($\log D \ge 22180704/1000000 = 693147/31250$), `log_two_sharp`, $16895455/(625000 D) \le 10^{-5}$, and $R \ge 10^9$: lower $521104829809/31250000000$, upper $20843729/1250000$, gap $11604809/31250000000 > 0$, slope difference $199997/1000000 > 0$. All reproduce exactly.
4. **Seam 1/2 constants:** `cell_error_le_256` states $(1+t^2)/2 \le \frac{977}{500000}t^3$; `rational_cell_gap_256` states $\frac{51}{100}t^6 < \frac{157}{50}(\frac{201523}{500000}t^3)^2$; `log_radius256_factor` states $\log(405001/1000000) \le -90386/100000$; `radius256_capacity` gives $|Q_D| \le 52S$ and $10^9 \le R$; `Tuned.S D = R D / 25`; `fiveWeight p j = ∑ e ∈ Ico 2 7, j/p^e`; the selected prime set is $\{2\} \cup \{3,5\} \cup \{7,\dots,41\}$ (13 primes); `RadialOperator.determinant_one` goes through `Matrix.det_of_lowerTriangular`.
5. **Seam 5 statements:** `strict_inertness` gives `(R D : Int) < (D+1)/4` under `D % 4 = 3`; `smallPrime_nonsquare_of_classNumber_one` requires odd $p < (D+1)/4$; `even_classNumber_one_only_one_or_two` concludes `d = 1 ∨ d = 2`.
6. **CI log of run 48159435135:** no `error:` line outside the temporary negative-control files under `/tmp/`; no `sorry` warning outside `/tmp/` (the two `sorry` warnings are the intended `transitive_incomplete_proof` / `unused_opaque_incomplete` controls).

### Corrections to the first pass

| ID | Severity | Location above | Correction |
| :--- | :--- | :--- | :--- |
| `R2-01` | `SLOPPY` | Seam 2, item 3 | The identity $676S(R-9S) - 17R^2 = (S-t)(191S+17t)$ uses **$t = R - 25S$** (as in `TightRadialSaving.lean` lines 39–42), not the $t = D^{1/4}$ introduced in Seam 1. The notation clash makes the stated identity look false; with $t = R - 25S$ it is an exact polynomial identity (re-checked symbolically and on a finite grid). |
| `R2-02` | `SLOPPY` | Seam 2, item 2 | `count_le_sharp_256` bounds the **padded upper count** `ellipsePaddedUpperCount D (radius256 D) (ellipseVerticalBound …)` by $\frac{519}{1000}D$, not $|Q_D|$ directly; it majorizes $|Q_D|$ and is used only as a row-norm count. The "$\le 4D$" tail is not part of that theorem. |
| `R2-03` | `NIT` | Finding `F-01` | Quoted docstring wording was imprecise. The actual phrases are: `Phase407FoldedColumnTransport` "Candidate Lean source, not a fresh compilation receipt."; `Phase407IntegralCoefficientFiltration` "Candidate Lean source, exact-head compilation required."; `Phase408ExactSelection` "Research candidate; compilation and independent review remain required."; `Phase408JointSelectionLog` "Research source, compilation pending."; `Phase408Field256Candidate` line 185 "Research-target field statement (uncompiled)". The substance of `F-01` stands. |
| `R2-04` | `NIT` | Finding `F-03` | The four listed locations are confirmed warnings but are examples, not the full list: the log has 129 project warning lines across 67 files, including `Phase407IntegralCoefficientFiltration.lean:121` and `:262`, `Phase407FoldedColumnTransport.lean:114`, and `Phase394WeightedColumnGram.lean:51`. All are linter/style warnings. |

Two further points are clarifications rather than errors. Seam 3 item 2 gives full fold weights $2;\,4,\,4D$; the source defines `foldHalfWeight` as $1;\,2,\,2D$, and the global factor $2$ is extracted once (`weightedGram_double_metric`). Seam 1 item 2's "$\frac{2R+S}{D}D$" step is vacuous phrasing; the Lean chain (`Phase408Geometry256.lean` lines 70–100) is $4R \le D$ and $25S \le R$, hence $2R+S \le \frac{51}{100}D$, and after scaling by $t^2$: $(2R+S)t^2 \le \frac{51}{100}t^6 < \frac{157}{50}m^2 < \pi m^2 \le |Q_D|\,t^2$ with $m = \frac{201523}{500000}t^3$ (cell-area bound `ellipsePairs_cell_area_bound`), so $2(R-1)+(S-1) < 2R+S < |Q_D|$.

### Revised verdict

- `FATAL`: **0** (unchanged). `GAP` on the `256⁴` determinant route: **0** (unchanged, relative to Lean 4.19.0, Mathlib `c44e0c8`, and the three permitted axioms).
- `SLOPPY`: **2** new (`R2-01`, `R2-02`), both expository errors in this dossier, not in the Lean development. `NIT`: **3** original plus **2** precision corrections (`R2-03`, `R2-04`).
- Out of scope: PR [#311](https://github.com/Dojo-1/tenth-discriminant/pull/311), opened 2026-12-09T07:11Z after this target, touches only `README.md`, `RESEARCH_NOW.md`, and 25 files under `research/convergence/` (no `lean/` files). It was not reviewed or merged here.

### Smallest next obligation (unchanged)

Independent human semantic reconstruction under [Issue #50](https://github.com/Dojo-1/tenth-discriminant/issues/50). The cheapest concrete check for that referee is the Seam 2 inequality with $t = R - 25S$ and $0 \le t \le S$, plus the fold-weight bookkeeping in Seam 3 item 2.
