# Phase 409 — exact-head verification and odd source controls

## Frozen scope
No further numerical contraction, no classification shortcut, no Work mode. Phase408 target: Threshold256.totallyComplex_degree_two_classNumber_one_discriminant_bound_256. Parent candidate 42b87fcbb0319f16e7e1af77377d0b7fbf86e431; the Phase409 controls are at bf4a5cf65bdb5ecd76d6ec9d46143c3df3391861. Main remains unchanged.

## Fresh verified Phase406 receipt
PR #308, head 33cfdb9a79cc4c3fce3b989949b03949efc57660: 28/28 workflows completed successfully. Integrated Lean run 47677708116, job 146171239231. Raw job log identifies checkout merge e425ea69ccdaa6cbc25c2d97e8eff96b2b580f6a into base 4c420f28382908ee26ee077aae6cc796acb81718. GitHub commit records show BOTH merge and exact head tree 430fad2afeda0530521a1657b77e5453d3ffce9f. The log explicitly records module Phase406JointColumnReplacement built at step 6969/7144; binary_joint_row_column_det_dvd and joint_replaced_prime_product_dvd depend on [propext, Classical.choice, Quot.sound]. Build completed successfully; source correspondence, entire logical project constant dependency audit and negative-control gates passed. This checks only the Phase406 conditional theorems, NOT later source quotient, uniform selection, geometry or field endpoint. Independent review #50 remains required.

## Executed independent-representation odd-prime controls
Run: node research/phase409/odd_gram_controls.js
Construct the original ordinary integer jets on all conjugate points, their full trace Gram, its original folded representation, and the unimodular combined basis from binomial expansion (retaining min(r/p,S-1-s)). Check joint row plus column divisibility coordinatewise, construct the residual weighted Gram, compare the original congruence entrywise, and use exact Bareiss for bounded positive Gram determinants. Results:
- D=7, p=3, R=10, S=2, J=10, C=2: 20 rows, 400 congruence entries, row mass 7, I=2, lower valuation 18, actual 52, 106 determinant digits.
- D=3, p=5, R=26, S=2, J=26, C=2: 52 rows, 2704 congruence entries, row mass 21, I=2, lower valuation 46, actual 224, 1117 determinant digits.
- D=7, p=3, R=S=J=10, C=10: 100 rows, 10000 congruence entries, horizontal mass 10, row mass 112, I=10, predicted exponent 244. Determinant deliberately not evaluated for this control; not a positivity claim.
- Split-prime negative control p=3,D=2,z=sqrt(-2): z^3-conj(z)=-z, nondivisible by 3. Inertness is indispensable.
These are finite exact controls, not independently authored or universal proof evidence. D=3,7 are arithmetic test orders; no class-number or classification fact used to claim an improved endpoint. The control geometries need not be production ellipses; the local source theorem permits arbitrary conjugation-stable finite supports.

## Static source corrections
Use the pinned Nat.div_le_of_le_mul orientation j<=P*q rather than j<=q*P, cancel positive capacity via a positive-multiplier inequality, and express binary exponent associativity directly. Replace brittle numeral tactics for the binary low Taylor degrees with explicit definitional targets; expose scalar-map evaluation in the factorial identity. These are source fixes, not a compilation receipt. No new assumptions, metric changes, deleted assertions, audit exemptions or CI workflow changes.

## Verification promotion rule
Submit the full frozen candidate to the existing PR CI after Phase406 completed. Inspect actual checkout tree, exact module builds, endpoint #print axioms and global proof-dependency/source/negative-control receipts. If any compile failure occurs, repair against logs without weakening the statement; if any mathematical/source discrepancy appears, demote and retain the counterexample. No field-theorem promotion before these gates and independent source review. No new analytic exclusion claimed. Preserve Phase404 genus/class-clock baseline, Phase406 common-clock negative result, composite primitive-character transport, Epstein/Dedekind, Hecke/Ihara/conductor/Smith and real-zero exclusion at prior evidence levels.

## Correction to the static cleanup
Pinned Lean v4.19.0 `Init/Data/Nat/Basic.lean` confirms `Nat.le_of_mul_le_mul_left (h : c*a <= c*b) (hc : 0<c) : a<=b`. The original call was correct; the interim replacement by `Nat.mul_le_mul_left hC` was not. Restore the original call immediately; this supersedes head d7d421e6 and its early CI run, without weakening any theorem. The other multiplication-orientation correction is retained. PR #309 remains the sole new verification PR.
