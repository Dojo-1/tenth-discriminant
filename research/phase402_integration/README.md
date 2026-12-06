# Phase 402 — integrated research, NOT a new verified root

This is a research-only integration of separately checked ancestries and the new genus-cone work. Public main remains at 0fa1187974e3cb4a76b40697c01085fb387887cc; no existing PR base or branch was mutated, and no PR was closed. New integrated root has not been built. Source equality is not kernel verification or independent semantic review.

## Actual merge commits

| Merge commit | Incoming source | Scope |
|---|---|---|
| 6e7e6608946da2d582389157f33206898134b143 | eb57d903831de24f5238c44815a148681cc6f9bb | Merge analytic/Hecke/continuum ancestry with Phase377 governance and determinant ancestry 6c47924fbbbf9168913a087dab59012ff10983b8 |
| b07bf281ac6e2da7b31c57b213220b61ea060d6d | #301 41f84954fca5a219658f1055bd09cac053f3a95f | finite653 |
| eaf2bd1aea421a2c2c30217de4c68b8fd4b2fd35 | #293 cf8ab5a38093af4213e0dc422fccd89623895f0b | central sign / finite199 and two odd primes |
| cc6cabd50dc015e388ce983def9daa81148430c6 | #299 ecee3bfc9d94a902e60deeb3fb59ca9f5c50f8d7 | index-two, nested source, multidepth Smith and cubic translation |
| b2bdc253468c12ba1b16ec36066b47042e7c7c53 | main 0fa1187974e3cb4a76b40697c01085fb387887cc | current public snapshot and Phase392 column ledger |
| baec1d4e04960f02bfdda9aa1facf6ed39cee49b | #252 7ca0ff1ce8c12700b1b5350e4db8459728e621a2 | E39 source Gram |
| ca84be3d62f470a4156073d3fc872816c1c4431c | #245 7978ed539b5daae1777228ca42973d9781fc8274 | E40 derivative clocks |
| e3c74781b43c3a56ba55c5f9d712e018e23ca1e0 | #246 70d09413b2c7695c3da5169b36909ad4444c1ae3 | E41 conductor kernel |

Nontruncated recursive trees and three-way merge bases inspected. Root import conflicts resolved by union; first historical status-document conflicts preserved as snapshots. The cubic branch's existing pinned-toolchain repair in lean.yml was carried over; no audit-gate relaxation. All other nonconflicting paths incorporated exactly. No force pushes.

## Source preservation audit at 03f5cb5fb1cb998f81c236c2744505537d66ebdc

| Parent | Exact root CI run (historical) | Lean path comparisons, excluding root | Mismatches |
|---|---:|---:|---:|
| #275 301^4 | 44719166666 | 476 | 0 |
| #287 governance | 44901870478 | 484 | 0 |
| #302 analytic (Phase401 descendant) | 45146808999 | 355 | 0 |
| #301 finite653 | 45064879401 | 352 | 0 |
| #293 finite199 | 45005791626 | 352 | 0 |
| #299 cubic translation | 45046909995 | 353 | 0 |
| #252 E39 | 44635173664 | 368 | 0 |
| #245 E40 | 44550792784 | 366 | 0 |
| #246 E41 | 44552011707 | 359 | 0 |

All listed runs completed success at the original checked heads, not at this merge. Path counts overlap. Zero mismatches in gate files and pinned toolchain files. GitHub compare confirms #275 head is an ancestor. There are 487 project module files, 381 direct import occurrences (380 unique), and zero missing direct project imports. This is not a transitive import-coverage audit. No Lean/Lake build or new CI run.

New [genus-character interval work](../phase402_genus/README.md): 216 fields, 11520 coefficient checks, 648 rational lower bounds, 647 improve, 198 improve on single-moment floor, zero positive; numeric 384 interval checks and 36 global checks. Both executed Python blob hashes match the repository. Local audit manifest validator 0 errors, 0 warnings.

## Remain separate

- #304 Phase393 288^4: uncompiled actual-field candidate.
- #305 Phase394: uncompiled joint row/column and shifted-residue candidate.
- #303 Phase390: current repaired audit harness not rerun.
- #231 and other older stacked drafts: not individually promoted or closed. The integration records checked heads and ancestry, not a blanket review of every open PR.
- Actual-field primitive quadratic character construction, analytic Epstein/Dedekind/theta continuation and general zero exclusion remain open proof interfaces.
- Independent human semantic reconstruction #50 remains outstanding.

Next gate: fresh exact-head integrated root Lean/source/axiom/negative-control checks; separate candidate verification for #304/#305; independent source-level analytic review. Do not merge this combined tree to main merely on historical source receipts.
