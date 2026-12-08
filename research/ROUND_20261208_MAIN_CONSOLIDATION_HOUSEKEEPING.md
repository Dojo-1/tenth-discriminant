# Round 2026-12-08 — Main consolidation and 47-PR housekeeping

Date: 2026-12-08 · Requested consolidation of 47 open PRs into `main` using normal `--no-ff` merge commits (`d199e242` before this documentation commit) and open-PR bookkeeping.

## 1. Summary and evidence status

**Integrated into `main` via normal merges (45 PRs):**

- **`P` (checked encoded theorem, `256⁴` actual-field bound):** [PR #309](https://github.com/Dojo-1/tenth-discriminant/pull/309) at head `7b5cb9132a915b32b21e0b34525b1fd103685b52` (`Phase407–419`), which includes [PR #308](https://github.com/Dojo-1/tenth-discriminant/pull/308) (`33cfdb9a`) and 38 earlier open research PR heads in its direct git ancestry, passed all 30 GitHub Actions workflows including the full-root `Lean proof checks` ([run 47762480184](https://github.com/Dojo-1/tenth-discriminant/actions/runs/47762480184), job `146439945634`):
  - `verify_sources.py`: `PASS: source digest and all 250 interval pairs match the Lean recurrence.`
  - `lake build`: 7,154 build targets completed (`Phase408Field256Candidate.lean`, `Threshold256.totallyComplex_degree_two_classNumber_one_discriminant_bound_256`).
  - `audit.py`: `AUDIT_OK TenthDiscriminant: 9916 logical declarations; 8306 theorems; 18560 runtime-only auxiliaries excluded`, depending solely on `[propext, Classical.choice, Quot.sound]`.
  - `negative_controls.py`: all negative-control families passed.
- **`P` / `M` / `R` (4 verified sibling PR heads merged right after `#309`):**
  - `#241` (`8f04f52d`): Lean files and imports already byte-identical in `#309`.
  - `#274` (`ac8123f9`): Lean modules (`Phase362Dimensions301`, `Phase363Lower301`, `Phase363JointLower301`) already byte-identical in `#309`; merged `.github/workflows/phase363-original-joint-lower301.yml` and `research/PHASE363_301_ORIGINAL_JOINT_LOWER_PREREG.md`.
  - `#231` (`07598ab6`): `lean/TenthDiscriminant/E30AdicPersistence.lean` and `research/E30_ADIC_PERSISTENCE.md`, whose Lean source matches exact-head root-audited `#271` head `93af5521` ([run 44713605093](https://github.com/Dojo-1/tenth-discriminant/actions/runs/44713605093)) byte-for-byte; imported in `lean/TenthDiscriminant.lean`.
  - `#242` (`33260f1e`): `lean/TenthDiscriminant/E42AllOriginalMaximalMinors.lean` and `research/E42_SOURCE_ALL_MINORS_TWO_PRIMES.md`, whose Lean source matches exact-head root-audited `#247` head `df867b0d` ([run 44553143395](https://github.com/Dojo-1/tenth-discriminant/actions/runs/44553143395)) byte-for-byte; imported in `lean/TenthDiscriminant.lean`.
  - **Verification gap on the combined merge head:** adding `E30AdicPersistence` and `E42AllOriginalMaximalMinors` into `lean/TenthDiscriminant.lean` passed `verify_sources.py`, `project_coverage` import closure, and forbidden-token scans locally, and now awaits the post-merge `main` GitHub Actions `Lean proof checks` run for a full combined-head compilation receipt.

**Retained open as uncompiled `[skip ci]` drafts (2 PRs, not merged):**

- `#303` (`66111232`): `Phase390` maximal-order audit harness repair — `[skip ci]`, no compiled Lean receipt on repaired head (`H` / unverified).
- `#304` (`b615340b`): `Phase393` direct thin-Gram `288⁴` field candidate — `[skip ci]`, four Lean modules uncompiled (`H`).

## 2. Preserved failed-proof provenance before repair

- On PR `#309` (`256⁴`), earlier proof elaboration failures prior to repair remain recorded in git history and repair notes (`research/phase410/CI_REPAIR.md` through `research/phase419/CI_REPAIR.md`):
  - `3d8a1496` ([run 47687964183](https://github.com/Dojo-1/tenth-discriminant/actions/runs/47687964183)) — `Phase407IntegralCoefficientFiltration` and `Phase408DirectUpper256` elaboration errors.
  - `14ac0c2d` ([run 47691586905](https://github.com/Dojo-1/tenth-discriminant/actions/runs/47691586905)) — `Phase407FoldedColumnTransport` finite-sum binding and cast errors.
  - `af20027e` ([run 47696368745](https://github.com/Dojo-1/tenth-discriminant/actions/runs/47696368745)) — `Phase407FoldedColumnTransport` residual `Fin`/`Finset` sum rewrites.
  - `a1399995` ([run 47701836473](https://github.com/Dojo-1/tenth-discriminant/actions/runs/47701836473)) — `Phase408ExactSelection` summation precedence syntax error.
  - `32405732` ([run 47710422682](https://github.com/Dojo-1/tenth-discriminant/actions/runs/47710422682)) — `Phase408UniformColumnGain` distributivity and 200k-heartbeat timeout in `finite_column_scalar`.
  - `5336485b` ([run 47719666812](https://github.com/Dojo-1/tenth-discriminant/actions/runs/47719666812)) — `Phase408UniformColumnGain` remaining `5/R` normalization and `Real`-cast timeout before moving the thirteen prime numerators to `Nat`.
- On `#281`–`#286` (governance chain `Phase371`–`Phase376`): red `Lean proof checks` runs ([44809426623](https://github.com/Dojo-1/tenth-discriminant/actions/runs/44809426623) through [44900795338](https://github.com/Dojo-1/tenth-discriminant/actions/runs/44900795338)) caught unimported modules (`UNAUDITED_PROJECT_MODULES`); reconciled without bypassing the gate in `#287` (`6c47924f`, [run 44901870478](https://github.com/Dojo-1/tenth-discriminant/actions/runs/44901870478)).

## 3. Complete triage of all 47 open PRs

| PR | Head SHA | Branch | Lean CI / provenance | Label | Action |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `#229` | `969928db` | `research/e24-arithmetic-worldlet-transport` | PASS ([44297628744](https://github.com/Dojo-1/tenth-discriminant/actions/runs/44297628744)) + `#309` ancestor | `P` | Merged via `#309` |
| `#230` | `e175016c` | `research/e28-conductor-residue-fiber` | PASS ([44510214288](https://github.com/Dojo-1/tenth-discriminant/actions/runs/44510214288)) + `#309` ancestor | `P` | Retargeted to `main`; merged via `#309` |
| `#231` | `07598ab6` | `research/e29-local-unit-and-kernel-tower` | `[skip ci]` docs over PASS `#271` ([44713605093](https://github.com/Dojo-1/tenth-discriminant/actions/runs/44713605093)) | `P` (modulo combined `main` CI) | Retargeted; merged `--no-ff` + root import |
| `#232` | `952deb8b` | `research/phase350-307-root-audit-repair` | PASS ([44713727924](https://github.com/Dojo-1/tenth-discriminant/actions/runs/44713727924)) + `#309` ancestor | `P` (`307⁴` predecessor) | Retargeted; merged via `#309` |
| `#239` | `102e76fa` | `research/e34-source-gram-prime-factor-gate` | PASS ([44540838067](https://github.com/Dojo-1/tenth-discriminant/actions/runs/44540838067)) + `#309` ancestor | `P` | Retargeted; merged via `#309` |
| `#240` | `b59143e4` | `research/e35-original-ordinary-jet-row-cert` | PASS ([44542175916](https://github.com/Dojo-1/tenth-discriminant/actions/runs/44542175916)) + `#309` ancestor | `P` | Retargeted; merged via `#309` |
| `#241` | `8f04f52d` | `research/e36-unimodular-moving-row-frame` | PASS ([44708581025](https://github.com/Dojo-1/tenth-discriminant/actions/runs/44708581025)), files in `#309` | `P` | Retargeted; merged `--no-ff` |
| `#242` | `33260f1e` | `research/e37-general-unimodular-gram-certificate` | Merge of PASS `#247` ([44553143395](https://github.com/Dojo-1/tenth-discriminant/actions/runs/44553143395)) | `P` (modulo combined `main` CI) | Retargeted; merged `--no-ff` + root import |
| `#243` | `a03b5b79` | `research/e38-jet-clock-valuation-oracle` | PASS ([44548101772](https://github.com/Dojo-1/tenth-discriminant/actions/runs/44548101772)) + `#309` ancestor | `M` | Retargeted; merged via `#309` |
| `#245` | `7978ed53` | `research/e40-clock-filter-three-row-lean` | PASS ([44550792784](https://github.com/Dojo-1/tenth-discriminant/actions/runs/44550792784)) + `#309` ancestor | `P` | Retargeted; merged via `#309` |
| `#246` | `70d09413` | `research/e41-universal-conductor-kernel-transition` | PASS ([44552011707](https://github.com/Dojo-1/tenth-discriminant/actions/runs/44552011707)) + `#309` ancestor | `P` | Retargeted; merged via `#309` |
| `#252` | `7ca0ff1c` | `research/e39-original-two-point-separation` | PASS ([44635173664](https://github.com/Dojo-1/tenth-discriminant/actions/runs/44635173664)) + `#309` ancestor | `P` | Retargeted; merged via `#309` |
| `#272` | `e7e6919d` | `research/phase362-301-original-gram-upper` | PASS ([44714278019](https://github.com/Dojo-1/tenth-discriminant/actions/runs/44714278019)) + `#309` ancestor | `P` | Retargeted; merged via `#309` |
| `#274` | `ac8123f9` | `research/phase363-301-original-joint-lower` | PASS ([44715550007](https://github.com/Dojo-1/tenth-discriminant/actions/runs/44715550007)), Lean files in `#309` | `P` | Retargeted; merged `--no-ff` |
| `#275` | `c86f31b2` | `research/phase364-301-same-gram-integration` | PASS ([44719166666](https://github.com/Dojo-1/tenth-discriminant/actions/runs/44719166666)) + `#309` ancestor | `P` (`301⁴` predecessor) | Retargeted; merged via `#309` |
| `#276` | `7921a4ed` | `research/phase365-prolog-adversarial-obstructions` | PASS ([44721349786](https://github.com/Dojo-1/tenth-discriminant/actions/runs/44721349786)) + `#309` ancestor | `M`/`S` | Retargeted; merged via `#309` |
| `#277` | `e93de332` | `research/phase366-original-observation-clock-psd` | PASS ([44732676645](https://github.com/Dojo-1/tenth-discriminant/actions/runs/44732676645)) + `#309` ancestor | `P` | Retargeted; merged via `#309` |
| `#278` | `9a958cee` | `research/phase367-source-exact-evaluation-factorization` | PASS ([44753407784](https://github.com/Dojo-1/tenth-discriminant/actions/runs/44753407784)) + `#309` ancestor | `P`/`M` | Retargeted; merged via `#309` |
| `#279` | `b497d7a2` | `research/phase368-polycosmic-adversarial-bandit` | PASS ([44774465183](https://github.com/Dojo-1/tenth-discriminant/actions/runs/44774465183)) + `#309` ancestor | `S` | Retargeted; merged via `#309` |
| `#280` | `b6065303` | `research/phase370-provenance-bound-evidence` | PASS ([44800955069](https://github.com/Dojo-1/tenth-discriminant/actions/runs/44800955069)) + `#309` ancestor | `S` | Retargeted; merged via `#309` |
| `#281` | `b07bb172` | `research/phase371-causal-receipt-state-machine` | FAIL ([44809426623](https://github.com/Dojo-1/tenth-discriminant/actions/runs/44809426623)), reconciled in `#287` | `R` -> `P` via `#287` | Retargeted; merged via `#309` |
| `#282` | `5e5d9f2b` | `research/phase372-attempt-identity-and-anti-recirculation` | FAIL ([44814932095](https://github.com/Dojo-1/tenth-discriminant/actions/runs/44814932095)), reconciled in `#287` | `R` -> `P` via `#287` | Retargeted; merged via `#309` |
| `#283` | `f38fb25e` | `research/phase373-clock-authority-square` | FAIL ([44817428894](https://github.com/Dojo-1/tenth-discriminant/actions/runs/44817428894)), reconciled in `#287` | `R` -> `P` via `#287` | Retargeted; merged via `#309` |
| `#284` | `2d855c09` | `research/phase374-manifest-refinement` | FAIL ([44820722087](https://github.com/Dojo-1/tenth-discriminant/actions/runs/44820722087)), reconciled in `#287` | `R` -> `P` via `#287` | Retargeted; merged via `#309` |
| `#285` | `e2ea3fa3` | `research/phase375-versioned-policy-transport` | FAIL ([44822330911](https://github.com/Dojo-1/tenth-discriminant/actions/runs/44822330911)), reconciled in `#287` | `R` -> `P` via `#287` | Retargeted; merged via `#309` |
| `#286` | `94ba275e` | `research/phase376-independent-witness-revocation` | FAIL ([44900795338](https://github.com/Dojo-1/tenth-discriminant/actions/runs/44900795338)), reconciled in `#287` | `R` -> `P` via `#287` | Retargeted; merged via `#309` |
| `#287` | `6c47924f` | `research/phase377-root-proof-audit-reconciliation` | PASS ([44901870478](https://github.com/Dojo-1/tenth-discriminant/actions/runs/44901870478)) + `#309` ancestor | `P` | Retargeted; merged via `#309` |
| `#288` | `b2b5df41` | `research/phase378-tao-masullo-zero-free-1024` | PASS ([44942971109](https://github.com/Dojo-1/tenth-discriminant/actions/runs/44942971109)) + `#309` ancestor | `S`/`H` | Merged via `#309` |
| `#289` | `a11bfcad` | `research/phase379-tao-652-multiline` | PASS ([44946215320](https://github.com/Dojo-1/tenth-discriminant/actions/runs/44946215320)) + `#309` ancestor | `M`/`H` | Retargeted; merged via `#309` |
| `#290` | `348c70b5` | `research/phase380-grh199-gram-radical` | PASS ([44947771834](https://github.com/Dojo-1/tenth-discriminant/actions/runs/44947771834)) + `#309` ancestor | `M`/`H` | Retargeted; merged via `#309` |
| `#291` | `d55032d6` | `research/phase381-central-epstein-density-inertia` | PASS ([44954722803](https://github.com/Dojo-1/tenth-discriminant/actions/runs/44954722803)) + `#309` ancestor | `M`/`H` | Retargeted; merged via `#309` |
| `#292` | `c2f3fa57` | `research/phase382-three-prime-finite-sieve` | PASS ([44958250467](https://github.com/Dojo-1/tenth-discriminant/actions/runs/44958250467)) + `#309` ancestor | `M`/`H` | Retargeted; merged via `#309` |
| `#293` | `cf8ab5a3` | `research/phase383-two-odd-primes-source-lean` | PASS ([45005791626](https://github.com/Dojo-1/tenth-discriminant/actions/runs/45005791626)) + `#309` ancestor | `P` (conditional finite) | Retargeted; merged via `#309` |
| `#294` | `26f6553a` | `research/phase384-index-two-source-maximal-order` | PASS ([45007709750](https://github.com/Dojo-1/tenth-discriminant/actions/runs/45007709750)) + `#309` ancestor | `P` | Merged via `#309` |
| `#295` | `1dcd634b` | `research/phase385-residual-smith-observation` | PASS ([45010514378](https://github.com/Dojo-1/tenth-discriminant/actions/runs/45010514378)) + `#309` ancestor | `M` | Retargeted; merged via `#309` |
| `#296` | `226e400e` | `research/phase386-quotient-jet-modp2-residue-rank` | PASS ([45012068351](https://github.com/Dojo-1/tenth-discriminant/actions/runs/45012068351)) + `#309` ancestor | `M`/`H` | Retargeted; merged via `#309` |
| `#297` | `35658128` | `research/phase387-multidepth-residue-smith` | PASS ([45016280948](https://github.com/Dojo-1/tenth-discriminant/actions/runs/45016280948)) + `#309` ancestor | `M` | Retargeted; merged via `#309` |
| `#298` | `8e1e38da` | `research/phase388-jet3-bockstein-space` | PASS ([45035985561](https://github.com/Dojo-1/tenth-discriminant/actions/runs/45035985561)) + `#309` ancestor | `M` | Retargeted; merged via `#309` |
| `#299` | `ecee3bfc` | `research/phase389-cubic-translation-lean` | PASS ([45046909995](https://github.com/Dojo-1/tenth-discriminant/actions/runs/45046909995)) + `#309` ancestor | `P` (`F_3` cubic law) | Retargeted; merged via `#309` |
| `#300` | `53023297` | `research/phase380-split-prime-finite-gate` | PASS ([45061566873](https://github.com/Dojo-1/tenth-discriminant/actions/runs/45061566873)) + `#309` ancestor | `M` | Retargeted; merged via `#309` |
| `#301` | `41f84954` | `research/phase381-lean-finite653` | PASS ([45064879401](https://github.com/Dojo-1/tenth-discriminant/actions/runs/45064879401)) + `#309` ancestor | `P` (conditional finite) | Retargeted; merged via `#309` |
| `#302` | `58182c96` | `research/phase382-zf-three-quarters-295` | PASS ([45146808999](https://github.com/Dojo-1/tenth-discriminant/actions/runs/45146808999)) + `#309` ancestor | `P`/`H` (reflection proved; character/Epstein open) | Retargeted; merged via `#309` |
| `#303` | `66111232` | `audit/phase390-original-gram-maximal-order` | None (`[skip ci]` harness repair) | `R`/`H` | **Kept open as draft** |
| `#304` | `b615340b` | `research/phase393-direct-thin-288` | None (`[skip ci]`, uncompiled `288⁴`) | `H` | **Kept open as draft** |
| `#305` | `fa9aca41` | `research/phase394-joint-weighted-column-bridge` | PASS ([47669318531](https://github.com/Dojo-1/tenth-discriminant/actions/runs/47669318531)) + `#309` ancestor | `P` (generic lemma + conditional source) | Retargeted; merged via `#309` |
| `#308` | `33cfdb9a` | `research/phase405-matched-radius-multiray` | PASS ([47677708116](https://github.com/Dojo-1/tenth-discriminant/actions/runs/47677708116)) + `#309` ancestor | `P`/`M` | Retargeted; merged via `#309` |
| `#309` | `7b5cb913` | `research/phase407-integral-filtration` | PASS ([47762480184](https://github.com/Dojo-1/tenth-discriminant/actions/runs/47762480184)) — 30/30 checks | `P` (`256⁴` actual field) | Retargeted; merged `--no-ff` |

## 4. What does not follow, and smallest next verification gate

1. **No independent human referee sign-off:** Passing Lean 4.19.0 kernel checks and `audit.py` establishes consistency relative to the encoded definitions and `[propext, Classical.choice, Quot.sound]`; [Issue #50](https://github.com/Dojo-1/tenth-discriminant/issues/50) (human semantic reconstruction of original jets, trace Gram, prime divisibility, Hadamard majorant, and odd/even maximal-order field return) and [Issue #51](https://github.com/Dojo-1/tenth-discriminant/issues/51) (cross-method alignment) remain open.
2. **No new classification or unconditional zero-free theorem:** The analytic lines (`#288`–`#293`, `#300`–`#302`, `Phase403` `#307`, `Phase404`–`#406` multiray negative controls) leave the primitive field-character map, Dedekind zeta factorization, and unconditional Epstein central positivity open (`H`).
3. **Smallest next verification obligation:** Confirm post-merge `main` GitHub Actions `Lean proof checks` passes on the combined import graph (`#309` + `E30AdicPersistence` + `E42AllOriginalMaximalMinors`), and separately run exact-head CI on uncompiled drafts `#303` and `#304` if either is to be evaluated.
