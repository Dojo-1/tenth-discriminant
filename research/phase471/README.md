# Phase471 — normalized saturation sign obstruction

2026-12-16. Live verification of 97d86c735141049337ee1e907ff77bd0d5e399ea, run 49851321082/job 153611060817: SUCCESS. Both exact instruments replayed, 22 logical declarations and 21 theorems audited; six printed endpoints use only propext, Classical.choice, Quot.sound. P for the cubic and affine identities. Atlas is methodological, not live proof evidence.

For R,p>0 write q=floor(R/p), A=Phase470.saturationSlope, B=Delta(q)-qA. In the saturated regime Delta(S)=AS+B. For positive S, Delta(S)/(R^2 S)=A/R^2+B/(R^2 S). Therefore for T>S the sign of the normalized difference is opposite to B. The unnormalized monotonicity does not imply normalized monotonicity. Exact cross-multiplication S Delta(T)-T Delta(S)=(S-T)B. The new Lean module stages these two consequences without changing the existing divisor or field theorem.

Executed exact BigInt grid R,p=1..365, 133225 cells, using the original clipped valuation and proxy at two successive saturated depths. 95033 negative intercepts, 38191 positive, 1 zero. All cross differences match. In particular R=8,p=2 gives positive intercept and decreasing normalized residual; R=1,p=1 gives negative intercept and increasing normalized residual. These finite controls disprove a universal direction, not a classification of all signs. No statistical independence. No production Gram materialization.

Verified field cutoff remains 198^4 at the separate frozen Phase469 branch. No new threshold, no new Siegel-zero exclusion. New module H pending compilation; no root import, no new CI, no Work mode, main unchanged, remaining CI allowance unverified, independent human review open.
