# Phase 442 — local coefficient identity and short derivative transport

2026-12-15. Frozen parent 9f5c5739a68a6c0a675674ac52d5e976d7fbe997. The live Phase440 exact head 7c39086833be65d1e5244c61a3c1053f18dda7b0 remains successful (run 49475771100, both certificate replays and all audits). Public main remains at 7e3964a93f1e7beff98df01c9f030f730e814ff6. No merge, no claim of independent human review.

## Frozen target and promotion rule
Keep the exact ordinary derivative, integer center, radial polynomial and full Gram used by Phase441. Prove the universal stronger coefficient and local short-sector inequality, not the new field cutoff. Failure of any compile/audit/replay keeps the new source at H. One focused capped job, no Work mode, no separate whole-library run. No new threshold below 250^4 proposed. The remaining enterprise balance is not verified.

## Local algebraic bridge
Rather than introduce a probability distribution in Lean, evaluate the ordinary derivative at 1 of X^(r-s)*(X-C(1-h))^s. Its Leibniz expansion is exactly the existing coefficient. Rewrite X-C(1-h)=C(1-h)*(X-C 1)+C h*X and expand the same polynomial. Evaluating each shifted term at 1 retains only the derivative hitting every one of its k vanishing factors. This proves
    C(r,s,j,h) = sum_k choose(s,k)*h^(s-k)*(1-h)^k*(j)_k*(r-k)_(j-k)
for s<=r. Cross-multiplying the falling-factorial ratio avoids zero denominators:
    (j)_k*r^k <= (r)_k*j^k     (j<=r).
Induct on k using (j-k)*r <= (r-k)*j whenever k<j; if k>=j the next left factorial is zero. Split the exact falling factorial (r)_j at k, then multiply by the nonnegative weights. This gives
    C(r,s,j,h) <= (r)_j*(h+(1-h)*j/r)^s
under r>0, s,j<=r and 0<=h<=1. This proof targets the actual coefficient, not an independence approximation. It calls the previously checked private norm transport and tight rounded center in RadialJetMajorant. New lemmas are appended in a nested Phase442 namespace; preceding source declarations are unchanged. The new radial band theorem uses i*S<=64*r and j<S to supply j/r<=64/i, i>=64, on all original derivative columns j<=r.

## Short-row local bridge
For rho<=r, j<=r and j<=J, reuse Phase435.twice_log_desc_ratio_le. Logarithm factorization gives
    2 log((r)_j/rho^j)
      <= 2J log(r/rho) - [2(J-j)log(r/rho)
         + j(j-1)/r + j(j-1)(2j-1)/(6r^2)].
No derivative maximizer or simultaneous maximum is assumed. The j>r case is already zero in the original source; it is deliberately not put inside a logarithm. The new guard lemma verifies rho<=r from i>=11, iS<=64r and 6rho<=S. This is the exact universal LOCAL estimate needed before taking the finite minimum over derivative bands.

## Independent finite controls (M)
Instead of reproducing the same coefficient-expansion formula as the only instrument, enumerate every subset of an r-element population (r=1..12) with s marked elements (s=0..r), four rational h values including 0 and 1, all derivative depths. Weight the marked complement by h and check the observed subset sums against the original coefficient and the sharpened rational upper. Also check the cross-multiplied factorial inequality including k>j, and the crude derivative upper for r<=20, rho<=r, J<=12. These are exact BigInt checks executed in code mode. Counts: 393216 subset visits, 3272 comparisons (1518 strict, 1754 equality), 908 ratio checks, 18109 derivative upper checks. Negative control r=s=j=1, h=1/2 rules out an unconditional h^s multiplier. No claim of independent human validation, production-scale matrix evaluation or local Lean compilation.
    node research/phase442/subset_controls.mjs
The identical function body is exported for the focused CI to replay, alongside the prior Phase441 exact guard and controls.

## Remaining
The new universal local theorems are candidate Lean source until the exact head succeeds. Next: attach the short-row finite minima and the q=64 radial blocks, prove uniform sum >=.029533, re-establish the actual 250-domain guards (including stronger pi lower, S>=39000000, R>=975000000), then the same-source arithmetic lower and field return. The previous positive scalar margin at 250^4 is M; 250^4 remains H. The checked 252^4 theorem and its separate CRT contraction remain P at their frozen head.
