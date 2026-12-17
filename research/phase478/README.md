# Phase 478 • Conditional scalar transition

Lean run 50000554686 at aecfb1bbd3e0e8306b25ba408b077c21d36784af
verified Phase476.prime_tail, determinant_mass and budget_gain with
propext, Classical.choice and Quot.sound. The last theorem compares to
the unclipped old tail. The gain must be introduced at that step.

The independent aspect branch at 42298c32428cc14d9e5fcdf5bc5174bd5e6e352f
provides Phase461.scalar_collision_198. Assume its two scalar envelopes
remain available with the same constants and the lower envelope gains
8075/1000000. The lower minus upper difference increases with log D.
At D = 196^4 it exceeds 832596 × 10^(-9). At 195^4 it is negative.

Run python3 research/phase478/screen.py. The replay splits log k into
7 log 2 + log(k/128), then bounds each log x by the first 16 terms
of 2 atanh((x−1)/(x+1)) and a geometric remainder. Output endpoints
are rounded outwards in billionths.

This is a scalar test only. At 196^4, R = 368947264 and S = 13176688.
Phase461.original_source_lower uses R ≥ 384238404. Phase463 also uses
S ≥ 13722800. Recheck the horizontal and column estimates, radius,
capacity and upper estimates at the new dimensions. Strengthen the
Phase452.correctedMass_le_exactOdd step using budget_gain before
passing the gain through the log comparison. No field cutoff changes.
