# Phase 410 — first integrated CI diagnostics and targeted source repairs

Frozen target: 256^4. Work mode off. No threshold contraction, classification shortcut, main merge, audit exemptions or workflow changes.

## Verified CI receipt, failed integration retained

PR #309 exact head 3d8a1496e69f4dfc0d40915b0d7f6bb4167032a2; merge tree identity recorded in Phase409. Integrated run 47687964183, job 146203823298. 27/28 successful; Lean failed at Build exact statements, after source correspondence passed. Subsequent dependency/negative-control steps skipped. The raw log names exactly two failed modules: Phase407IntegralCoefficientFiltration and Phase408DirectUpper256. Four errors:
- Phase407IntegralCoefficientFiltration lines 113 and 123: change failed because the Nat-cast base and truncated exponent (1 - 0/2 or 1 - 1/2) are not definitionally identical to the numeral target.
- line 261: residual polynomial equality after map_mul/map_pow and ring; one side retains (C u)^l while the other retains C(u^l).
- Phase408DirectUpper256 line 63: invalid named parameter R to Nat.cast_nonneg.

Repairs: explicit exact Nat exponent rewrites, then pow_one and the existing numeral-cast simplification; use simp only [map_mul,map_pow] recursively on the full polynomial equality before ring; prove (0:Real)<=D by exact_mod_cast of Nat.zero_le D rather than an invalid named parameter. No theorem statements changed. These are log-directed source patches, not yet validated by a new Lean build.

Successful builds at this exact prior tree: Phase408Guards256 (7146/7154), Phase408RowLower256 (7147/7154), Phase408Geometry256 (7148/7154). The named guard, row lower, ellipse interpolation, positivity, nonzero, real Gram Hadamard and rational margin axioms printed standard propext, Classical.choice, Quot.sound. In failed Phase407 module, budget_mul, factorial_fiveWeight_dvd and odd_original_joint_jet_dvd printed those same permitted axioms. The binary theorem printed sorryAx due to failed tactic; do not credit it. normalized_upper_256 itself printed standard axioms, but the full thin_original_gram_upper_256 printed sorryAx due to failed auxiliary cast proof. Downstream fold/selection/endpoint not reached. Prior Phase406 conditional bridges remain fully verified, no promotion of the later endpoint.

## Other research fibres

Separate branch research/phase410-anchor-clocks at e6f937311f96dc32d3fe424870f8f9ce361b68f3 preserves the independently clocked, short-product constrained multi-ray analysis. See its ledger for the negative result, and Phase404 baseline. No analytic real-zero exclusion, no actual-field character/analytic bridge promotion. All previous Hecke, Ihara, genus, conductor and Smith lines remain intact. Do not mix the analytic branch with proof verification unless reviewed separately.

## Next gate

Retest PR #309 using existing CI. Inspect exact tree, actual diagnostic locations, endpoint and source/fidelity gates, and all permitted-axiom and negative-control receipts. Independent review #50 remains mandatory. The arithmetic bound remains a candidate; no fresh proof receipt is asserted by this commit.
