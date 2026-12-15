# Phase 444 CI repair — qualified radial sum

2026-12-15. Frozen failed head 6a906f286142e74fb245af8b40bd3cc1eafefc37, run 49548179920, job 152554950412. The earlier radial cast correction succeeded. Phase443 cleanly built and reported AUDIT_OK: 120 logical declarations, 98 theorems, 168 runtime-only auxiliaries excluded. Phase444.derivative_square_le printed only the three permitted axioms. The only underlying new diagnostic is the ambiguous unqualified call radial_sum_lower in normalized_penalty_lower at line 269; the line 275 type mismatch and sorryAx audit rejection are downstream consequences.

The old Phase436 theorem uses q=16 and radialPenalty, while Phase443 uses q=64 and radialLoss. Explicitly qualify Phase443.radial_sum_lower and annotate its exact expected type with M0. No estimates, assumptions, definitions, theorem statements, witness tables or workflows are changed. This is a namespace-resolution repair, not another mathematical extension.

Promotion remains gated by the clean exact-head focused build, all namespace and transitive axiom audits, and existing certificate replays. Phase445 remains staged separately; do not integrate before this gate passes. No Work mode or main write, no new cutoff, one existing capped CI retry. Remaining enterprise CI allowance unverified.
