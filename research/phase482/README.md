# Phase 482 • Candidate determinant cutoff at 196⁴

Apply to Dojo-1/tenth-discriminant at d858a9c3c9b2bee6928f64853a8fefc10aeeae97.
The candidate adapts the aspect-28 proofs from 42298c32428cc14d9e5fcdf5bc5174bd5e6e352f.
Phase460 is copied unchanged. Phases 479–482 adapt Phases 461–464.

The arithmetic step adds the Phase476 gain at the unclipped tail exactly once.
The revised lower dimension guards are 368947264 and 13176688. The radius is
ceil(0.40412 D^(3/4)). The upper count uses π ≤ 3.141593 and the lower count
uses π ≥ 3.14159. The conservative log floor 21.112 leaves a scalar margin
369207/500000000. The separate bounded classification step follows the
determinant cutoff in the candidate proof.

Run these commands from the repository root with the pinned Lean dependencies.

    python3 research/phase482/check.py | diff -u research/phase482/receipt.json -
    cd lean
    lake build TenthDiscriminant.Phase482Field196Candidate

The Python replay checks numerical inequalities. Only a successful Lean
build and axiom audit can certify this proposed field theorem. The workflow
targets research/phase467-cubic-residual. The verified baseline remains 198⁴.
