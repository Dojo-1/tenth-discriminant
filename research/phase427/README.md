# Phase 427 — spectral moment constraints and finite universal character arc

Parent Phase426 7f05c256549ded65135c036a78c5242a6bd3b711. Formal head 7b5cb9132a915b32b21e0b34525b1fd103685b52 unchanged; prior verification run 47762480184 remains the evidence floor, not a fresh run. No Work mode, additional CI or main write. See THEOREM.md for the paper-level derivations.

## Surviving advances
Eventual Liouville positivity implies a complete family of positive-semidefinite critical-residue moment matrices. Local spectral packing and nonresonant Toeplitz bounds follow; an l1 bound additionally follows under LI. Shifted positive kernels give oscillation inequalities for liminf and limsup of Delta_lambda(theta)/theta^(5/2), including divergent two-sided oscillations if RH or simplicity fails. Neither is claimed to fail. The exact gamma weight has cubic decay but the reciprocal zeta derivative remains the controlling tail uncertainty. An O(T) negative discrete moment assumption would yield an l1 tail estimate, not a pointwise asymptotic by itself. Independent review and Lean formalization remain outstanding.

## Executed finite controls
Directed arc instrument preregistered in PROTOCOL.md: inner [0,1/256] at N=16384, scale 10^20, target -10^-8, 95 nodes, 48 leaves, minimum lower scaled -985175886989. Eight outer shells pass with minimum 2965127905614 scaled; 92 nodes, 50 leaves. 16384 lambda divisor identities; hostile nonmultiplicative upper bound -443988506393595375/10^20. All real ternary completely multiplicative functions with f(1)=1 therefore have uniform positive margin >=2402627905614/10^20 away from angles within 1/256 of 2*pi*Z. This transport is unconditional apart from the finite arithmetic certificate; the P2 interpretation uses classical Fourier identification. The critical unresolved limit remains theta->0; the entire period is covered for d<=1608 by the exact local formula, and only the narrow boundary strips remain for larger conductors. No broader zero-free theorem. Source function body executed directly and exported; Node wrapper not separately run.

Residue diagnostic: first 24 zeros, mpmath at 42 decimal digits; derivative comparison by centered secant with step 10^-12, closed-form gamma modulus cross-check. All outputs approximate; no interval root isolation, no independent zeta library, no certification of high-zero derivative bounds. Maximum normalized residue .004662640642799859; double finite absolute sum .011515538554867968, not an infinite sum. First-three star least eigenvalue .9953159236300583 (uses classical first-zero separation). The synthetic exact scaled matrix in moment_hostile.mjs has pairwise magnitudes 3/5 and positive 3-by-3 star determinant 35 in scale 5, but negative full-grid quadratic form -4; this kills any inference from only pairwise and star tests to full PSD. The actual residue computation did not violate the necessary constraints considered. Numerical single-zero oscillation endpoints approximately .22779316 and .22992735, not rigorous decimal enclosures. No sign proof.

Reproduce:
    node research/phase427/uniform_arc.mjs
    python research/phase427/residue_probe.py
    node research/phase427/moment_hostile.mjs

The residue receipt is a direct transcription of the executed output; decimal strings preserve displayed precision. Exact arithmetic and numerical diagnostics are separate evidence classes. Further priority: actual conductor-strip verification and independent review of the Mellin bridge; do not make a new global maximum assumption in the determinant argument.
