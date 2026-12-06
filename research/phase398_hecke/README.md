# Phase 398 — Conductor Simultaneum and analytic return

Parent dfb5aae8bb6d36e60fb675cd398197a1553abc2e. Research-only, AI-assisted. No main modifications, new Lean build, proof promotion or CI requested. The five user-supplied sources are external inputs, not redistributed. Their SHA-256 identifiers and locally observed counts are recorded in execution_summary.json.

## Arithmetic and simultaneous fibers

K=Q(sqrt(-31)), D=-31. C_f=Pic(Z+f O_K), order discriminant -31*f^2, not a new field discriminant. For p prime, extension pi:C_{fp}->C_f is surjective, uniform fiber size m=p-chi_D(p) if p does not divide f and m=p otherwise (units are +/-1 at every level). Hecke descent gives pullback D_p(v)=v composed with pi. Its Hilbert adjoint sums on the fibers, D_p^*D_p=m I. Normalized V_p=D_p/sqrt(m) is isometric with V_p^*V_p=I; the zero horizontal operator at an inert prime is not zero vertical transport. This is a new extension of the model, not the behavior already implemented by the supplied horizontal Cognifold.

For pairwise distinct primes P, CRT on local ring-class kernels, and constant unit group, identifies C_{f product P} with the fiber product of C_{fp} over C_f. The kernel of C_g->C_1 is the product over prime powers dividing g of (O_K/p^e O_K)^*/(Z/p^e Z)^*. The kernel of each relative extension is the corresponding local factor quotient. Equal-base lifts exist because the independent kernels have product order and the full simultaneous map is injective. For a finite prime family, average along the p-fiber E_p=V_p V_p^*. These orthogonal projections commute. The sectors Pi_S=product_{p in S}(I-E_p) product_{p not in S}E_p are pairwise orthogonal and sum to I. dim Pi_S=|C_f| product_{p in S}(m_p-1). The f=105 cube has 288 classes, 135 in the all-three sector. The actual vector r_Q(47)/2 has squared norm 2 and squared norm 11/12 in this sector. Every marginal over a nonempty omitted coordinate kills that component. No novelty or speed claim. f=210 adds a trivial prime-2 coordinate at conductor 1; f=12 over f=2 tests nontrivial repeated-prime descent.

A continuous multi-clock model can use selfadjoint H(lambda)=sum_{S subset P} lambda_S Pi_S, U(t,lambda)=sum_S exp(-it lambda_S) Pi_S. This is a joint phase field with independently tunable all-order sector phases. A moving unitary frame B(lambda,t) conjugates all projectors and transports the state; the time generator includes -i B^* dB/dt. Elementary construction/design, not a physical quantum model, demonstrated computational advantage or nontrivial gerbe realization.

## Analytic return

Let Z_f^{(f)}(s) count integral invertible ideals of O_f prime to f, indexed by C_f, weighted by N(I)^(-s); initially Re(s)>1. It is not the unrestricted Epstein vector. Extension/contraction to O_K preserves norms and respects class extension pi_f. Therefore pi_{f,*} Z_f^{(f)} equals Z_1 with all prime ideals over p|f removed.

On C[Cl(K)] let R_g denote translation by class g and H_p be sum of R_g over prime ideals above p of norm p. For x=p^(-s), M_p(s)=I-x H_p+chi_D(p)x^2 I. Split: (I-x R_g)(I-x R_{g^-1}); inert: (1-x^2)I; ramified: I-x R_g, g^2=1. These factors commute and are invertible for Re(s)>0, by finite unitary class translations and |x|<1. Hence

    pi_{f,*} Z_f^{(f)}(s) = product_{p|f} M_p(s) Z_1(s).

The identity follows from classical Euler factorization plus ideal extension in the convergence domain and continues meromorphically using classical partial zeta continuation. For real s>0 the factors are positive definite. The augmentation eigenvalue (1-p^-s)(1-chi_D(p)p^-s)>0 preserves signs and zero multiplicities on real 0<s<1; via zeta_K=zeta L, finite conductor restriction cannot remove an existing exceptional Dirichlet zero. Each inherited Fourier component retains zeros in Re(s)>0 away from poles; new ring-class characters are distinct objects. No new zero-exclusion or discriminant bound. The hostile norm-9 test at f=3 rejects omitting coprimality. Each distinct p Euler factor is removed once, including at repeated prime powers.

## L37 source audit

Original CognifoldVec is Fin n -> R, with Mathlib finite Pi sup norm. The HTML mean-zero projection is orthogonal/contractive in the Euclidean norm but not in sup norm: (1,-1,-1) -> (4/3,-2/3,-2/3). On the mean-zero subspace it is the identity. Use EuclideanSpace R (Fin n) for the intended Hilbert model or specify the chosen norm. The global hcp in adiabatic_invariant_preserved forces cp.proj=id by isometry+idempotence; local nonzero projected output suffices for step success by definition, not an adiabatic theorem. stratum_lifting_conjecture concludes True. L37_LocalPatch.lean is an uncompiled candidate companion, not in the tenth-discriminant Lean root. Ramified p=31 horizontal operator is I, not an unramified 2I/-I/0 case. Life restart/mode flip is a convention, and Chebotarev marginals alone do not imply independent Bernoulli run lengths. No rendering, topology or equidistribution validation.

## Reproduction

    python research/phase398_hecke/hecke_weave.py
    python research/phase398_hecke/source_replay.py /path/to/five/original/uploads

Python 3.13.5, Node 22.16.0. Direct reduced-form enumeration and independent ascent formula; 23 conductors, 1419 forms, 3498 parent extensions, 3498 descent/return cases, 3426 commuting ascents, 1152 fiber-size comparisons; 2208 class vectors, 70701 local coefficients; 3 joint decompositions. Original workers replay: 45 prime cases across three Dust engines, 15 volcano levels/723 point occurrences, 714 Life neighbourhoods/13726 images. Node vm is a test harness, not a security sandbox. No independent human review; code paths are cross-representational, not independent authorship. Local audit manifest validator passed with 2 independent-witness warnings.

Classical sources: https://kokunoyumeto.github.io/open-math-courses-public/courses/NT-CFT/hilbert-and-ring-class-fields-and-quadratic-prime-forms.html ; https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Normed/Group/Constructions.html ; https://terrytao.wordpress.com/2026/10/20/an-experimental-ai-math-challenge-using-tenth-discriminant-bounds-to-explore-arguments-ruling-out-siegel-zeroes/ .

Next gate: class-resolved analytic envelope on the maximal order (not a conductor-growth surrogate), using explicit lower bounds on the sum of reduced-class Epstein contributions under the same field discriminant, and independent source-to-field review #50. Stop if the extra sector never produces a stronger same-observable bound. Phase397 and main theorem endpoints unchanged.
