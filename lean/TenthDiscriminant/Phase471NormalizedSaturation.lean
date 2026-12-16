import TenthDiscriminant.Phase470SaturatedResidual

/-! Phase471: normalized saturation has an intercept-dependent sign.
Do not transport monotonicity of the unnormalized residual through
a depth-dependent denominator without checking the intercept. -/
namespace TenthDiscriminant.Phase471
open FirstCertificate Phase408 Phase323 Phase259 Phase331
set_option autoImplicit false
noncomputable section

def intercept (R p : Nat) : Real :=
  2*((valuationWeight R (R/p) p : Real)-uniformValuationLower R (R/p) p)-
    ((R/p : Nat) : Real)*Phase470.saturationSlope R p

theorem normalized_affine (R S p : Nat) (hR : 0 < R) (hS : 0 < S)
    (hp : 0 < p) (hcut : R/p ≤ S) :
    2*((valuationWeight R S p : Real)-uniformValuationLower R S p)/
      comparisonScale R S =
      Phase470.saturationSlope R p/(R : Real)^2+
      intercept R p/((R : Real)^2*S) := by
  have hr : (0 : Real) < R := by exact_mod_cast hR
  have hs : (0 : Real) < S := by exact_mod_cast hS
  rw [Phase470.saturated_residual_identity R S p hp hcut]
  unfold comparisonScale intercept
  field_simp [hr.ne',hs.ne'] <;> ring

/-- Exact cross-multiplied difference; its sign is opposite to the
intercept when T>S. No asymptotic approximation is used. -/
theorem normalized_cross_difference (R S T p : Nat)
    (hp : 0 < p) (hcut : R/p ≤ S) (hST : S ≤ T) :
    (S : Real)* (2*((valuationWeight R T p : Real)-uniformValuationLower R T p))-
    (T : Real)* (2*((valuationWeight R S p : Real)-uniformValuationLower R S p)) =
    ((S : Real)-(T : Real))*intercept R p := by
  rw [Phase470.saturated_residual_identity R T p hp (hcut.trans hST),
    Phase470.saturated_residual_identity R S p hp hcut]
  unfold intercept
  ring

end
end TenthDiscriminant.Phase471

#print axioms TenthDiscriminant.Phase471.normalized_affine
#print axioms TenthDiscriminant.Phase471.normalized_cross_difference
#audit_namespace TenthDiscriminant.Phase471
