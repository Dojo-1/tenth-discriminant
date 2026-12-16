import TenthDiscriminant.Phase467CubicResidual
import TenthDiscriminant.StaircaseExact

/-! Phase470: exact affine saturation complementary to the full-ramp
cubic. The original valuation and proxy are unchanged. -/
namespace TenthDiscriminant.Phase470
open FirstCertificate Phase408 Phase323 Phase259 Phase331
open scoped BigOperators Classical
set_option autoImplicit false
noncomputable section

/-- Above floor(R/p), each column has the same clipped floor inventory. -/
theorem clipped_saturated (R p t : Nat) (ht : R/p ≤ t) :
    clippedFloorSum R p t = clippedFloorSum R p (R/p) := by
  unfold clippedFloorSum
  apply Finset.sum_congr rfl
  intro r hr
  have hrq : r/p ≤ R/p :=
    Nat.div_le_div_right (Nat.le_of_lt (Finset.mem_range.mp hr))
  rw [min_eq_left (hrq.trans ht), min_eq_left hrq]

private theorem weight_step (R S p : Nat) :
    valuationWeight R (S+1) p =
      valuationWeight R S p+clippedFloorSum R p S := by
  unfold valuationWeight clippedFloorSum
  simp_rw [Finset.sum_range_succ]
  exact Finset.sum_add_distrib

theorem saturated_weight_add (R p n : Nat) :
    valuationWeight R (R/p+n) p =
      valuationWeight R (R/p) p+n*clippedFloorSum R p (R/p) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ,weight_step,ih,
      clipped_saturated R p (R/p+n) (by omega)]
    rw [Nat.succ_mul]
    omega

theorem saturated_weight (R S p : Nat) (hS : R/p ≤ S) :
    valuationWeight R S p =
      valuationWeight R (R/p) p+(S-R/p)*clippedFloorSum R p (R/p) := by
  have h := saturated_weight_add R p (S-R/p)
  have he : R/p+(S-R/p)=S := by omega
  rw [he] at h
  exact h

/-- Exact slope of the doubled residual in the saturated regime.
The Euclidean remainder term cannot in general be discarded in an
identity. -/
def saturationSlope (R p : Nat) : Real :=
  (R : Real)+(R : Real)/(p : Real)+
    ((R%p : Nat) : Real)*(1-((R%p : Nat) : Real)/(p : Real))

theorem saturation_slope_eq (R p : Nat) (hp : 0 < p) :
    2*(clippedFloorSum R p (R/p) : Real)-
      2*(triangularMass R/(p : Real)-(R : Real)) =
      saturationSlope R p := by
  have hpR : (0 : Real) < p := by exact_mod_cast hp
  have hdiv := Nat.mod_add_div R p
  have hcut : p*(R/p) ≤ R := by omega
  have hqr : ((R%p : Nat) : Real)+(p : Real)*((R/p : Nat) : Real) =
      (R : Real) := by exact_mod_cast hdiv
  have he : ((R/p : Nat) : Real) =
      ((R : Real)-((R%p : Nat) : Real))/(p : Real) := by
    apply (eq_div_iff hpR.ne').2
    linarith only [hqr]
  rw [clippedFloorSum_closed R p (R/p) hp hcut,he]
  unfold saturationSlope triangularMass
  field_simp [hpR.ne'] <;> ring

theorem saturation_slope_nonneg (R p : Nat) (hp : 0 < p) :
    0 ≤ saturationSlope R p := by
  have hpR : (0 : Real) < p := by exact_mod_cast hp
  have hmod : ((R%p : Nat) : Real) ≤ (p : Real) := by
    exact_mod_cast (Nat.le_of_lt (Nat.mod_lt R hp))
  have hfrac : ((R%p : Nat) : Real)/(p : Real) ≤ 1 :=
    (div_le_iff₀ hpR).2 (by simpa using hmod)
  unfold saturationSlope
  exact add_nonneg (add_nonneg (Nat.cast_nonneg _) (by positivity))
    (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hfrac))

/-- Once S reaches q=floor(R/p), the SAME doubled residual is affine
in S, with an explicit quotient-remainder slope. No new divisor. -/
theorem saturated_residual_identity (R S p : Nat)
    (hp : 0 < p) (hS : R/p ≤ S) :
    2*((valuationWeight R S p : Real)-uniformValuationLower R S p) =
      2*((valuationWeight R (R/p) p : Real)-uniformValuationLower R (R/p) p)+
      ((S : Real)-((R/p : Nat) : Real))*saturationSlope R p := by
  have hV := congrArg (fun n : Nat => (n : Real)) (saturated_weight R S p hS)
  push_cast [Nat.cast_sub hS] at hV
  have hU : uniformValuationLower R S p-uniformValuationLower R (R/p) p =
      ((S : Real)-((R/p : Nat) : Real))*
        (triangularMass R/(p : Real)-(R : Real)) := by
    unfold uniformValuationLower
    ring
  calc
    _ = 2*((valuationWeight R (R/p) p : Real)-uniformValuationLower R (R/p) p)+
        ((S : Real)-((R/p : Nat) : Real))*
          (2*(clippedFloorSum R p (R/p) : Real)-
            2*(triangularMass R/(p : Real)-(R : Real))) := by
      nlinarith only [hV,hU]
    _ = _ := by rw [saturation_slope_eq R p hp]

/-- Affine transport is nondecreasing in the number of saturated
columns. This is the unnormalized residual, NOT a monotonicity claim
about division by comparisonScale. -/
theorem saturated_residual_mono (R S T p : Nat)
    (hp : 0 < p) (hS : R/p ≤ S) (hST : S ≤ T) :
    2*((valuationWeight R S p : Real)-uniformValuationLower R S p) ≤
      2*((valuationWeight R T p : Real)-uniformValuationLower R T p) := by
  rw [saturated_residual_identity R S p hp hS,
    saturated_residual_identity R T p hp (hS.trans hST)]
  have hreal : (S : Real) ≤ T := by exact_mod_cast hST
  exact add_le_add_left (mul_le_mul_of_nonneg_right
    (sub_le_sub_right hreal _) (saturation_slope_nonneg R p hp)) _

end
end TenthDiscriminant.Phase470

#print axioms TenthDiscriminant.Phase470.saturation_slope_eq
#print axioms TenthDiscriminant.Phase470.saturated_residual_identity
#print axioms TenthDiscriminant.Phase470.saturated_residual_mono
#audit_namespace TenthDiscriminant.Phase470
