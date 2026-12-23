import TenthDiscriminant.Phase500Aggregation

/-! A radius-flexible version of the sectional comparison.
Keep the radial and sectional savings only. -/
namespace TenthDiscriminant.Phase502
open FirstCertificate Phase435 Phase436 Phase484 Phase499 Phase500
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

theorem radial_row (rho S r s : Nat) (n : Real)
    (hrho : 0 < rho) (hS : 3 ≤ S) (hn : 0 < n)
    (hp1000 : 1000 ≤ rho) :
    Real.log (2*n*S*rowSquareBound rho S r s) ≤
      SharpRadialDetBound.rowLog S rho n r s -
      (2*s : Nat)*radialLoss S r := by
  have hr : (0 : Real) < rho := by exact_mod_cast hrho
  have hs : (0 : Real) < S := by exact_mod_cast (show 0 < S by omega)
  have hb := radialBase_pos S r
  have hf := cappedFactor_pos rho S r hrho (by omega)
  have hd := Phase436.derivative_log_le rho S r hrho hS
  have hB := rowSquareBound_pos rho S r s hrho (by omega)
  rw [Real.log_mul (show (2*n*(S : Real)) ≠ 0 by positivity) hB.ne']
  unfold rowSquareBound SharpRadialDetBound.rowLog radialLoss
  have hp := pow_ne_zero (2*(r+s)) hr.ne'
  rw [Real.log_mul (pow_ne_zero (2*s) hb.ne') (mul_ne_zero hp hf.ne'),
    Real.log_mul hp hf.ne',Real.log_pow,Real.log_pow]
  by_cases h : shortBand rho S r
  · have hg : (2 : ℝ)/(5/4) ≤ (r : ℝ)/rho := by
      apply (le_div_iff₀ hr).mpr
      have hh : 8*(rho : ℝ) ≤ 5*r := by exact_mod_cast (show 8*rho ≤ 5*r from h.2.2)
      linarith only [hh]
    have hl : (44/100 : ℝ) ≤ Real.log ((r : ℝ)/rho) := by
      have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 2/(5/4)) hg
      rw [Real.log_div (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (5/4 : ℝ) ≠ 0)] at hh
      linarith only [hh, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5/4),
        TenthDiscriminant.log_two_rational_control.1]
    have hm : (r : ℝ)+1 ≤ S := by exact_mod_cast (show r+1 ≤ S from h.2.1)
    have hprod := mul_le_mul_of_nonneg_left hl
      (show 0 ≤ (S : ℝ)-1-r by linarith)
    have hu := potential_upper rho r hp1000 (by unfold shortBand at h; omega)
    have hc : 8*(rho : ℝ) ≤ 5*r := by exact_mod_cast (show 8*rho ≤ 5*r from h.2.2)
    have hrp : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by unfold shortBand at h; omega)
    simp only [cappedFactor, Real.log_exp, if_pos h,
      max_eq_right (show 0 ≤ Real.log ((r : ℝ)/rho) by linarith)]
    push_cast [Nat.cast_sub (show 1 ≤ S by omega)]
    linarith only [hprod, hu, hc, hrp, hm]
  · simp only [cappedFactor, if_neg h]
    have h3 : (3:ℝ) ≤ S := by exact_mod_cast hS
    have hf1 : 0 ≤ factLinear S := by
      unfold factLinear
      apply mul_nonneg <;> linarith
    have hf2 : 0 ≤ factQuadratic S := by
      unfold factQuadratic
      exact div_nonneg (mul_nonneg hf1 (by linarith)) (by norm_num)
    linarith only [hd, mul_nonneg hf1 (invActive_nonneg rho S r),
      mul_nonneg hf2 (invSqActive_nonneg rho S r)]

theorem radial_gain (R S : ℕ) (hS : 10000000 ≤ S) (hR : 28*S ≤ R)
    (hK : (R:ℝ) ≤ (28000004/1000000:ℝ)*S) :
    (20000/1000000:ℝ)*(R:ℝ)^2 ≤
      ((S:ℝ)-1)*(∑ r ∈ Finset.range R, radialLoss S r) := by
  have hs : (10000000:ℝ) ≤ S := by exact_mod_cast hS
  have hfloor : S ≤ 64*(S/64)+63 := by omega
  have hf : (S:ℝ) ≤ 64*((S/64 : ℕ):ℝ)+63 := by exact_mod_cast hfloor
  have h0 : (1/64-1/10000000:ℝ)*(S:ℝ) ≤ ((S/64 : ℕ):ℝ) := by
    linarith only [hf,hs]
  have h1 := radial_sum_lower_462 R S (by omega) hR
  have h2 := mul_le_mul_of_nonneg_right h0
    (by norm_num : (0:ℝ) ≤ 1007750212450037/1000000000000)
  have h3 := mul_le_mul_of_nonneg_left (h2.trans h1)
    (show (0:ℝ) ≤ (S:ℝ)-1 by linarith)
  have h4 := pow_le_pow_left₀ (Nat.cast_nonneg R) hK 2
  have h5 := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg S)
  nlinarith only [h3,h4,h5,sq_nonneg (S:ℝ)]

theorem normalized_gram_upper (Q : Finset (Int × Int)) (D R S rho : Nat) (n : Real)
    (hD : 0 < D) (hS : 10000000 ≤ S) (hR : 28*S ≤ R)
    (hK : (R : Real) ≤ (28000004/1000000 : Real)*S)
    (hrho : 1000 ≤ rho) (hrhoS : rho ≤ S) (hrhoR : rho < R)
    (hcard : 2*(R-1)+(S-1) < Q.card) (hnpos : 0 < n)
    (hn : (Q.card : Real) ≤ n) (hbound : ∀ q ∈ Q, ‖pairEval D q‖ ≤ rho) :
    Real.log ((integerRectangularTraceGram Q D S R S).det : Real)/
      comparisonScale R S ≤ enderUpperB R S S rho n/comparisonScale R S-83843/1000000 := by
  have hSn : 0 < S := by omega
  have hRn : 0 < R := by omega
  have hs : (0 : Real) < S := by exact_mod_cast hSn
  have hr : (0 : Real) < R := by exact_mod_cast hRn
  have hscale := comparisonScale_pos R S hRn hSn
  have hu := corrected_sum R S rho Q D hD (by omega) (by omega) hrho hrhoS hcard hbound
  have hc : 0 < Q.card := by omega
  have hcomp : Real.log ((integerRectangularTraceGram Q D S R S).det : Real) ≤
      (∑ i : Fin (R*S), Real.log (2*n*S*rowSquareBound rho S (i.val/S) (i.val%S))) -
      ∑ i : Fin (R*S), credit S (i.val/S) (i.val%S) := by
    rw [← Finset.sum_sub_distrib]
    refine hu.trans (Finset.sum_le_sum ?_)
    intro i _
    have hb := rowSquareBound_pos rho S (i.val/S) (i.val%S) (by omega) (by omega)
    have hpos : 0 < 2*(Q.card:ℝ)*S*rowSquareBound rho S (i.val/S) (i.val%S) := by
      positivity
    have hm : Real.log (2*(Q.card:ℝ)*S*rowSquareBound rho S (i.val/S) (i.val%S)) ≤
        Real.log (2*n*S*rowSquareBound rho S (i.val/S) (i.val%S)) := by
      apply Real.log_le_log hpos
      gcongr
    unfold credit
    by_cases h : selected S (i.val/S) (i.val%S)
    · have hp : 0 < indexOfRow S (i.val/S) (i.val%S) := h.1
      have hx : 0 < 2*Phase498.sectionConstant (indexOfRow S (i.val/S) (i.val%S)) := by
        unfold Phase498.sectionConstant
        positivity
      rw [if_pos h, if_pos h, Real.log_mul hpos.ne' (pow_ne_zero _ hx.ne'), Real.log_pow]
      unfold loss
      push_cast
      linarith only [hm]
    · rw [if_neg h, if_neg h, mul_one, sub_zero]
      exact hm
  rw [rectangular_row_sum R S (fun r s => Real.log (2*n*S*rowSquareBound rho S r s))] at hcomp
  have gain := gain_lower R S (by omega) hR hK
  have hinner (r : Nat) :
    (∑ s ∈ Finset.range S, (2*s : Nat)*Phase484.radialLoss S r) =
      (S : Real)*((S : Real)-1)*Phase484.radialLoss S r := by
    push_cast
    rw [← Finset.sum_mul,← Finset.mul_sum,sum_linear_real]
    ring
  have hrow :
      (∑ r ∈ Finset.range R, ∑ s ∈ Finset.range S,
        Real.log (2*n*S*rowSquareBound rho S r s)) ≤
      (∑ r ∈ Finset.range R, ∑ s ∈ Finset.range S,
        SharpRadialDetBound.rowLog S rho n r s) -
      (S:ℝ)*((S:ℝ)-1)*(∑ r ∈ Finset.range R, radialLoss S r) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro r _
    rw [← hinner r, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro s _
    exact radial_row rho S r s n (by omega) (by omega) hnpos hrho
  have hbase := SharpRadialDetBound.baseline_sum R S rho n (by omega) hrhoR
  have hp := mul_le_mul_of_nonneg_left (radial_gain R S hS hR hK) hs.le
  have hlog : Real.log ((integerRectangularTraceGram Q D S R S).det : Real) ≤
      enderUpperB R S S rho n-(83843/1000000 : Real)*comparisonScale R S := by
    unfold comparisonScale at gain ⊢
    linarith only [hcomp,gain,hrow,hbase,hp]
  have hh := div_le_div_of_nonneg_right hlog hscale.le
  rw [sub_div,mul_div_assoc,div_self hscale.ne',mul_one] at hh
  exact hh

end
end TenthDiscriminant.Phase502
