import TenthDiscriminant.Phase483Aspect28Lower

/-! Retain only the nonnegativity of the horizontal and selection costs.
This removes the old upper bound on the ellipse cardinality. -/
namespace TenthDiscriminant.Phase501
open FirstCertificate Phase408 Phase323 Phase259 Phase331 Phase483
open scoped BigOperators Classical
set_option autoImplicit false
noncomputable section

private theorem log_nat (p : ℕ) : 0 ≤ Real.log (p : ℝ) := by
  by_cases hp : p = 0
  · simp [hp]
  exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))

theorem original_source_lower_of_aspect (D rho R S : Nat)
    [Fact ((D : Int)%4=3)] (hsq : Squarefree D)
    (hc : NumberField.classNumber (QuadraticField (((D : Int)+1)/4))=1)
    (hD : 0 < D) (hRcut : (R : Int) < ((D : Int)+1)/4)
    (hSbig : 10000000 ≤ S)
    (h28 : 28*S ≤ R) (hK : (R : Real) ≤ (28000004/1000000 : Real)*S)
    (hlog : 2 ≤ Real.log R)
    (hC : 0 < (ellipsePairs D rho).card)
    (hcap : R*S ≤ (ellipsePairs D rho).card*S)
    (hdet : 0 < (integerRectangularTraceGram (ellipsePairs D rho) D S R S).det) :
    (999997/1000000 : Real)*Real.log R-
      (329107/100000+(134281/3000000)*(28000004/1000000))+
      9189/100000+22793/100000+Real.log 2/4+
      8370/1000000 ≤
      Real.log ((integerRectangularTraceGram (ellipsePairs D rho) D S R S).det : Real)/
        comparisonScale R S := by
  have hRbig : 198000000 ≤ R := by omega
  have hR : 0 < R := by omega
  have hS : 0 < S := by omega
  have hs : (0 : Real) ≤ S := Nat.cast_nonneg _
  have hRS : R ≤ 10000*S := by
    have hh : (R : Real) ≤ 10000*(S : Real) := by linarith only [hK,hs]
    exact_mod_cast hh
  have hsource := joint_selection_log_of_pos D rho R S hsq hc hD hRcut hC hcap hdet
  rw [joint_log_split R S (by omega)] at hsource
  have hcorr := gain_corrected R S (by omega) (by omega) (by omega) h28 hRS
  have hmass :
      (binaryNullGramExponent R S : Real)*Real.log 2+
        Phase452.correctedMass R S+8370/1000000 * comparisonScale R S+horizontalMass R S+
        extraMass R S (ellipsePairs D rho).card ≤
        Real.log ((integerRectangularTraceGram (ellipsePairs D rho) D S R S).det : Real) := by
    linarith only [hsource,hcorr]
  have hscale := comparisonScale_pos R S hR hS
  have hscaled := div_le_div_of_nonneg_right hmass hscale.le
  simp only [add_div, mul_div_cancel_right₀ _ hscale.ne'] at hscaled
  have hraw := Phase460.rawPrimeMassLower_precise R S (28000004/1000000)
    (by omega) (by omega) (by norm_num) hK hlog
  have h35 := recovered35_normalized_gain R S (by omega) h28 hK
  have hres := normalized_ramp_residual R S (by omega) h28 hK
  have hbin := normalized_binary_quarter R S hR hS
  have hh : 0 ≤ horizontalMass R S / comparisonScale R S := by
    apply div_nonneg _ hscale.le
    unfold horizontalMass
    exact Finset.sum_nonneg fun p _ => mul_nonneg (Nat.cast_nonneg _) (log_nat p)
  have hcol : 0 ≤ extraMass R S (ellipsePairs D rho).card / comparisonScale R S := by
    apply div_nonneg _ hscale.le
    unfold extraMass
    apply add_nonneg
    · exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
    · exact Finset.sum_nonneg fun p _ => mul_nonneg (Nat.cast_nonneg _) (log_nat p)
  unfold Phase452.correctedMass at hscaled
  simp only [add_div] at hscaled
  linarith only [hscaled,hraw,h35,hres,hbin,hh,hcol]


/-- Retain the earlier interface for existing callers. -/
theorem original_source_lower (D rho R S : Nat)
    [Fact ((D : Int)%4=3)] (hsq : Squarefree D)
    (hc : NumberField.classNumber (QuadraticField (((D : Int)+1)/4))=1)
    (hD : 0 < D) (hRcut : (R : Int) < ((D : Int)+1)/4)
    (_hRbig : 330000000 ≤ R) (hSbig : 10000000 ≤ S)
    (h28 : 28*S ≤ R) (hK : (R : Real) ≤ (28000004/1000000 : Real)*S)
    (hlog : 2 ≤ Real.log R)
    (hC : 0 < (ellipsePairs D rho).card)
    (hcap : R*S ≤ (ellipsePairs D rho).card*S)
    (hdet : 0 < (integerRectangularTraceGram (ellipsePairs D rho) D S R S).det) :
    (999997/1000000 : Real)*Real.log R-
      (329107/100000+(134281/3000000)*(28000004/1000000))+
      9189/100000+22793/100000+Real.log 2/4+
      8370/1000000 ≤
      Real.log ((integerRectangularTraceGram (ellipsePairs D rho) D S R S).det : Real)/
        comparisonScale R S := by
  exact original_source_lower_of_aspect D rho R S hsq hc hD hRcut hSbig h28 hK hlog hC hcap hdet

end
end TenthDiscriminant.Phase501
