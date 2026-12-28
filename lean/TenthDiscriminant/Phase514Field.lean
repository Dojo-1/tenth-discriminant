import TenthDiscriminant.Phase514Energy
import TenthDiscriminant.Phase514Geometry
import TenthDiscriminant.Phase514Arithmetic
import TenthDiscriminant.Phase500Aggregation
import TenthDiscriminant.Phase501Arithmetic
import TenthDiscriminant.Phase514Domain
import TenthDiscriminant.Phase513Field

namespace TenthDiscriminant.Phase514
open FirstCertificate
open scoped BigOperators Classical
set_option autoImplicit false
noncomputable section

/-- Both sides of the argument estimate this same number. We take the log
of the original integer Gram determinant and divide by the comparison scale. -/
def originalSourceValue (D : Nat) : Real :=
  Real.log ((integerRectangularTraceGram
    (ellipsePairs D (Phase514.radius173 D)) D
    (Phase485.S28 D) (Tuned.R D) (Phase485.S28 D)).det : Real) /
      comparisonScale (Tuned.R D) (Phase485.S28 D)

/-- Geometry gives the upper bound without any class number assumption. -/
theorem thin_original_gram_upper_173 (D : Nat) (hD : 895745041 ≤ D) (hmax : D < 937890625) :
    originalSourceValue D ≤
      (89/112 : Real)*Real.log D-104612/100000-123360/1000000 := by
  unfold originalSourceValue
  obtain ⟨hs,hr,h28,hK,hrho,hrhoS⟩ := Phase514.stronger_dimensions_173 D hD
  have hD0 : 0 < D := by omega
  have hcount := Phase514.count_capacity_173 D hD hmax
  have hcard : 2*(Tuned.R D-1)+(Phase485.S28 D-1) <
      (ellipsePairs D (Phase514.radius173 D)).card := by omega
  have hRrho := (Phase514.radius_guards_173 D hD).2
  have hn := ellipsePairs_card_le_padded_upper_count D D (Phase514.radius173 D)
    (ellipseVerticalBound D (Phase514.radius173 D)) hD0 le_rfl le_rfl
  have hn' := hn.trans (Phase514.count_le_173 D hD)
  have hnpos : 0 < 4*(D : Real) := by
    have hDpos : (0 : Real) < D := by exact_mod_cast hD0
    positivity
  have hbound (q : Int × Int) (hq : q ∈ ellipsePairs D (Phase514.radius173 D)) :
      ‖pairEval D q‖ ≤ Phase514.radius173 D := by
    apply ellipsePoint_norm_le D (Phase514.radius173 D) hD0
    exact Finset.mem_image.mpr ⟨q,hq,rfl⟩
  have hupper := Phase514.normalized_gram_upper
    (ellipsePairs D (Phase514.radius173 D)) D (Tuned.R D) (Phase485.S28 D)
    (Phase514.radius173 D) (4*(D : Real))
    hD0 hs h28 hK hrho hrhoS hRrho hcard hnpos hn' hbound
  linarith only [hupper,Phase514.normalized_upper_173 D hD]

/-- Class number one would force the determinant to be large by divisibility. -/
theorem original_source_corrected_lower_173
    (D : Nat) (hD : 895745041 ≤ D) (hmax : D < 937890625)
    [Fact ((D : Int)%4=3)] (hsq : Squarefree D)
    (hc : NumberField.classNumber (QuadraticField (((D : Int)+1)/4)) = 1) :
    (999997/1000000 : Real)*Real.log D-593066/100000+
      9189/100000+22793/100000+693147/4000000+
      1681/100000+1239/100000+8370/1000000 ≤ originalSourceValue D := by
  unfold originalSourceValue
  obtain ⟨hs,hr,h28,hK,hrho,hrhoS⟩ := Phase514.stronger_dimensions_173 D hD
  have hcount := Phase514.count_capacity_173 D hD hmax
  have hC : 0 < (ellipsePairs D (Phase514.radius173 D)).card := by omega
  have hRC : Tuned.R D ≤ (ellipsePairs D (Phase514.radius173 D)).card := by omega
  have hselect := Nat.mul_le_mul_right (Phase485.S28 D) hRC
  have hpositive := Phase514.gram_pos_173 D hD hmax
  have hlogR := (Phase514.log_R_bounds_sharp_173 D hD).1
  have hlogD := Phase514.log_floor_from_173 D hD
  have hlog : 2 ≤ Real.log (Tuned.R D) := by linarith only [hlogR,hlogD]
  have hn := ellipsePairs_card_le_padded_upper_count D D (radius173 D)
    (ellipseVerticalBound D (radius173 D)) (by omega) le_rfl le_rfl
  have hb := hn.trans (count_le_sharp_173 D hD)
  have hcNat : 1000*(ellipsePairs D (radius173 D)).card ≤ 517*D := by
    have hh : 1000*((ellipsePairs D (radius173 D)).card : Real) ≤ 517*(D : Real) := by
      linarith only [hb]
    exact_mod_cast hh
  have hfloor : D ≤ 112*Phase485.S28 D+111 := by
    change D ≤ 112*(D/4/28)+111
    omega
  have hCS : 2*(ellipsePairs D (radius173 D)).card ≤ 116*Phase485.S28 D := by omega
  have hsource := Phase514.original_source_lower D (Phase514.radius173 D)
    (Tuned.R D) (Phase485.S28 D) hsq hc (by omega)
    (Tuned.strict_inertness D) hr hs h28 hK hlog hC hselect hCS hpositive
  have htwo := Phase408.log_two_sharp.1
  linarith only [hsource,hlogR,htwo]


/-- The two affine functions below take the natural logarithm of D as input.
The final subtraction is the saving from the Gram estimate. -/
def geometricCeiling (logD : ℝ) : ℝ :=
  (89/112 : ℝ) * logD - 104612/100000 - 123360/1000000

/-- This lower bound is available under the class number one hypothesis. -/
def arithmeticFloor (logD : ℝ) : ℝ :=
  (999997/1000000 : ℝ) * logD - 593066/100000 +
    9189/100000 + 22793/100000 + 693147/4000000 +
    1681/100000 + 1239/100000 + 8370/1000000

/-- The arithmetic line has the larger slope. Even at our conservative
lower estimate for log (173^4), it clears the geometric line by 0.00248. -/
theorem scalar_separation (logD : ℝ) (hlog : (206131/10000 : ℝ) ≤ logD) :
    geometricCeiling logD + 248/100000 ≤ arithmeticFloor logD := by
  unfold geometricCeiling arithmeticFloor
  linarith only [hlog]

/-- Phase 513 handles D ≥ 175^4. In the remaining interval the two
estimates would put the same determinant on opposite sides of a gap. -/
theorem odd_large_classNumber_ne_one_173
    (D : Nat) (hD : 895745041 ≤ D)
    [Fact ((D : Int)%4=3)] (hsq : Squarefree D) :
    NumberField.classNumber
      (QuadraticField (((D : Int)+1)/4)) ≠ 1 := by
  -- Split at the previous cutoff before choosing the new ellipse.
  by_cases hmax : D < 937890625
  case neg => exact Phase513.odd_large_classNumber_ne_one_175 D (by omega) hsq
  intro hc
  have hupper := Phase514.thin_original_gram_upper_173 D (by omega) hmax
  have hlower := Phase514.original_source_corrected_lower_173 D (by omega) hmax hsq hc
  have overlap : arithmeticFloor (Real.log D) ≤ geometricCeiling (Real.log D) :=
    hlower.trans hupper
  have gap := scalar_separation (Real.log D) (log_floor_from_173 D hD)
  linarith only [overlap, gap]

/-- Preserve the original odd/even maximal-order chart split. -/
theorem imaginaryQuadratic_large_classNumber_ne_one_173
    (d : Nat) [Fact (0 < d)] (hsq : Squarefree d)
    (hd : 895745041 ≤ d) :
    NumberField.classNumber (ImaginaryQuadraticField d) ≠ 1 := by
  rcases squarefree_mod_four_cases d hsq with ho | he
  · letI : Fact ((d : Int)%4=3) := ⟨ho⟩
    intro hc
    have hh := classNumber_one_of_field_equiv _ _
      (quadraticChartEquiv d) hc
    exact odd_large_classNumber_ne_one_173 d hd hsq hh
  · letI : Fact ((d : Int)%4=1 ∨ (d : Int)%4=2) := ⟨he⟩
    exact even_classNumber_ne_one d hsq (by omega)

/-- Bound on the ACTUAL absolute field discriminant, not on a
source-parameter or determinant substituted for that field invariant. -/
theorem imaginaryQuadratic_classNumber_one_discriminant_bound_173
    (d : Nat) [Fact (0 < d)] (hsq : Squarefree d)
    (hc : NumberField.classNumber (ImaginaryQuadraticField d)=1) :
    (NumberField.discr (ImaginaryQuadraticField d)).natAbs <
      895745041 := by
  -- The field discriminant can be four times the squarefree parameter.
  -- In that case the earlier even-discriminant theorem leaves only d = 1 or 2.
  have hrad : d < 895745041 := by
    by_contra h
    exact imaginaryQuadratic_large_classNumber_ne_one_173 d hsq
      (by omega) hc
  rw [imaginaryQuadratic_discr_natAbs d hsq]
  rcases squarefree_mod_four_cases d hsq with ho | he
  · simpa [absoluteDiscriminantParameter,ho] using hrad
  · letI : Fact ((d : Int)%4=1 ∨ (d : Int)%4=2) := ⟨he⟩
    have hn := even_classNumber_one_only_one_or_two d hsq hc
    have hnot : ¬ (d : Int)%4=3 := by omega
    simp only [absoluteDiscriminantParameter,if_neg hnot]
    omega

/-- Research-target actual-field statement; depends solely on the source
comparison and the existing maximal-order equivalence transport,
not on the classification of nine Heegner discriminants. -/
theorem totallyComplex_degree_two_classNumber_one_discriminant_bound_173
    (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyComplex K]
    (hdegree : Module.finrank Rat K = 2)
    (hc : NumberField.classNumber K = 1) :
    (NumberField.discr K).natAbs < 895745041 := by
  obtain ⟨d,hd,hsq,a,ha⟩ :=
    exists_squarefree_root_of_totallyComplex_degree_two K hdegree
  letI : Fact (0<d) := ⟨hd⟩
  let e := imaginaryQuadraticEquivOfRoot d K a ha hdegree
  have hcan := classNumber_one_of_field_equiv K
    (ImaginaryQuadraticField d) e.symm hc
  rw [NumberField.discr_eq_discr_of_algEquiv K e.symm]
  exact imaginaryQuadratic_classNumber_one_discriminant_bound_173
    d hsq hcan


end
end TenthDiscriminant.Phase514

#print axioms TenthDiscriminant.Phase514.stronger_dimensions_173
#print axioms TenthDiscriminant.Phase514.normalized_upper_173
#print axioms TenthDiscriminant.Phase514.pointCheck
#print axioms TenthDiscriminant.Phase514.chord_total
#print axioms TenthDiscriminant.Phase514.count_lower_173
#print axioms TenthDiscriminant.Phase514.count_capacity_173
#print axioms TenthDiscriminant.Phase514.gram_pos_173
#print axioms TenthDiscriminant.Phase514.thin_original_gram_upper_173
#print axioms TenthDiscriminant.Phase514.original_source_corrected_lower_173
#print axioms TenthDiscriminant.Phase514.odd_large_classNumber_ne_one_173
#print axioms TenthDiscriminant.Phase514.imaginaryQuadratic_classNumber_one_discriminant_bound_173
#print axioms TenthDiscriminant.Phase514.totallyComplex_degree_two_classNumber_one_discriminant_bound_173
#print axioms TenthDiscriminant.Phase514.normalized_horizontal_lower
#print axioms TenthDiscriminant.Phase514.normalized_extraMass_lower
#print axioms TenthDiscriminant.Phase514.original_source_lower
#print axioms TenthDiscriminant.Phase514.bonus_lower
#print axioms TenthDiscriminant.Phase514.normalized_gram_upper



#print axioms TenthDiscriminant.Phase514.mixed_det
#print axioms TenthDiscriminant.Phase514.shift_loss
#print axioms TenthDiscriminant.Phase514.bonus_slice
#print axioms TenthDiscriminant.Phase514.corrected_sum
#print axioms TenthDiscriminant.Phase514.active_diagonal

#print axioms TenthDiscriminant.Phase514.scales


#print axioms TenthDiscriminant.Phase514.finite_gain
#print axioms TenthDiscriminant.Phase514.step_loss
#print axioms TenthDiscriminant.Phase514.slice_lower



#print axioms TenthDiscriminant.Phase514.off_diagonal_energy
#print axioms TenthDiscriminant.Phase514.spaced_energy
#print axioms TenthDiscriminant.Phase514.terminal_loss
#print axioms TenthDiscriminant.Phase514.terminal_lower
#print axioms TenthDiscriminant.Phase514.valid_band
#print axioms TenthDiscriminant.Phase514.radial_gain

#print axioms TenthDiscriminant.Phase514.rotation
#print axioms TenthDiscriminant.Phase514.orthogonal
#print axioms TenthDiscriminant.Phase514.binomial
#print axioms TenthDiscriminant.Phase514.improve
#print axioms TenthDiscriminant.Phase514.full_max
#print axioms TenthDiscriminant.Phase514.eval_coeff
#print axioms TenthDiscriminant.Phase514.top_derivative
#print axioms TenthDiscriminant.Phase514.shifted_jet
#print axioms TenthDiscriminant.Phase514.shell_obstruction
#print axioms TenthDiscriminant.Phase514.recurring_shell_not_summable
#print axioms TenthDiscriminant.Phase514.scalar_separation
