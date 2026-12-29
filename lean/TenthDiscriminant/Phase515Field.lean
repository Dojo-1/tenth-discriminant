import TenthDiscriminant.Phase515Energy
import TenthDiscriminant.Phase515Geometry
import TenthDiscriminant.Phase515Arithmetic
import TenthDiscriminant.Phase500Aggregation
import TenthDiscriminant.Phase501Arithmetic
import TenthDiscriminant.Phase515Domain
import TenthDiscriminant.Phase514Field

namespace TenthDiscriminant.Phase515
open FirstCertificate
open scoped BigOperators Classical
set_option autoImplicit false
noncomputable section

/-- Both sides of the argument estimate this same number. We take the log
of the original integer Gram determinant and divide by the comparison scale. -/
def originalSourceValue (D : Nat) : Real :=
  Real.log ((integerRectangularTraceGram
    (ellipsePairs D (Phase515.radius172 D)) D
    (Phase485.S28 D) (Tuned.R D) (Phase485.S28 D)).det : Real) /
      comparisonScale (Tuned.R D) (Phase485.S28 D)

/-- Geometry gives the upper bound without any class number assumption. -/
theorem thin_original_gram_upper_172 (D : Nat) (hD : 875213056 ≤ D) (hmax : D < 895745041) :
    originalSourceValue D ≤
      (89/112 : Real)*Real.log D-104729/100000-124820/1000000 := by
  unfold originalSourceValue
  obtain ⟨hs,hr,h28,hK,hrho,hrhoS⟩ := Phase515.stronger_dimensions_172 D hD
  have hD0 : 0 < D := by omega
  have hcount := Phase515.count_capacity_172 D hD hmax
  have hcard : 2*(Tuned.R D-1)+(Phase485.S28 D-1) <
      (ellipsePairs D (Phase515.radius172 D)).card := by omega
  have hRrho := (Phase515.radius_guards_172 D hD).2
  have hn := ellipsePairs_card_le_padded_upper_count D D (Phase515.radius172 D)
    (ellipseVerticalBound D (Phase515.radius172 D)) hD0 le_rfl le_rfl
  have hn' := hn.trans (Phase515.count_le_172 D hD)
  have hnpos : 0 < 4*(D : Real) := by
    have hDpos : (0 : Real) < D := by exact_mod_cast hD0
    positivity
  have hbound (q : Int × Int) (hq : q ∈ ellipsePairs D (Phase515.radius172 D)) :
      ‖pairEval D q‖ ≤ Phase515.radius172 D := by
    apply ellipsePoint_norm_le D (Phase515.radius172 D) hD0
    exact Finset.mem_image.mpr ⟨q,hq,rfl⟩
  have hupper := Phase515.normalized_gram_upper
    (ellipsePairs D (Phase515.radius172 D)) D (Tuned.R D) (Phase485.S28 D)
    (Phase515.radius172 D) (4*(D : Real))
    hD0 hs h28 hK hrho hrhoS hRrho hcard hnpos hn' hbound
  linarith only [hupper,Phase515.normalized_upper_172 D hD]

/-- Class number one would force the determinant to be large by divisibility. -/
theorem original_source_corrected_lower_172
    (D : Nat) (hD : 875213056 ≤ D) (hmax : D < 895745041)
    [Fact ((D : Int)%4=3)] (hsq : Squarefree D)
    (hc : NumberField.classNumber (QuadraticField (((D : Int)+1)/4)) = 1) :
    (999997/1000000 : Real)*Real.log D-593066/100000+
      9189/100000+22793/100000+693147/4000000+
      1681/100000+1239/100000+8370/1000000 ≤ originalSourceValue D := by
  unfold originalSourceValue
  obtain ⟨hs,hr,h28,hK,hrho,hrhoS⟩ := Phase515.stronger_dimensions_172 D hD
  have hcount := Phase515.count_capacity_172 D hD hmax
  have hC : 0 < (ellipsePairs D (Phase515.radius172 D)).card := by omega
  have hRC : Tuned.R D ≤ (ellipsePairs D (Phase515.radius172 D)).card := by omega
  have hselect := Nat.mul_le_mul_right (Phase485.S28 D) hRC
  have hpositive := Phase515.gram_pos_172 D hD hmax
  have hlogR := (Phase515.log_R_bounds_sharp_172 D hD).1
  have hlogD := Phase515.log_floor_from_172 D hD
  have hlog : 2 ≤ Real.log (Tuned.R D) := by linarith only [hlogR,hlogD]
  have hn := ellipsePairs_card_le_padded_upper_count D D (radius172 D)
    (ellipseVerticalBound D (radius172 D)) (by omega) le_rfl le_rfl
  have hb := hn.trans (count_le_sharp_172 D hD)
  have hcNat : 1000*(ellipsePairs D (radius172 D)).card ≤ 517*D := by
    have hh : 1000*((ellipsePairs D (radius172 D)).card : Real) ≤ 517*(D : Real) := by
      linarith only [hb]
    exact_mod_cast hh
  have hfloor : D ≤ 112*Phase485.S28 D+111 := by
    change D ≤ 112*(D/4/28)+111
    omega
  have hCS : 2*(ellipsePairs D (radius172 D)).card ≤ 116*Phase485.S28 D := by omega
  have hsource := Phase515.original_source_lower D (Phase515.radius172 D)
    (Tuned.R D) (Phase485.S28 D) hsq hc (by omega)
    (Tuned.strict_inertness D) hr hs h28 hK hlog hC hselect hCS hpositive
  have htwo := Phase408.log_two_sharp.1
  linarith only [hsource,hlogR,htwo]


/-- The two affine functions below take the natural logarithm of D as input.
The final subtraction is the saving from the Gram estimate. -/
def geometricCeiling (logD : ℝ) : ℝ :=
  (89/112 : ℝ) * logD - 104729/100000 - 124820/1000000

/-- This lower bound is available under the class number one hypothesis. -/
def arithmeticFloor (logD : ℝ) : ℝ :=
  (999997/1000000 : ℝ) * logD - 593066/100000 +
    9189/100000 + 22793/100000 + 693147/4000000 +
    1681/100000 + 1239/100000 + 8370/1000000

/-- The arithmetic line has the larger slope. Even at our conservative
lower estimate for log (172^4), it clears the geometric line by 0.00030. -/
theorem scalar_separation (logD : ℝ) (hlog : (205899/10000 : ℝ) ≤ logD) :
    geometricCeiling logD + 30/100000 ≤ arithmeticFloor logD := by
  unfold geometricCeiling arithmeticFloor
  linarith only [hlog]

/-- Phase 514 handles D ≥ 173^4. In the remaining interval the two
estimates would put the same determinant on opposite sides of a gap. -/
theorem odd_large_classNumber_ne_one_172
    (D : Nat) (hD : 875213056 ≤ D)
    [Fact ((D : Int)%4=3)] (hsq : Squarefree D) :
    NumberField.classNumber
      (QuadraticField (((D : Int)+1)/4)) ≠ 1 := by
  -- Split at the previous cutoff before choosing the new ellipse.
  by_cases hmax : D < 895745041
  case neg => exact Phase514.odd_large_classNumber_ne_one_173 D (by omega) hsq
  intro hc
  have hupper := Phase515.thin_original_gram_upper_172 D (by omega) hmax
  have hlower := Phase515.original_source_corrected_lower_172 D (by omega) hmax hsq hc
  have overlap : arithmeticFloor (Real.log D) ≤ geometricCeiling (Real.log D) :=
    hlower.trans hupper
  have gap := scalar_separation (Real.log D) (log_floor_from_172 D hD)
  linarith only [overlap, gap]

/-- Preserve the original odd/even maximal-order chart split. -/
theorem imaginaryQuadratic_large_classNumber_ne_one_172
    (d : Nat) [Fact (0 < d)] (hsq : Squarefree d)
    (hd : 875213056 ≤ d) :
    NumberField.classNumber (ImaginaryQuadraticField d) ≠ 1 := by
  rcases squarefree_mod_four_cases d hsq with ho | he
  · letI : Fact ((d : Int)%4=3) := ⟨ho⟩
    intro hc
    have hh := classNumber_one_of_field_equiv _ _
      (quadraticChartEquiv d) hc
    exact odd_large_classNumber_ne_one_172 d hd hsq hh
  · letI : Fact ((d : Int)%4=1 ∨ (d : Int)%4=2) := ⟨he⟩
    exact even_classNumber_ne_one d hsq (by omega)

/-- Bound on the ACTUAL absolute field discriminant, not on a
source-parameter or determinant substituted for that field invariant. -/
theorem imaginaryQuadratic_classNumber_one_discriminant_bound_172
    (d : Nat) [Fact (0 < d)] (hsq : Squarefree d)
    (hc : NumberField.classNumber (ImaginaryQuadraticField d)=1) :
    (NumberField.discr (ImaginaryQuadraticField d)).natAbs <
      875213056 := by
  -- The field discriminant can be four times the squarefree parameter.
  -- In that case the earlier even-discriminant theorem leaves only d = 1 or 2.
  have hrad : d < 875213056 := by
    by_contra h
    exact imaginaryQuadratic_large_classNumber_ne_one_172 d hsq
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
theorem totallyComplex_degree_two_classNumber_one_discriminant_bound_172
    (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyComplex K]
    (hdegree : Module.finrank Rat K = 2)
    (hc : NumberField.classNumber K = 1) :
    (NumberField.discr K).natAbs < 875213056 := by
  obtain ⟨d,hd,hsq,a,ha⟩ :=
    exists_squarefree_root_of_totallyComplex_degree_two K hdegree
  letI : Fact (0<d) := ⟨hd⟩
  let e := imaginaryQuadraticEquivOfRoot d K a ha hdegree
  have hcan := classNumber_one_of_field_equiv K
    (ImaginaryQuadraticField d) e.symm hc
  rw [NumberField.discr_eq_discr_of_algEquiv K e.symm]
  exact imaginaryQuadratic_classNumber_one_discriminant_bound_172
    d hsq hcan


end
end TenthDiscriminant.Phase515

#print axioms TenthDiscriminant.Phase515.stronger_dimensions_172
#print axioms TenthDiscriminant.Phase515.normalized_upper_172
#print axioms TenthDiscriminant.Phase515.pointCheck
#print axioms TenthDiscriminant.Phase515.chord_total
#print axioms TenthDiscriminant.Phase515.count_lower_172
#print axioms TenthDiscriminant.Phase515.count_capacity_172
#print axioms TenthDiscriminant.Phase515.gram_pos_172
#print axioms TenthDiscriminant.Phase515.thin_original_gram_upper_172
#print axioms TenthDiscriminant.Phase515.original_source_corrected_lower_172
#print axioms TenthDiscriminant.Phase515.odd_large_classNumber_ne_one_172
#print axioms TenthDiscriminant.Phase515.imaginaryQuadratic_classNumber_one_discriminant_bound_172
#print axioms TenthDiscriminant.Phase515.totallyComplex_degree_two_classNumber_one_discriminant_bound_172
#print axioms TenthDiscriminant.Phase515.normalized_horizontal_lower
#print axioms TenthDiscriminant.Phase515.normalized_extraMass_lower
#print axioms TenthDiscriminant.Phase515.original_source_lower
#print axioms TenthDiscriminant.Phase515.bonus_lower
#print axioms TenthDiscriminant.Phase515.normalized_gram_upper



#print axioms TenthDiscriminant.Phase515.mixed_det
#print axioms TenthDiscriminant.Phase515.shift_loss
#print axioms TenthDiscriminant.Phase515.bonus_slice
#print axioms TenthDiscriminant.Phase515.corrected_sum
#print axioms TenthDiscriminant.Phase515.active_diagonal

#print axioms TenthDiscriminant.Phase515.scales


#print axioms TenthDiscriminant.Phase515.finite_gain
#print axioms TenthDiscriminant.Phase515.step_loss
#print axioms TenthDiscriminant.Phase515.slice_lower



#print axioms TenthDiscriminant.Phase515.spaced_energy
#print axioms TenthDiscriminant.Phase515.terminal_loss
#print axioms TenthDiscriminant.Phase515.terminal_lower
#print axioms TenthDiscriminant.Phase515.valid_band
#print axioms TenthDiscriminant.Phase515.radial_gain

#print axioms TenthDiscriminant.Phase515.full_max
#print axioms TenthDiscriminant.Phase515.shifted_jet
#print axioms TenthDiscriminant.Phase515.scalar_separation

#print axioms TenthDiscriminant.Phase515.ratio_saving
#print axioms TenthDiscriminant.Phase515.first_saving
#print axioms TenthDiscriminant.Phase515.spacing_budget
#print axioms TenthDiscriminant.Phase515.linear_spacing
#print axioms TenthDiscriminant.Phase515.spaced_shell_obstruction
