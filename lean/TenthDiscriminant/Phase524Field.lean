import TenthDiscriminant.Phase523Field
import TenthDiscriminant.Phase524Arithmetic
import TenthDiscriminant.Phase524Domain

namespace TenthDiscriminant.Phase524
open FirstCertificate
open scoped BigOperators Classical
set_option autoImplicit false
noncomputable section

/-- Both sides of the argument estimate this same number. We take the log
of the original integer Gram determinant and divide by the comparison scale. -/
def originalSourceValue (D : Nat) : Real :=
  Real.log ((integerRectangularTraceGram
    (ellipsePairs D (Phase524.radius524 D)) D
    (Phase485.S28 D) (Tuned.R D) (Phase485.S28 D)).det : Real) /
      comparisonScale (Tuned.R D) (Phase485.S28 D)

theorem ceiling (D : Nat) (hD : 841000000 ≤ D) (hmax : D < 872000000) :
    Phase524.originalSourceValue D ≤
      (89/112 : Real)*Real.log D-104674/100000-133250/1000000 := by
  unfold Phase524.originalSourceValue
  obtain ⟨hs,hr,h28,hK,hrho,hrhoS⟩ := Phase524.stronger_dimensions_841000000 D hD
  have hD0 : 0 < D := by omega
  have hcount := Phase524.count_capacity_841000000 D hD hmax
  have hcard : 2*(Tuned.R D-1)+(Phase485.S28 D-1) <
      (ellipsePairs D (Phase524.radius524 D)).card := by omega
  have hRrho := (Phase524.radius_guards_841000000 D hD).2
  have hn := ellipsePairs_card_le_padded_upper_count D D (Phase524.radius524 D)
    (ellipseVerticalBound D (Phase524.radius524 D)) hD0 le_rfl le_rfl
  have hn' := hn.trans (Phase524.count_le_841000000 D hD)
  have hnpos : 0 < 4*(D : Real) := by
    have hDpos : (0 : Real) < D := by exact_mod_cast hD0
    positivity
  have hbound (q : Int × Int) (hq : q ∈ ellipsePairs D (Phase524.radius524 D)) :
      ‖pairEval D q‖ ≤ Phase524.radius524 D := by
    apply ellipsePoint_norm_le D (Phase524.radius524 D) hD0
    exact Finset.mem_image.mpr ⟨q,hq,rfl⟩
  have count : (ellipsePairs D (Phase524.radius524 D)).card ≤ 58*Phase485.S28 D := by
    have hu := hn.trans (Phase524.count_le_sharp_841000000 D hD)
    have hd : D ≤ 112*Phase485.S28 D+111 := by
      unfold Phase485.S28 Tuned.R envelopeR
      omega
    have hd' : (D:ℝ) ≤ 112*Phase485.S28 D+111 := by exact_mod_cast hd
    have hs' : (7500000:ℝ) ≤ Phase485.S28 D := by exact_mod_cast hs
    have h : ((ellipsePairs D (Phase524.radius524 D)).card:ℝ) ≤ 58*Phase485.S28 D := by
      linarith only [hu,hd',hs']
    exact_mod_cast h
  have hs : 7470000 ≤ Phase485.S28 D := by omega
  have hx := (Phase522.assembly_523 _ _ _ _ D hD0 h28 hs hrho hrhoS hcard hbound count).trans
    (Phase515.compare_sections_523 _ _ _ _ hs hrho (by omega) hcard)
  have hu := Phase515.normalized_of_corrected_sum_523 _ _ _ _ _ hs h28 hK hrho hrhoS hRrho hcard hnpos hn' _ hx
  have hscale := comparisonScale_pos (Tuned.R D) (Phase485.S28 D) (by omega) (by omega)
  have hgain := (le_div_iff₀ hscale).mpr (Phase522.credit _ _ (by omega) hK)
  rw [add_div] at hu
  linarith only [hu,hgain,Phase524.normalized_upper_841000000 D hD]

/-- Class number one would force the determinant to be large by divisibility. -/
theorem original_source_corrected_lower_841000000
    (D : Nat) (hD : 841000000 ≤ D) (hmax : D < 872000000)
    [Fact ((D : Int)%4=3)] (hsq : Squarefree D)
    (hc : NumberField.classNumber (QuadraticField (((D : Int)+1)/4)) = 1) :
    (999997/1000000 : Real)*Real.log D-593066/100000+
      9189/100000+22793/100000+693147/4000000+
      16812/1000000+12432/1000000+8370/1000000 ≤ originalSourceValue D := by
  unfold originalSourceValue
  obtain ⟨hs,hr,h28,hK,hrho,hrhoS⟩ := Phase524.stronger_dimensions_841000000 D hD
  have hcount := Phase524.count_capacity_841000000 D hD hmax
  have hC : 0 < (ellipsePairs D (Phase524.radius524 D)).card := by omega
  have hRC : Tuned.R D ≤ (ellipsePairs D (Phase524.radius524 D)).card := by omega
  have hselect := Nat.mul_le_mul_right (Phase485.S28 D) hRC
  have hpositive := Phase524.gram_pos_841000000 D hD hmax
  have hlogR := (Phase524.log_R_bounds_sharp_841000000 D hD).1
  have hlogD := Phase524.log_floor_from_841000000 D hD
  have hlog : 2 ≤ Real.log (Tuned.R D) := by linarith only [hlogR,hlogD]
  have hn := ellipsePairs_card_le_padded_upper_count D D (radius524 D)
    (ellipseVerticalBound D (radius524 D)) (by omega) le_rfl le_rfl
  have hb := hn.trans (count_le_sharp_841000000 D hD)
  have hcNat : 1000*(ellipsePairs D (radius524 D)).card ≤ 517*D := by
    have hh : 1000*((ellipsePairs D (radius524 D)).card : Real) ≤ 517*(D : Real) := by
      linarith only [hb]
    exact_mod_cast hh
  have hfloor : D ≤ 112*Phase485.S28 D+111 := by
    change D ≤ 112*(D/4/28)+111
    omega
  have hCS : 2*(ellipsePairs D (radius524 D)).card ≤ 116*Phase485.S28 D := by omega
  have hsource := Phase524.original_source_lower D (Phase524.radius524 D)
    (Tuned.R D) (Phase485.S28 D) hsq hc (by omega)
    (Tuned.strict_inertness D) hr hs h28 hK hlog hC hselect hCS hpositive
  have htwo := Phase408.log_two_sharp.1
  linarith only [hsource,hlogR,htwo]


/-- The two affine functions below take the natural logarithm of D as input.
The final subtraction is the saving from the Gram estimate. -/
def geometricCeiling (logD : ℝ) : ℝ :=
  (89/112 : ℝ) * logD - 104674/100000 - 133250/1000000

/-- This lower bound is available under the class number one hypothesis. -/
def arithmeticFloor (logD : ℝ) : ℝ :=
  (999997/1000000 : ℝ) * logD - 593066/100000 +
    9189/100000 + 22793/100000 + 693147/4000000 +
    16812/1000000 + 12432/1000000 + 8370/1000000

/-- The arithmetic line has the larger slope. Even at our conservative
lower estimate for log (841000000), it clears the geometric line by 0.00007. -/
theorem scalar_separation (logD : ℝ) (hlog : (2055000/100000 : ℝ) ≤ logD) :
    geometricCeiling logD + 7/100000 ≤ arithmeticFloor logD := by
  unfold geometricCeiling arithmeticFloor
  linarith only [hlog]

/-- Phase 523 handles D ≥ 872000000. In the remaining interval the two
estimates would put the same determinant on opposite sides of a gap. -/
theorem odd_large_classNumber_ne_one_841000000
    (D : Nat) (hD : 841000000 ≤ D)
    [Fact ((D : Int)%4=3)] (hsq : Squarefree D) :
    NumberField.classNumber
      (QuadraticField (((D : Int)+1)/4)) ≠ 1 := by
  -- Split at the previous cutoff before choosing the new ellipse.
  by_cases hmax : D < 872000000
  case neg => exact Phase523.odd_large_classNumber_ne_one_872000000 D (by omega) hsq
  intro hc
  have hupper := Phase524.ceiling D (by omega) hmax
  have hlower := Phase524.original_source_corrected_lower_841000000 D (by omega) hmax hsq hc
  have overlap : arithmeticFloor (Real.log D) ≤ geometricCeiling (Real.log D) :=
    hlower.trans hupper
  have gap := scalar_separation (Real.log D) (log_floor_from_841000000 D hD)
  linarith only [overlap, gap]

/-- Preserve the original odd/even maximal-order chart split. -/
theorem imaginaryQuadratic_large_classNumber_ne_one_841000000
    (d : Nat) [Fact (0 < d)] (hsq : Squarefree d)
    (hd : 841000000 ≤ d) :
    NumberField.classNumber (ImaginaryQuadraticField d) ≠ 1 := by
  rcases squarefree_mod_four_cases d hsq with ho | he
  · letI : Fact ((d : Int)%4=3) := ⟨ho⟩
    intro hc
    have hh := classNumber_one_of_field_equiv _ _
      (quadraticChartEquiv d) hc
    exact odd_large_classNumber_ne_one_841000000 d hd hsq hh
  · letI : Fact ((d : Int)%4=1 ∨ (d : Int)%4=2) := ⟨he⟩
    exact even_classNumber_ne_one d hsq (by omega)

/-- Bound on the ACTUAL absolute field discriminant, not on a
source-parameter or determinant substituted for that field invariant. -/
theorem imaginaryQuadratic_classNumber_one_discriminant_bound_841000000
    (d : Nat) [Fact (0 < d)] (hsq : Squarefree d)
    (hc : NumberField.classNumber (ImaginaryQuadraticField d)=1) :
    (NumberField.discr (ImaginaryQuadraticField d)).natAbs <
      841000000 := by
  -- The field discriminant can be four times the squarefree parameter.
  -- In that case the earlier even-discriminant theorem leaves only d = 1 or 2.
  have hrad : d < 841000000 := by
    by_contra h
    exact imaginaryQuadratic_large_classNumber_ne_one_841000000 d hsq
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
theorem totallyComplex_degree_two_classNumber_one_discriminant_bound_841000000
    (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyComplex K]
    (hdegree : Module.finrank Rat K = 2)
    (hc : NumberField.classNumber K = 1) :
    (NumberField.discr K).natAbs < 841000000 := by
  obtain ⟨d,hd,hsq,a,ha⟩ :=
    exists_squarefree_root_of_totallyComplex_degree_two K hdegree
  letI : Fact (0<d) := ⟨hd⟩
  let e := imaginaryQuadraticEquivOfRoot d K a ha hdegree
  have hcan := classNumber_one_of_field_equiv K
    (ImaginaryQuadraticField d) e.symm hc
  rw [NumberField.discr_eq_discr_of_algEquiv K e.symm]
  exact imaginaryQuadratic_classNumber_one_discriminant_bound_841000000
    d hsq hcan


end
end TenthDiscriminant.Phase524
#print axioms TenthDiscriminant.Phase524.pointCheck
#print axioms TenthDiscriminant.Phase524.chord_total
#print axioms TenthDiscriminant.Phase524.count_capacity_841000000
#print axioms TenthDiscriminant.Phase524.stronger_dimensions_841000000
#print axioms TenthDiscriminant.Phase524.normalized_upper_841000000
#print axioms TenthDiscriminant.Phase524.ceiling
#print axioms TenthDiscriminant.Phase524.original_source_corrected_lower_841000000
#print axioms TenthDiscriminant.Phase524.scalar_separation
#print axioms TenthDiscriminant.Phase524.odd_large_classNumber_ne_one_841000000
#print axioms TenthDiscriminant.Phase524.imaginaryQuadratic_large_classNumber_ne_one_841000000
#print axioms TenthDiscriminant.Phase524.imaginaryQuadratic_classNumber_one_discriminant_bound_841000000
#print axioms TenthDiscriminant.Phase524.totallyComplex_degree_two_classNumber_one_discriminant_bound_841000000
#print axioms TenthDiscriminant.Phase524.normalized_extraMass_lower
#print axioms TenthDiscriminant.Phase524.normalized_horizontal_lower
#print axioms TenthDiscriminant.Phase524.original_source_lower
