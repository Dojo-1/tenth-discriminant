import TenthDiscriminant.Phase508Geometry
import TenthDiscriminant.Phase508Arithmetic
import TenthDiscriminant.Phase500Aggregation
import TenthDiscriminant.Phase501Arithmetic
import TenthDiscriminant.Phase508Domain
import TenthDiscriminant.Phase507Field

namespace TenthDiscriminant.Phase508
open FirstCertificate
open scoped BigOperators Classical
set_option autoImplicit false
noncomputable section

def originalSourceValue (D : Nat) : Real :=
  Real.log ((integerRectangularTraceGram
    (ellipsePairs D (Phase508.radius180 D)) D
    (Phase485.S28 D) (Tuned.R D) (Phase485.S28 D)).det : Real) /
      comparisonScale (Tuned.R D) (Phase485.S28 D)

theorem thin_original_gram_upper_180 (D : Nat) (hD : 1049760000 ≤ D) (hmax : D < 1073283121) :
    originalSourceValue D ≤
      (89/112 : Real)*Real.log D-104710/100000-88183/1000000 := by
  unfold originalSourceValue
  obtain ⟨hs,hr,h28,hK,hrho,hrhoS⟩ := Phase508.stronger_dimensions_180 D hD
  have hD0 : 0 < D := by omega
  have hcount := Phase508.count_capacity_180 D hD hmax
  have hcard : 2*(Tuned.R D-1)+(Phase485.S28 D-1) <
      (ellipsePairs D (Phase508.radius180 D)).card := by omega
  have hRrho := (Phase508.radius_guards_180 D hD).2
  have hn := ellipsePairs_card_le_padded_upper_count D D (Phase508.radius180 D)
    (ellipseVerticalBound D (Phase508.radius180 D)) hD0 le_rfl le_rfl
  have hn' := hn.trans (Phase508.count_le_180 D hD)
  have hnpos : 0 < 4*(D : Real) := by
    have hDpos : (0 : Real) < D := by exact_mod_cast hD0
    positivity
  have hbound (q : Int × Int) (hq : q ∈ ellipsePairs D (Phase508.radius180 D)) :
      ‖pairEval D q‖ ≤ Phase508.radius180 D := by
    apply ellipsePoint_norm_le D (Phase508.radius180 D) hD0
    exact Finset.mem_image.mpr ⟨q,hq,rfl⟩
  have hupper := Phase508.normalized_gram_upper
    (ellipsePairs D (Phase508.radius180 D)) D (Tuned.R D) (Phase485.S28 D)
    (Phase508.radius180 D) (4*(D : Real))
    hD0 hs h28 hK hrho hrhoS hRrho hcard hnpos hn' hbound
  linarith only [hupper,Phase508.normalized_upper_180 D hD]

theorem original_source_corrected_lower_180
    (D : Nat) (hD : 1049760000 ≤ D) (hmax : D < 1073283121)
    [Fact ((D : Int)%4=3)] (hsq : Squarefree D)
    (hc : NumberField.classNumber (QuadraticField (((D : Int)+1)/4)) = 1) :
    (999997/1000000 : Real)*Real.log D-593066/100000+
      9189/100000+22793/100000+693147/4000000+
      1681/100000+1239/100000+8370/1000000 ≤ originalSourceValue D := by
  unfold originalSourceValue
  obtain ⟨hs,hr,h28,hK,hrho,hrhoS⟩ := Phase508.stronger_dimensions_180 D hD
  have hcount := Phase508.count_capacity_180 D hD hmax
  have hC : 0 < (ellipsePairs D (Phase508.radius180 D)).card := by omega
  have hRC : Tuned.R D ≤ (ellipsePairs D (Phase508.radius180 D)).card := by omega
  have hselect := Nat.mul_le_mul_right (Phase485.S28 D) hRC
  have hpositive := Phase508.gram_pos_180 D hD hmax
  have hlogR := (Phase508.log_R_bounds_sharp_180 D hD).1
  have hlogD := Phase508.log_floor_from_180 D hD
  have hlog : 2 ≤ Real.log (Tuned.R D) := by linarith only [hlogR,hlogD]
  have hn := ellipsePairs_card_le_padded_upper_count D D (radius180 D)
    (ellipseVerticalBound D (radius180 D)) (by omega) le_rfl le_rfl
  have hb := hn.trans (count_le_sharp_180 D hD)
  have hcNat : 1000*(ellipsePairs D (radius180 D)).card ≤ 517*D := by
    have hh : 1000*((ellipsePairs D (radius180 D)).card : Real) ≤ 517*(D : Real) := by
      linarith only [hb]
    exact_mod_cast hh
  have hfloor : D ≤ 112*Phase485.S28 D+111 := by
    change D ≤ 112*(D/4/28)+111
    omega
  have hCS : 2*(ellipsePairs D (radius180 D)).card ≤ 116*Phase485.S28 D := by omega
  have hsource := Phase508.original_source_lower D (Phase508.radius180 D)
    (Tuned.R D) (Phase485.S28 D) hsq hc (by omega)
    (Tuned.strict_inertness D) hr hs h28 hK hlog hC hselect hCS hpositive
  have htwo := Phase408.log_two_sharp.1
  linarith only [hsource,hlogR,htwo]


theorem odd_large_classNumber_ne_one_180
    (D : Nat) (hD : 1049760000 ≤ D)
    [Fact ((D : Int)%4=3)] (hsq : Squarefree D) :
    NumberField.classNumber
      (QuadraticField (((D : Int)+1)/4)) ≠ 1 := by
  by_cases hmax : D < 1073283121
  case neg => exact Phase507.odd_large_classNumber_ne_one_181 D (by omega) hsq
  intro hc
  have hupper := Phase508.thin_original_gram_upper_180 D (by omega) hmax
  have hlower := Phase508.original_source_corrected_lower_180 D (by omega) hmax hsq hc
  have hu := Phase508.log_floor_from_180 D hD
  linarith only [hu,hupper,hlower]

/-- Preserve the original odd/even maximal-order chart split. -/
theorem imaginaryQuadratic_large_classNumber_ne_one_180
    (d : Nat) [Fact (0 < d)] (hsq : Squarefree d)
    (hd : 1049760000 ≤ d) :
    NumberField.classNumber (ImaginaryQuadraticField d) ≠ 1 := by
  rcases squarefree_mod_four_cases d hsq with ho | he
  · letI : Fact ((d : Int)%4=3) := ⟨ho⟩
    intro hc
    have hh := classNumber_one_of_field_equiv _ _
      (quadraticChartEquiv d) hc
    exact odd_large_classNumber_ne_one_180 d hd hsq hh
  · letI : Fact ((d : Int)%4=1 ∨ (d : Int)%4=2) := ⟨he⟩
    exact even_classNumber_ne_one d hsq (by omega)

/-- Bound on the ACTUAL absolute field discriminant, not on a
source-parameter or determinant substituted for that field invariant. -/
theorem imaginaryQuadratic_classNumber_one_discriminant_bound_180
    (d : Nat) [Fact (0 < d)] (hsq : Squarefree d)
    (hc : NumberField.classNumber (ImaginaryQuadraticField d)=1) :
    (NumberField.discr (ImaginaryQuadraticField d)).natAbs <
      1049760000 := by
  have hrad : d < 1049760000 := by
    by_contra h
    exact imaginaryQuadratic_large_classNumber_ne_one_180 d hsq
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
theorem totallyComplex_degree_two_classNumber_one_discriminant_bound_180
    (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyComplex K]
    (hdegree : Module.finrank Rat K = 2)
    (hc : NumberField.classNumber K = 1) :
    (NumberField.discr K).natAbs < 1049760000 := by
  obtain ⟨d,hd,hsq,a,ha⟩ :=
    exists_squarefree_root_of_totallyComplex_degree_two K hdegree
  letI : Fact (0<d) := ⟨hd⟩
  let e := imaginaryQuadraticEquivOfRoot d K a ha hdegree
  have hcan := classNumber_one_of_field_equiv K
    (ImaginaryQuadraticField d) e.symm hc
  rw [NumberField.discr_eq_discr_of_algEquiv K e.symm]
  exact imaginaryQuadratic_classNumber_one_discriminant_bound_180
    d hsq hcan


end
end TenthDiscriminant.Phase508

#print axioms TenthDiscriminant.Phase508.stronger_dimensions_180
#print axioms TenthDiscriminant.Phase508.normalized_upper_180
#print axioms TenthDiscriminant.Phase508.pointCheck
#print axioms TenthDiscriminant.Phase508.chord_total
#print axioms TenthDiscriminant.Phase508.count_lower_180
#print axioms TenthDiscriminant.Phase508.count_capacity_180
#print axioms TenthDiscriminant.Phase508.gram_pos_180
#print axioms TenthDiscriminant.Phase508.thin_original_gram_upper_180
#print axioms TenthDiscriminant.Phase508.original_source_corrected_lower_180
#print axioms TenthDiscriminant.Phase508.odd_large_classNumber_ne_one_180
#print axioms TenthDiscriminant.Phase508.imaginaryQuadratic_classNumber_one_discriminant_bound_180
#print axioms TenthDiscriminant.Phase508.totallyComplex_degree_two_classNumber_one_discriminant_bound_180
#print axioms TenthDiscriminant.Phase508.normalized_horizontal_lower
#print axioms TenthDiscriminant.Phase508.normalized_extraMass_lower
#print axioms TenthDiscriminant.Phase508.original_source_lower
#print axioms TenthDiscriminant.Phase508.combined_penalty
#print axioms TenthDiscriminant.Phase508.normalized_gram_upper
