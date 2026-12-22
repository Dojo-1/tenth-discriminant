import TenthDiscriminant.Phase500Aggregation
import TenthDiscriminant.Phase501Arithmetic
import TenthDiscriminant.Phase502Domain
import TenthDiscriminant.Phase501Field
import TenthDiscriminant.Phase502Geometry

namespace TenthDiscriminant.Phase502
open FirstCertificate
open scoped BigOperators Classical
set_option autoImplicit false
noncomputable section

def originalSourceValue (D : Nat) : Real :=
  Real.log ((integerRectangularTraceGram
    (ellipsePairs D (Phase502.radius192 D)) D
    (Phase485.S28 D) (Tuned.R D) (Phase485.S28 D)).det : Real) /
      comparisonScale (Tuned.R D) (Phase485.S28 D)

theorem thin_original_gram_upper_192 (D : Nat) (hD : 1358954496 ≤ D) (hmax : D < 1387488001) :
    originalSourceValue D ≤
      (89/112 : Real)*Real.log D-104500/100000-83843/1000000 := by
  unfold originalSourceValue
  obtain ⟨hs,hr,h28,hK,hrho,hrhoS⟩ := Phase502.stronger_dimensions_192 D hD
  have hD0 : 0 < D := by omega
  have hcount := Phase502.count_capacity_192 D hD hmax
  have hcard : 2*(Tuned.R D-1)+(Phase485.S28 D-1) <
      (ellipsePairs D (Phase502.radius192 D)).card := by omega
  have hRrho := (Phase502.radius_guards_192 D hD).2
  have hn := ellipsePairs_card_le_padded_upper_count D D (Phase502.radius192 D)
    (ellipseVerticalBound D (Phase502.radius192 D)) hD0 le_rfl le_rfl
  have hn' := hn.trans (Phase502.count_le_192 D hD)
  have hnpos : 0 < 4*(D : Real) := by
    have hDpos : (0 : Real) < D := by exact_mod_cast hD0
    positivity
  have hbound (q : Int × Int) (hq : q ∈ ellipsePairs D (Phase502.radius192 D)) :
      ‖pairEval D q‖ ≤ Phase502.radius192 D := by
    apply ellipsePoint_norm_le D (Phase502.radius192 D) hD0
    exact Finset.mem_image.mpr ⟨q,hq,rfl⟩
  have hupper := Phase502.normalized_gram_upper
    (ellipsePairs D (Phase502.radius192 D)) D (Tuned.R D) (Phase485.S28 D)
    (Phase502.radius192 D) (4*(D : Real))
    hD0 (by omega) h28 hK hrho hrhoS hRrho hcard hnpos hn' hbound
  linarith only [hupper,Phase502.normalized_upper_192 D hD]

theorem original_source_corrected_lower_192
    (D : Nat) (hD : 1358954496 ≤ D) (hmax : D < 1387488001)
    [Fact ((D : Int)%4=3)] (hsq : Squarefree D)
    (hc : NumberField.classNumber (QuadraticField (((D : Int)+1)/4)) = 1) :
    (999997/1000000 : Real)*Real.log D-593100/100000+
      9189/100000+22793/100000+693147/4000000+
      8370/1000000 ≤ originalSourceValue D := by
  unfold originalSourceValue
  obtain ⟨hs,hr,h28,hK,hrho,hrhoS⟩ := Phase502.stronger_dimensions_192 D hD
  have hcount := Phase502.count_capacity_192 D hD hmax
  have hC : 0 < (ellipsePairs D (Phase502.radius192 D)).card := by omega
  have hRC : Tuned.R D ≤ (ellipsePairs D (Phase502.radius192 D)).card := by omega
  have hselect := Nat.mul_le_mul_right (Phase485.S28 D) hRC
  have hpositive := Phase502.gram_pos_192 D hD hmax
  have hlogR := (Phase502.log_R_bounds_sharp_192 D hD).1
  have hlogD := Phase502.log_floor_from_192 D hD
  have hlog : 2 ≤ Real.log (Tuned.R D) := by linarith only [hlogR,hlogD]
  have hsource := Phase501.original_source_lower D (Phase502.radius192 D)
    (Tuned.R D) (Phase485.S28 D) hsq hc (by omega)
    (Tuned.strict_inertness D) hr (by omega) h28 hK hlog hC hselect hpositive
  have htwo := Phase408.log_two_sharp.1
  linarith only [hsource,hlogR,htwo]


theorem odd_large_classNumber_ne_one_192
    (D : Nat) (hD : 1358954496 ≤ D)
    [Fact ((D : Int)%4=3)] (hsq : Squarefree D) :
    NumberField.classNumber
      (QuadraticField (((D : Int)+1)/4)) ≠ 1 := by
  by_cases hmax : D < 1387488001
  case neg => exact Phase501.odd_large_classNumber_ne_one_193 D (by omega) hsq
  intro hc
  have hupper := Phase502.thin_original_gram_upper_192 D (by omega) hmax
  have hlower := Phase502.original_source_corrected_lower_192 D (by omega) hmax hsq hc
  have hu := Phase502.log_floor_from_192 D hD
  linarith only [hu,hupper,hlower]

/-- Preserve the original odd/even maximal-order chart split. -/
theorem imaginaryQuadratic_large_classNumber_ne_one_192
    (d : Nat) [Fact (0 < d)] (hsq : Squarefree d)
    (hd : 1358954496 ≤ d) :
    NumberField.classNumber (ImaginaryQuadraticField d) ≠ 1 := by
  rcases squarefree_mod_four_cases d hsq with ho | he
  · letI : Fact ((d : Int)%4=3) := ⟨ho⟩
    intro hc
    have hh := classNumber_one_of_field_equiv _ _
      (quadraticChartEquiv d) hc
    exact odd_large_classNumber_ne_one_192 d hd hsq hh
  · letI : Fact ((d : Int)%4=1 ∨ (d : Int)%4=2) := ⟨he⟩
    exact even_classNumber_ne_one d hsq (by omega)

/-- Bound on the ACTUAL absolute field discriminant, not on a
source-parameter or determinant substituted for that field invariant. -/
theorem imaginaryQuadratic_classNumber_one_discriminant_bound_192
    (d : Nat) [Fact (0 < d)] (hsq : Squarefree d)
    (hc : NumberField.classNumber (ImaginaryQuadraticField d)=1) :
    (NumberField.discr (ImaginaryQuadraticField d)).natAbs <
      1358954496 := by
  have hrad : d < 1358954496 := by
    by_contra h
    exact imaginaryQuadratic_large_classNumber_ne_one_192 d hsq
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
theorem totallyComplex_degree_two_classNumber_one_discriminant_bound_192
    (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyComplex K]
    (hdegree : Module.finrank Rat K = 2)
    (hc : NumberField.classNumber K = 1) :
    (NumberField.discr K).natAbs < 1358954496 := by
  obtain ⟨d,hd,hsq,a,ha⟩ :=
    exists_squarefree_root_of_totallyComplex_degree_two K hdegree
  letI : Fact (0<d) := ⟨hd⟩
  let e := imaginaryQuadraticEquivOfRoot d K a ha hdegree
  have hcan := classNumber_one_of_field_equiv K
    (ImaginaryQuadraticField d) e.symm hc
  rw [NumberField.discr_eq_discr_of_algEquiv K e.symm]
  exact imaginaryQuadratic_classNumber_one_discriminant_bound_192
    d hsq hcan


end
end TenthDiscriminant.Phase502

#print axioms TenthDiscriminant.Phase502.radial_row
#print axioms TenthDiscriminant.Phase502.radial_gain
#print axioms TenthDiscriminant.Phase502.normalized_gram_upper
#print axioms TenthDiscriminant.Phase502.stronger_dimensions_192
#print axioms TenthDiscriminant.Phase502.normalized_upper_192
#print axioms TenthDiscriminant.Phase502.pointCheck
#print axioms TenthDiscriminant.Phase502.chord_total
#print axioms TenthDiscriminant.Phase502.count_capacity_192
#print axioms TenthDiscriminant.Phase502.gram_pos_192
#print axioms TenthDiscriminant.Phase502.thin_original_gram_upper_192
#print axioms TenthDiscriminant.Phase502.original_source_corrected_lower_192
#print axioms TenthDiscriminant.Phase502.odd_large_classNumber_ne_one_192
#print axioms TenthDiscriminant.Phase502.imaginaryQuadratic_classNumber_one_discriminant_bound_192
#print axioms TenthDiscriminant.Phase502.totallyComplex_degree_two_classNumber_one_discriminant_bound_192
