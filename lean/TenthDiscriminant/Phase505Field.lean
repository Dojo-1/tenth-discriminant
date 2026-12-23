import TenthDiscriminant.Phase500Aggregation
import TenthDiscriminant.Phase501Arithmetic
import TenthDiscriminant.Phase505Domain
import TenthDiscriminant.Phase504Field

namespace TenthDiscriminant.Phase505
open FirstCertificate
open scoped BigOperators Classical
set_option autoImplicit false
noncomputable section

def originalSourceValue (D : Nat) : Real :=
  Real.log ((integerRectangularTraceGram
    (ellipsePairs D (Phase505.radius188 D)) D
    (Phase485.S28 D) (Tuned.R D) (Phase485.S28 D)).det : Real) /
      comparisonScale (Tuned.R D) (Phase485.S28 D)

theorem thin_original_gram_upper_188 (D : Nat) (hD : 1249198336 ≤ D) (hmax : D < 1303210000) :
    originalSourceValue D ≤
      (89/112 : Real)*Real.log D-104610/100000-83843/1000000 := by
  unfold originalSourceValue
  obtain ⟨hs,hr,h28,hK,hrho,hrhoS⟩ := Phase505.stronger_dimensions_188 D hD
  have hD0 : 0 < D := by omega
  have hcount := Phase505.count_capacity_188 D hD hmax
  have hcard : 2*(Tuned.R D-1)+(Phase485.S28 D-1) <
      (ellipsePairs D (Phase505.radius188 D)).card := by omega
  have hRrho := (Phase505.radius_guards_188 D hD).2
  have hn := ellipsePairs_card_le_padded_upper_count D D (Phase505.radius188 D)
    (ellipseVerticalBound D (Phase505.radius188 D)) hD0 le_rfl le_rfl
  have hn' := hn.trans (Phase505.count_le_188 D hD)
  have hnpos : 0 < 4*(D : Real) := by
    have hDpos : (0 : Real) < D := by exact_mod_cast hD0
    positivity
  have hbound (q : Int × Int) (hq : q ∈ ellipsePairs D (Phase505.radius188 D)) :
      ‖pairEval D q‖ ≤ Phase505.radius188 D := by
    apply ellipsePoint_norm_le D (Phase505.radius188 D) hD0
    exact Finset.mem_image.mpr ⟨q,hq,rfl⟩
  have hupper := Phase502.normalized_gram_upper
    (ellipsePairs D (Phase505.radius188 D)) D (Tuned.R D) (Phase485.S28 D)
    (Phase505.radius188 D) (4*(D : Real))
    hD0 hs h28 hK hrho hrhoS hRrho hcard hnpos hn' hbound
  linarith only [hupper,Phase505.normalized_upper_188 D hD]

theorem original_source_corrected_lower_188
    (D : Nat) (hD : 1249198336 ≤ D) (hmax : D < 1303210000)
    [Fact ((D : Int)%4=3)] (hsq : Squarefree D)
    (hc : NumberField.classNumber (QuadraticField (((D : Int)+1)/4)) = 1) :
    (999997/1000000 : Real)*Real.log D-593100/100000+
      9189/100000+22793/100000+693147/4000000+
      8370/1000000 ≤ originalSourceValue D := by
  unfold originalSourceValue
  obtain ⟨hs,hr,h28,hK,hrho,hrhoS⟩ := Phase505.stronger_dimensions_188 D hD
  have hcount := Phase505.count_capacity_188 D hD hmax
  have hC : 0 < (ellipsePairs D (Phase505.radius188 D)).card := by omega
  have hRC : Tuned.R D ≤ (ellipsePairs D (Phase505.radius188 D)).card := by omega
  have hselect := Nat.mul_le_mul_right (Phase485.S28 D) hRC
  have hpositive := Phase505.gram_pos_188 D hD hmax
  have hlogR := (Phase505.log_R_bounds_sharp_188 D hD).1
  have hlogD := Phase505.log_floor_from_188 D hD
  have hlog : 2 ≤ Real.log (Tuned.R D) := by linarith only [hlogR,hlogD]
  have hsource := Phase501.original_source_lower_of_aspect D (Phase505.radius188 D)
    (Tuned.R D) (Phase485.S28 D) hsq hc (by omega)
    (Tuned.strict_inertness D) hs h28 hK hlog hC hselect hpositive
  have htwo := Phase408.log_two_sharp.1
  linarith only [hsource,hlogR,htwo]


theorem odd_large_classNumber_ne_one_188
    (D : Nat) (hD : 1249198336 ≤ D)
    [Fact ((D : Int)%4=3)] (hsq : Squarefree D) :
    NumberField.classNumber
      (QuadraticField (((D : Int)+1)/4)) ≠ 1 := by
  by_cases hmax : D < 1303210000
  case neg => exact Phase504.odd_large_classNumber_ne_one_190 D (by omega) hsq
  intro hc
  have hupper := Phase505.thin_original_gram_upper_188 D (by omega) hmax
  have hlower := Phase505.original_source_corrected_lower_188 D (by omega) hmax hsq hc
  have hu := Phase505.log_floor_from_188 D hD
  linarith only [hu,hupper,hlower]

/-- Preserve the original odd/even maximal-order chart split. -/
theorem imaginaryQuadratic_large_classNumber_ne_one_188
    (d : Nat) [Fact (0 < d)] (hsq : Squarefree d)
    (hd : 1249198336 ≤ d) :
    NumberField.classNumber (ImaginaryQuadraticField d) ≠ 1 := by
  rcases squarefree_mod_four_cases d hsq with ho | he
  · letI : Fact ((d : Int)%4=3) := ⟨ho⟩
    intro hc
    have hh := classNumber_one_of_field_equiv _ _
      (quadraticChartEquiv d) hc
    exact odd_large_classNumber_ne_one_188 d hd hsq hh
  · letI : Fact ((d : Int)%4=1 ∨ (d : Int)%4=2) := ⟨he⟩
    exact even_classNumber_ne_one d hsq (by omega)

/-- Bound on the ACTUAL absolute field discriminant, not on a
source-parameter or determinant substituted for that field invariant. -/
theorem imaginaryQuadratic_classNumber_one_discriminant_bound_188
    (d : Nat) [Fact (0 < d)] (hsq : Squarefree d)
    (hc : NumberField.classNumber (ImaginaryQuadraticField d)=1) :
    (NumberField.discr (ImaginaryQuadraticField d)).natAbs <
      1249198336 := by
  have hrad : d < 1249198336 := by
    by_contra h
    exact imaginaryQuadratic_large_classNumber_ne_one_188 d hsq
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
theorem totallyComplex_degree_two_classNumber_one_discriminant_bound_188
    (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyComplex K]
    (hdegree : Module.finrank Rat K = 2)
    (hc : NumberField.classNumber K = 1) :
    (NumberField.discr K).natAbs < 1249198336 := by
  obtain ⟨d,hd,hsq,a,ha⟩ :=
    exists_squarefree_root_of_totallyComplex_degree_two K hdegree
  letI : Fact (0<d) := ⟨hd⟩
  let e := imaginaryQuadraticEquivOfRoot d K a ha hdegree
  have hcan := classNumber_one_of_field_equiv K
    (ImaginaryQuadraticField d) e.symm hc
  rw [NumberField.discr_eq_discr_of_algEquiv K e.symm]
  exact imaginaryQuadratic_classNumber_one_discriminant_bound_188
    d hsq hcan


end
end TenthDiscriminant.Phase505

#print axioms TenthDiscriminant.Phase505.stronger_dimensions_188
#print axioms TenthDiscriminant.Phase505.normalized_upper_188
#print axioms TenthDiscriminant.Phase505.pointCheck
#print axioms TenthDiscriminant.Phase505.chord_total
#print axioms TenthDiscriminant.Phase505.count_lower_188
#print axioms TenthDiscriminant.Phase505.count_capacity_188
#print axioms TenthDiscriminant.Phase505.gram_pos_188
#print axioms TenthDiscriminant.Phase505.thin_original_gram_upper_188
#print axioms TenthDiscriminant.Phase505.original_source_corrected_lower_188
#print axioms TenthDiscriminant.Phase505.odd_large_classNumber_ne_one_188
#print axioms TenthDiscriminant.Phase505.imaginaryQuadratic_classNumber_one_discriminant_bound_188
#print axioms TenthDiscriminant.Phase505.totallyComplex_degree_two_classNumber_one_discriminant_bound_188
