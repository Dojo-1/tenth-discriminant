import TenthDiscriminant.Phase500Aggregation
import TenthDiscriminant.Phase501Arithmetic
import TenthDiscriminant.Phase503Domain
import TenthDiscriminant.Phase502Field

namespace TenthDiscriminant.Phase503
open FirstCertificate
open scoped BigOperators Classical
set_option autoImplicit false
noncomputable section

def originalSourceValue (D : Nat) : Real :=
  Real.log ((integerRectangularTraceGram
    (ellipsePairs D (Phase503.radius191 D)) D
    (Phase485.S28 D) (Tuned.R D) (Phase485.S28 D)).det : Real) /
      comparisonScale (Tuned.R D) (Phase485.S28 D)

theorem thin_original_gram_upper_191 (D : Nat) (hD : 1330863361 ≤ D) (hmax : D < 1358954496) :
    originalSourceValue D ≤
      (89/112 : Real)*Real.log D-104500/100000-83843/1000000 := by
  unfold originalSourceValue
  obtain ⟨hs,hr,h28,hK,hrho,hrhoS⟩ := Phase503.stronger_dimensions_191 D hD
  have hD0 : 0 < D := by omega
  have hcount := Phase503.count_capacity_191 D hD hmax
  have hcard : 2*(Tuned.R D-1)+(Phase485.S28 D-1) <
      (ellipsePairs D (Phase503.radius191 D)).card := by omega
  have hRrho := (Phase503.radius_guards_191 D hD).2
  have hn := ellipsePairs_card_le_padded_upper_count D D (Phase503.radius191 D)
    (ellipseVerticalBound D (Phase503.radius191 D)) hD0 le_rfl le_rfl
  have hn' := hn.trans (Phase503.count_le_191 D hD)
  have hnpos : 0 < 4*(D : Real) := by
    have hDpos : (0 : Real) < D := by exact_mod_cast hD0
    positivity
  have hbound (q : Int × Int) (hq : q ∈ ellipsePairs D (Phase503.radius191 D)) :
      ‖pairEval D q‖ ≤ Phase503.radius191 D := by
    apply ellipsePoint_norm_le D (Phase503.radius191 D) hD0
    exact Finset.mem_image.mpr ⟨q,hq,rfl⟩
  have hupper := Phase502.normalized_gram_upper
    (ellipsePairs D (Phase503.radius191 D)) D (Tuned.R D) (Phase485.S28 D)
    (Phase503.radius191 D) (4*(D : Real))
    hD0 hs h28 hK hrho hrhoS hRrho hcard hnpos hn' hbound
  linarith only [hupper,Phase503.normalized_upper_191 D hD]

theorem original_source_corrected_lower_191
    (D : Nat) (hD : 1330863361 ≤ D) (hmax : D < 1358954496)
    [Fact ((D : Int)%4=3)] (hsq : Squarefree D)
    (hc : NumberField.classNumber (QuadraticField (((D : Int)+1)/4)) = 1) :
    (999997/1000000 : Real)*Real.log D-593100/100000+
      9189/100000+22793/100000+693147/4000000+
      8370/1000000 ≤ originalSourceValue D := by
  unfold originalSourceValue
  obtain ⟨hs,hr,h28,hK,hrho,hrhoS⟩ := Phase503.stronger_dimensions_191 D hD
  have hcount := Phase503.count_capacity_191 D hD hmax
  have hC : 0 < (ellipsePairs D (Phase503.radius191 D)).card := by omega
  have hRC : Tuned.R D ≤ (ellipsePairs D (Phase503.radius191 D)).card := by omega
  have hselect := Nat.mul_le_mul_right (Phase485.S28 D) hRC
  have hpositive := Phase503.gram_pos_191 D hD hmax
  have hlogR := (Phase503.log_R_bounds_sharp_191 D hD).1
  have hlogD := Phase503.log_floor_from_191 D hD
  have hlog : 2 ≤ Real.log (Tuned.R D) := by linarith only [hlogR,hlogD]
  have hsource := Phase501.original_source_lower D (Phase503.radius191 D)
    (Tuned.R D) (Phase485.S28 D) hsq hc (by omega)
    (Tuned.strict_inertness D) hr (by omega) h28 hK hlog hC hselect hpositive
  have htwo := Phase408.log_two_sharp.1
  linarith only [hsource,hlogR,htwo]


theorem odd_large_classNumber_ne_one_191
    (D : Nat) (hD : 1330863361 ≤ D)
    [Fact ((D : Int)%4=3)] (hsq : Squarefree D) :
    NumberField.classNumber
      (QuadraticField (((D : Int)+1)/4)) ≠ 1 := by
  by_cases hmax : D < 1358954496
  case neg => exact Phase502.odd_large_classNumber_ne_one_192 D (by omega) hsq
  intro hc
  have hupper := Phase503.thin_original_gram_upper_191 D (by omega) hmax
  have hlower := Phase503.original_source_corrected_lower_191 D (by omega) hmax hsq hc
  have hu := Phase503.log_floor_from_191 D hD
  linarith only [hu,hupper,hlower]

/-- Preserve the original odd/even maximal-order chart split. -/
theorem imaginaryQuadratic_large_classNumber_ne_one_191
    (d : Nat) [Fact (0 < d)] (hsq : Squarefree d)
    (hd : 1330863361 ≤ d) :
    NumberField.classNumber (ImaginaryQuadraticField d) ≠ 1 := by
  rcases squarefree_mod_four_cases d hsq with ho | he
  · letI : Fact ((d : Int)%4=3) := ⟨ho⟩
    intro hc
    have hh := classNumber_one_of_field_equiv _ _
      (quadraticChartEquiv d) hc
    exact odd_large_classNumber_ne_one_191 d hd hsq hh
  · letI : Fact ((d : Int)%4=1 ∨ (d : Int)%4=2) := ⟨he⟩
    exact even_classNumber_ne_one d hsq (by omega)

/-- Bound on the ACTUAL absolute field discriminant, not on a
source-parameter or determinant substituted for that field invariant. -/
theorem imaginaryQuadratic_classNumber_one_discriminant_bound_191
    (d : Nat) [Fact (0 < d)] (hsq : Squarefree d)
    (hc : NumberField.classNumber (ImaginaryQuadraticField d)=1) :
    (NumberField.discr (ImaginaryQuadraticField d)).natAbs <
      1330863361 := by
  have hrad : d < 1330863361 := by
    by_contra h
    exact imaginaryQuadratic_large_classNumber_ne_one_191 d hsq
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
theorem totallyComplex_degree_two_classNumber_one_discriminant_bound_191
    (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyComplex K]
    (hdegree : Module.finrank Rat K = 2)
    (hc : NumberField.classNumber K = 1) :
    (NumberField.discr K).natAbs < 1330863361 := by
  obtain ⟨d,hd,hsq,a,ha⟩ :=
    exists_squarefree_root_of_totallyComplex_degree_two K hdegree
  letI : Fact (0<d) := ⟨hd⟩
  let e := imaginaryQuadraticEquivOfRoot d K a ha hdegree
  have hcan := classNumber_one_of_field_equiv K
    (ImaginaryQuadraticField d) e.symm hc
  rw [NumberField.discr_eq_discr_of_algEquiv K e.symm]
  exact imaginaryQuadratic_classNumber_one_discriminant_bound_191
    d hsq hcan


end
end TenthDiscriminant.Phase503

#print axioms TenthDiscriminant.Phase503.stronger_dimensions_191
#print axioms TenthDiscriminant.Phase503.normalized_upper_191
#print axioms TenthDiscriminant.Phase503.pointCheck
#print axioms TenthDiscriminant.Phase503.chord_total
#print axioms TenthDiscriminant.Phase503.count_capacity_191
#print axioms TenthDiscriminant.Phase503.gram_pos_191
#print axioms TenthDiscriminant.Phase503.thin_original_gram_upper_191
#print axioms TenthDiscriminant.Phase503.original_source_corrected_lower_191
#print axioms TenthDiscriminant.Phase503.odd_large_classNumber_ne_one_191
#print axioms TenthDiscriminant.Phase503.imaginaryQuadratic_classNumber_one_discriminant_bound_191
#print axioms TenthDiscriminant.Phase503.totallyComplex_degree_two_classNumber_one_discriminant_bound_191
