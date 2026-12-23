import TenthDiscriminant.Phase509Geometry
import TenthDiscriminant.Phase509Arithmetic
import TenthDiscriminant.Phase500Aggregation
import TenthDiscriminant.Phase501Arithmetic
import TenthDiscriminant.Phase509Domain
import TenthDiscriminant.Phase508Field

namespace TenthDiscriminant.Phase509
open FirstCertificate
open scoped BigOperators Classical
set_option autoImplicit false
noncomputable section

def originalSourceValue (D : Nat) : Real :=
  Real.log ((integerRectangularTraceGram
    (ellipsePairs D (Phase509.radius179 D)) D
    (Phase485.S28 D) (Tuned.R D) (Phase485.S28 D)).det : Real) /
      comparisonScale (Tuned.R D) (Phase485.S28 D)

theorem thin_original_gram_upper_179 (D : Nat) (hD : 1026625681 ≤ D) (hmax : D < 1049760000) :
    originalSourceValue D ≤
      (89/112 : Real)*Real.log D-104709/100000-92003/1000000 := by
  unfold originalSourceValue
  obtain ⟨hs,hr,h28,hK,hrho,hrhoS⟩ := Phase509.stronger_dimensions_179 D hD
  have hD0 : 0 < D := by omega
  have hcount := Phase509.count_capacity_179 D hD hmax
  have hcard : 2*(Tuned.R D-1)+(Phase485.S28 D-1) <
      (ellipsePairs D (Phase509.radius179 D)).card := by omega
  have hRrho := (Phase509.radius_guards_179 D hD).2
  have hn := ellipsePairs_card_le_padded_upper_count D D (Phase509.radius179 D)
    (ellipseVerticalBound D (Phase509.radius179 D)) hD0 le_rfl le_rfl
  have hn' := hn.trans (Phase509.count_le_179 D hD)
  have hnpos : 0 < 4*(D : Real) := by
    have hDpos : (0 : Real) < D := by exact_mod_cast hD0
    positivity
  have hbound (q : Int × Int) (hq : q ∈ ellipsePairs D (Phase509.radius179 D)) :
      ‖pairEval D q‖ ≤ Phase509.radius179 D := by
    apply ellipsePoint_norm_le D (Phase509.radius179 D) hD0
    exact Finset.mem_image.mpr ⟨q,hq,rfl⟩
  have hupper := Phase509.normalized_gram_upper
    (ellipsePairs D (Phase509.radius179 D)) D (Tuned.R D) (Phase485.S28 D)
    (Phase509.radius179 D) (4*(D : Real))
    hD0 hs h28 hK hrho hrhoS hRrho hcard hnpos hn' hbound
  linarith only [hupper,Phase509.normalized_upper_179 D hD]

theorem original_source_corrected_lower_179
    (D : Nat) (hD : 1026625681 ≤ D) (hmax : D < 1049760000)
    [Fact ((D : Int)%4=3)] (hsq : Squarefree D)
    (hc : NumberField.classNumber (QuadraticField (((D : Int)+1)/4)) = 1) :
    (999997/1000000 : Real)*Real.log D-593066/100000+
      9189/100000+22793/100000+693147/4000000+
      1681/100000+1239/100000+8370/1000000 ≤ originalSourceValue D := by
  unfold originalSourceValue
  obtain ⟨hs,hr,h28,hK,hrho,hrhoS⟩ := Phase509.stronger_dimensions_179 D hD
  have hcount := Phase509.count_capacity_179 D hD hmax
  have hC : 0 < (ellipsePairs D (Phase509.radius179 D)).card := by omega
  have hRC : Tuned.R D ≤ (ellipsePairs D (Phase509.radius179 D)).card := by omega
  have hselect := Nat.mul_le_mul_right (Phase485.S28 D) hRC
  have hpositive := Phase509.gram_pos_179 D hD hmax
  have hlogR := (Phase509.log_R_bounds_sharp_179 D hD).1
  have hlogD := Phase509.log_floor_from_179 D hD
  have hlog : 2 ≤ Real.log (Tuned.R D) := by linarith only [hlogR,hlogD]
  have hn := ellipsePairs_card_le_padded_upper_count D D (radius179 D)
    (ellipseVerticalBound D (radius179 D)) (by omega) le_rfl le_rfl
  have hb := hn.trans (count_le_sharp_179 D hD)
  have hcNat : 1000*(ellipsePairs D (radius179 D)).card ≤ 517*D := by
    have hh : 1000*((ellipsePairs D (radius179 D)).card : Real) ≤ 517*(D : Real) := by
      linarith only [hb]
    exact_mod_cast hh
  have hfloor : D ≤ 112*Phase485.S28 D+111 := by
    change D ≤ 112*(D/4/28)+111
    omega
  have hCS : 2*(ellipsePairs D (radius179 D)).card ≤ 116*Phase485.S28 D := by omega
  have hsource := Phase509.original_source_lower D (Phase509.radius179 D)
    (Tuned.R D) (Phase485.S28 D) hsq hc (by omega)
    (Tuned.strict_inertness D) hr hs h28 hK hlog hC hselect hCS hpositive
  have htwo := Phase408.log_two_sharp.1
  linarith only [hsource,hlogR,htwo]


theorem odd_large_classNumber_ne_one_179
    (D : Nat) (hD : 1026625681 ≤ D)
    [Fact ((D : Int)%4=3)] (hsq : Squarefree D) :
    NumberField.classNumber
      (QuadraticField (((D : Int)+1)/4)) ≠ 1 := by
  by_cases hmax : D < 1049760000
  case neg => exact Phase508.odd_large_classNumber_ne_one_180 D (by omega) hsq
  intro hc
  have hupper := Phase509.thin_original_gram_upper_179 D (by omega) hmax
  have hlower := Phase509.original_source_corrected_lower_179 D (by omega) hmax hsq hc
  have hu := Phase509.log_floor_from_179 D hD
  linarith only [hu,hupper,hlower]

/-- Preserve the original odd/even maximal-order chart split. -/
theorem imaginaryQuadratic_large_classNumber_ne_one_179
    (d : Nat) [Fact (0 < d)] (hsq : Squarefree d)
    (hd : 1026625681 ≤ d) :
    NumberField.classNumber (ImaginaryQuadraticField d) ≠ 1 := by
  rcases squarefree_mod_four_cases d hsq with ho | he
  · letI : Fact ((d : Int)%4=3) := ⟨ho⟩
    intro hc
    have hh := classNumber_one_of_field_equiv _ _
      (quadraticChartEquiv d) hc
    exact odd_large_classNumber_ne_one_179 d hd hsq hh
  · letI : Fact ((d : Int)%4=1 ∨ (d : Int)%4=2) := ⟨he⟩
    exact even_classNumber_ne_one d hsq (by omega)

/-- Bound on the ACTUAL absolute field discriminant, not on a
source-parameter or determinant substituted for that field invariant. -/
theorem imaginaryQuadratic_classNumber_one_discriminant_bound_179
    (d : Nat) [Fact (0 < d)] (hsq : Squarefree d)
    (hc : NumberField.classNumber (ImaginaryQuadraticField d)=1) :
    (NumberField.discr (ImaginaryQuadraticField d)).natAbs <
      1026625681 := by
  have hrad : d < 1026625681 := by
    by_contra h
    exact imaginaryQuadratic_large_classNumber_ne_one_179 d hsq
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
theorem totallyComplex_degree_two_classNumber_one_discriminant_bound_179
    (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyComplex K]
    (hdegree : Module.finrank Rat K = 2)
    (hc : NumberField.classNumber K = 1) :
    (NumberField.discr K).natAbs < 1026625681 := by
  obtain ⟨d,hd,hsq,a,ha⟩ :=
    exists_squarefree_root_of_totallyComplex_degree_two K hdegree
  letI : Fact (0<d) := ⟨hd⟩
  let e := imaginaryQuadraticEquivOfRoot d K a ha hdegree
  have hcan := classNumber_one_of_field_equiv K
    (ImaginaryQuadraticField d) e.symm hc
  rw [NumberField.discr_eq_discr_of_algEquiv K e.symm]
  exact imaginaryQuadratic_classNumber_one_discriminant_bound_179
    d hsq hcan


end
end TenthDiscriminant.Phase509

#print axioms TenthDiscriminant.Phase509.stronger_dimensions_179
#print axioms TenthDiscriminant.Phase509.normalized_upper_179
#print axioms TenthDiscriminant.Phase509.pointCheck
#print axioms TenthDiscriminant.Phase509.chord_total
#print axioms TenthDiscriminant.Phase509.count_lower_179
#print axioms TenthDiscriminant.Phase509.count_capacity_179
#print axioms TenthDiscriminant.Phase509.gram_pos_179
#print axioms TenthDiscriminant.Phase509.thin_original_gram_upper_179
#print axioms TenthDiscriminant.Phase509.original_source_corrected_lower_179
#print axioms TenthDiscriminant.Phase509.odd_large_classNumber_ne_one_179
#print axioms TenthDiscriminant.Phase509.imaginaryQuadratic_classNumber_one_discriminant_bound_179
#print axioms TenthDiscriminant.Phase509.totallyComplex_degree_two_classNumber_one_discriminant_bound_179
#print axioms TenthDiscriminant.Phase509.normalized_horizontal_lower
#print axioms TenthDiscriminant.Phase509.normalized_extraMass_lower
#print axioms TenthDiscriminant.Phase509.original_source_lower
#print axioms TenthDiscriminant.Phase509.bonus_lower
#print axioms TenthDiscriminant.Phase509.normalized_gram_upper

#print axioms TenthDiscriminant.Phase509.double_loss
#print axioms TenthDiscriminant.Phase509.bonus_slice
#print axioms TenthDiscriminant.Phase509.corrected_sum
#print axioms TenthDiscriminant.Phase509.active_diagonal
