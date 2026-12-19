import TenthDiscriminant.Phase490LocalRadius
import TenthDiscriminant.Phase482Field196Candidate
import TenthDiscriminant.Phase483Aspect28Lower
import TenthDiscriminant.Phase484Aspect28Geometry
import TenthDiscriminant.Phase485Aspect28Domain195

/-! Phase486: compose the independently staged arithmetic and geometry
on one and the same aspect-28 Gram observable. Phase489 uses the eleven block sieves and strengthens the same comparison to 37770². -/
namespace TenthDiscriminant.Phase486
open TenthDiscriminant FirstCertificate
open scoped BigOperators Classical
set_option autoImplicit false
noncomputable section

/-- One actual source chart: R=floor(D/4), S=floor(R/28),
rho=ceil(.40257*D^(3/4)). No old aspect-25 observable is substituted. -/
def originalSourceValue (D : Nat) : Real :=
  Real.log ((integerRectangularTraceGram
    (ellipsePairs D (Phase485.radius195 D)) D
    (Phase485.S28 D) (Tuned.R D) (Phase485.S28 D)).det : Real) /
      comparisonScale (Tuned.R D) (Phase485.S28 D)

theorem thin_original_gram_upper_195 (D : Nat) (hD : 1426572900 ≤ D) (hmax : D < 196^4) :
    originalSourceValue D ≤
      (89/112 : Real)*Real.log D-104722/100000-2438/100000 := by
  unfold originalSourceValue
  obtain ⟨hs,hr,h28,hK,hrho,hrhoS⟩ := Phase485.stronger_dimensions_195 D hD
  have hD0 : 0 < D := by omega
  have hcount := (Phase485.count_capacity_195 D hD hmax).1
  have hcard : 2*(Tuned.R D-1)+(Phase485.S28 D-1) <
      (ellipsePairs D (Phase485.radius195 D)).card := by omega
  have hRrho := (Phase485.radius_guards_195 D hD).2
  have hn := ellipsePairs_card_le_padded_upper_count D D (Phase485.radius195 D)
    (ellipseVerticalBound D (Phase485.radius195 D)) hD0 le_rfl le_rfl
  have hn' := hn.trans (Phase485.count_le_195 D hD)
  have hnpos : 0 < 4*(D : Real) := by
    have hDpos : (0 : Real) < D := by exact_mod_cast hD0
    positivity
  have hbound (q : Int × Int) (hq : q ∈ ellipsePairs D (Phase485.radius195 D)) :
      ‖pairEval D q‖ ≤ Phase485.radius195 D := by
    apply ellipsePoint_norm_le D (Phase485.radius195 D) hD0
    exact Finset.mem_image.mpr ⟨q,hq,rfl⟩
  have hupper := Phase484.normalized_original_gram_upper
    (ellipsePairs D (Phase485.radius195 D)) D (Tuned.R D) (Phase485.S28 D)
    (Phase485.radius195 D) (4*(D : Real))
    hD0 hs h28 hK hrho hrhoS hRrho hcard hnpos hn' hbound
  linarith only [hupper,Phase485.normalized_upper_195 D hD]

theorem original_source_corrected_lower_195
    (D : Nat) (hD : 1426572900 ≤ D) (hmax : D < 196^4)
    [Fact ((D : Int)%4=3)] (hsq : Squarefree D)
    (hc : NumberField.classNumber (QuadraticField (((D : Int)+1)/4)) = 1) :
    (999997/1000000 : Real)*Real.log D-593066/100000+
      9189/100000+22793/100000+693147/4000000+
      1681/100000+1243/100000+8230/1000000 ≤ originalSourceValue D := by
  unfold originalSourceValue
  obtain ⟨hs,hr,h28,hK,hrho,hrhoS⟩ := Phase485.stronger_dimensions_195 D hD
  obtain ⟨hcount,hCS⟩ := Phase485.count_capacity_195 D hD hmax
  have hC : 0 < (ellipsePairs D (Phase485.radius195 D)).card := by omega
  have hRC : Tuned.R D ≤ (ellipsePairs D (Phase485.radius195 D)).card := by omega
  have hselect := Nat.mul_le_mul_right (Phase485.S28 D) hRC
  have hpositive := Phase485.gram_pos_195 D hD hmax
  have hlogR := (Phase485.log_R_bounds_sharp_195 D (by omega)).1
  have hlogD := Phase485.log_floor_from_195 D hD
  have hlog : 2 ≤ Real.log (Tuned.R D) := by linarith only [hlogR,hlogD]
  have hsource := Phase483.original_source_lower D (Phase485.radius195 D)
    (Tuned.R D) (Phase485.S28 D) hsq hc (by omega)
    (Tuned.strict_inertness D) hr (by omega) h28 hK hlog hC hselect hCS hpositive
  have htwo := Phase408.log_two_sharp.1
  linarith only [hsource,hlogR,htwo,hlogD]

end
end TenthDiscriminant.Phase486

namespace TenthDiscriminant.Threshold195
open FirstCertificate
open scoped BigOperators Classical
set_option autoImplicit false
noncomputable section

theorem odd_large_classNumber_ne_one_37770
    (D : Nat) (hD : 1426572900 ≤ D)
    [Fact ((D : Int)%4=3)] (hsq : Squarefree D) :
    NumberField.classNumber
      (QuadraticField (((D : Int)+1)/4)) ≠ 1 := by
  by_cases hmax : D < 196^4
  case neg => exact Threshold196.odd_large_classNumber_ne_one_196 D (by omega) hsq
  intro hc
  have hupper := Phase486.thin_original_gram_upper_195 D hD hmax
  have hlower := Phase486.original_source_corrected_lower_195 D hD hmax hsq hc
  exact Phase483.scalar_collision_37770 (Real.log D) (Phase486.originalSourceValue D)
    (Phase485.log_floor_from_195 D hD) hupper hlower

/-- Preserve the original odd/even maximal-order chart split. -/
theorem imaginaryQuadratic_large_classNumber_ne_one_37770
    (d : Nat) [Fact (0 < d)] (hsq : Squarefree d)
    (hd : 1426572900 ≤ d) :
    NumberField.classNumber (ImaginaryQuadraticField d) ≠ 1 := by
  rcases squarefree_mod_four_cases d hsq with ho | he
  · letI : Fact ((d : Int)%4=3) := ⟨ho⟩
    intro hc
    have hh := classNumber_one_of_field_equiv _ _
      (quadraticChartEquiv d) hc
    exact odd_large_classNumber_ne_one_37770 d hd hsq hh
  · letI : Fact ((d : Int)%4=1 ∨ (d : Int)%4=2) := ⟨he⟩
    exact even_classNumber_ne_one d hsq (by omega)

/-- Bound on the ACTUAL absolute field discriminant, not on a
source-parameter or determinant substituted for that field invariant. -/
theorem imaginaryQuadratic_classNumber_one_discriminant_bound_37770
    (d : Nat) [Fact (0 < d)] (hsq : Squarefree d)
    (hc : NumberField.classNumber (ImaginaryQuadraticField d)=1) :
    (NumberField.discr (ImaginaryQuadraticField d)).natAbs <
      1426572900 := by
  have hrad : d < 1426572900 := by
    by_contra h
    exact imaginaryQuadratic_large_classNumber_ne_one_37770 d hsq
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
theorem totallyComplex_degree_two_classNumber_one_discriminant_bound_37770
    (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyComplex K]
    (hdegree : Module.finrank Rat K = 2)
    (hc : NumberField.classNumber K = 1) :
    (NumberField.discr K).natAbs < 1426572900 := by
  obtain ⟨d,hd,hsq,a,ha⟩ :=
    exists_squarefree_root_of_totallyComplex_degree_two K hdegree
  letI : Fact (0<d) := ⟨hd⟩
  let e := imaginaryQuadraticEquivOfRoot d K a ha hdegree
  have hcan := classNumber_one_of_field_equiv K
    (ImaginaryQuadraticField d) e.symm hc
  rw [NumberField.discr_eq_discr_of_algEquiv K e.symm]
  exact imaginaryQuadratic_classNumber_one_discriminant_bound_37770
    d hsq hcan

theorem odd_large_classNumber_ne_one_37800
    (D : Nat) (hD : 1428840000 ≤ D)
    [Fact ((D : Int)%4=3)] (hsq : Squarefree D) :
    NumberField.classNumber
      (QuadraticField (((D : Int)+1)/4)) ≠ 1 := by
  exact odd_large_classNumber_ne_one_37770 D (by omega) hsq

theorem imaginaryQuadratic_large_classNumber_ne_one_37800
    (d : Nat) [Fact (0 < d)] (hsq : Squarefree d)
    (hd : 1428840000 ≤ d) :
    NumberField.classNumber (ImaginaryQuadraticField d) ≠ 1 := by
  exact imaginaryQuadratic_large_classNumber_ne_one_37770 d hsq (by omega)

theorem imaginaryQuadratic_classNumber_one_discriminant_bound_37800
    (d : Nat) [Fact (0 < d)] (hsq : Squarefree d)
    (hc : NumberField.classNumber (ImaginaryQuadraticField d)=1) :
    (NumberField.discr (ImaginaryQuadraticField d)).natAbs <
      1428840000 := by
  exact lt_trans (imaginaryQuadratic_classNumber_one_discriminant_bound_37770 d hsq hc) (by norm_num)

theorem totallyComplex_degree_two_classNumber_one_discriminant_bound_37800
    (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyComplex K]
    (hdegree : Module.finrank Rat K = 2)
    (hc : NumberField.classNumber K = 1) :
    (NumberField.discr K).natAbs < 1428840000 := by
  exact lt_trans (totallyComplex_degree_two_classNumber_one_discriminant_bound_37770 K hdegree hc) (by norm_num)

theorem odd_large_classNumber_ne_one_38000
    (D : Nat) (hD : 1444000000 ≤ D)
    [Fact ((D : Int)%4=3)] (hsq : Squarefree D) :
    NumberField.classNumber
      (QuadraticField (((D : Int)+1)/4)) ≠ 1 := by
  exact odd_large_classNumber_ne_one_37770 D (by omega) hsq

theorem imaginaryQuadratic_large_classNumber_ne_one_38000
    (d : Nat) [Fact (0 < d)] (hsq : Squarefree d)
    (hd : 1444000000 ≤ d) :
    NumberField.classNumber (ImaginaryQuadraticField d) ≠ 1 := by
  exact imaginaryQuadratic_large_classNumber_ne_one_37770 d hsq (by omega)

theorem imaginaryQuadratic_classNumber_one_discriminant_bound_38000
    (d : Nat) [Fact (0 < d)] (hsq : Squarefree d)
    (hc : NumberField.classNumber (ImaginaryQuadraticField d)=1) :
    (NumberField.discr (ImaginaryQuadraticField d)).natAbs <
      1444000000 := by
  exact lt_trans (imaginaryQuadratic_classNumber_one_discriminant_bound_37770 d hsq hc) (by norm_num)

theorem totallyComplex_degree_two_classNumber_one_discriminant_bound_38000
    (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyComplex K]
    (hdegree : Module.finrank Rat K = 2)
    (hc : NumberField.classNumber K = 1) :
    (NumberField.discr K).natAbs < 1444000000 := by
  exact lt_trans (totallyComplex_degree_two_classNumber_one_discriminant_bound_37770 K hdegree hc) (by norm_num)

theorem odd_large_classNumber_ne_one_195
    (D : Nat) (hD : (195 : Nat)^4 ≤ D)
    [Fact ((D : Int)%4=3)] (hsq : Squarefree D) :
    NumberField.classNumber
      (QuadraticField (((D : Int)+1)/4)) ≠ 1 := by
  exact odd_large_classNumber_ne_one_37770 D (by omega) hsq

theorem imaginaryQuadratic_large_classNumber_ne_one_195
    (d : Nat) [Fact (0 < d)] (hsq : Squarefree d)
    (hd : (195 : Nat)^4 ≤ d) :
    NumberField.classNumber (ImaginaryQuadraticField d) ≠ 1 := by
  exact imaginaryQuadratic_large_classNumber_ne_one_37770 d hsq (by omega)

theorem imaginaryQuadratic_classNumber_one_discriminant_bound_195
    (d : Nat) [Fact (0 < d)] (hsq : Squarefree d)
    (hc : NumberField.classNumber (ImaginaryQuadraticField d)=1) :
    (NumberField.discr (ImaginaryQuadraticField d)).natAbs <
      (195 : Nat)^4 := by
  exact lt_trans (imaginaryQuadratic_classNumber_one_discriminant_bound_37770 d hsq hc) (by norm_num)

theorem totallyComplex_degree_two_classNumber_one_discriminant_bound_195
    (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyComplex K]
    (hdegree : Module.finrank Rat K = 2)
    (hc : NumberField.classNumber K = 1) :
    (NumberField.discr K).natAbs < (195 : Nat)^4 := by
  exact lt_trans (totallyComplex_degree_two_classNumber_one_discriminant_bound_37770 K hdegree hc) (by norm_num)

/-- Exact rational fourth-power regression. -/
theorem fourth_power_195_control :
    (195 : Nat)^4 = 1445900625 ∧
    1445900625 < (315 : Nat)^4 := by
  norm_num

end
end TenthDiscriminant.Threshold195



/-! Contract the NEW determinant cutoff using the bounded Phase269
certificate, rather than calling an older global classification. -/
namespace TenthDiscriminant.Threshold195
set_option autoImplicit false
noncomputable section

theorem canonical_radicand_le_163_via_195 (d : Nat) [Fact (0 < d)]
    (hsq : Squarefree d)
    (hc : NumberField.classNumber (ImaginaryQuadraticField d) = 1) :
    d ≤ 163 := by
  by_contra hn
  have hd : d < (195 : Nat)^4 := by
    by_contra hh
    exact imaginaryQuadratic_large_classNumber_ne_one_195 d hsq (by omega) hc
  exact Phase269.classNumber_ne_one_below_322_of_large d hsq (by omega)
    (lt_trans hd (by norm_num : (195 : Nat)^4 < (322 : Nat)^4)) hc

theorem field_discriminant_mem_via_195
    (K : Type*) [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    (hdegree : Module.finrank Rat K = 2)
    (hc : NumberField.classNumber K = 1) :
    NumberField.discr K ∈ ([-4,-8,-3,-7,-11,-19,-43,-67,-163] : List Int) := by
  obtain ⟨d,hd,hsq,a,ha⟩ :=
    exists_squarefree_root_of_totallyComplex_degree_two K hdegree
  letI : Fact (0 < d) := ⟨hd⟩
  let e := imaginaryQuadraticEquivOfRoot d K a ha hdegree
  have hcan := classNumber_one_of_field_equiv K (ImaginaryQuadraticField d) e.symm hc
  have hr := canonical_radicand_le_163_via_195 d hsq hcan
  have hdisc : (NumberField.discr (ImaginaryQuadraticField d)).natAbs ≤ 652 := by
    rw [imaginaryQuadratic_discr_natAbs d hsq]
    dsimp [absoluteDiscriminantParameter]
    split_ifs <;> omega
  rw [NumberField.discr_eq_discr_of_algEquiv K e.symm]
  exact phase381_actual_discriminant_candidates_below_653 d hsq hcan hdisc

theorem field_discriminant_abs_le_163_via_195
    (K : Type*) [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    (hdegree : Module.finrank Rat K = 2)
    (hc : NumberField.classNumber K = 1) :
    (NumberField.discr K).natAbs ≤ 163 := by
  have hm := field_discriminant_mem_via_195 K hdegree hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with h | h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num

end
end TenthDiscriminant.Threshold195



namespace TenthDiscriminant.Threshold195
open FirstCertificate
open scoped BigOperators Classical
set_option autoImplicit false
noncomputable section

theorem odd_large_classNumber_ne_one_37616
    (D : Nat) (hD : 1414963456 ≤ D)
    [Fact ((D : Int)%4=3)] (hsq : Squarefree D) :
    NumberField.classNumber
      (QuadraticField (((D : Int)+1)/4)) ≠ 1 := by
  by_cases hmax : D < 195^4
  case neg => exact odd_large_classNumber_ne_one_195 D (by omega) hsq
  intro hc
  have hupper := Phase490.thin_original_gram_upper_195 D (by omega) hmax
  have hlower := Phase490.original_source_corrected_lower_195 D (by omega) hmax hsq hc
  exact Phase483.scalar_collision_37616 (Real.log D) (Phase490.originalSourceValue D)
    (Phase490.log_floor_from_195 D (by omega)) hupper hlower

/-- Preserve the original odd/even maximal-order chart split. -/
theorem imaginaryQuadratic_large_classNumber_ne_one_37616
    (d : Nat) [Fact (0 < d)] (hsq : Squarefree d)
    (hd : 1414963456 ≤ d) :
    NumberField.classNumber (ImaginaryQuadraticField d) ≠ 1 := by
  rcases squarefree_mod_four_cases d hsq with ho | he
  · letI : Fact ((d : Int)%4=3) := ⟨ho⟩
    intro hc
    have hh := classNumber_one_of_field_equiv _ _
      (quadraticChartEquiv d) hc
    exact odd_large_classNumber_ne_one_37616 d hd hsq hh
  · letI : Fact ((d : Int)%4=1 ∨ (d : Int)%4=2) := ⟨he⟩
    exact even_classNumber_ne_one d hsq (by omega)

/-- Bound on the ACTUAL absolute field discriminant, not on a
source-parameter or determinant substituted for that field invariant. -/
theorem imaginaryQuadratic_classNumber_one_discriminant_bound_37616
    (d : Nat) [Fact (0 < d)] (hsq : Squarefree d)
    (hc : NumberField.classNumber (ImaginaryQuadraticField d)=1) :
    (NumberField.discr (ImaginaryQuadraticField d)).natAbs <
      1414963456 := by
  have hrad : d < 1414963456 := by
    by_contra h
    exact imaginaryQuadratic_large_classNumber_ne_one_37616 d hsq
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
theorem totallyComplex_degree_two_classNumber_one_discriminant_bound_37616
    (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyComplex K]
    (hdegree : Module.finrank Rat K = 2)
    (hc : NumberField.classNumber K = 1) :
    (NumberField.discr K).natAbs < 1414963456 := by
  obtain ⟨d,hd,hsq,a,ha⟩ :=
    exists_squarefree_root_of_totallyComplex_degree_two K hdegree
  letI : Fact (0<d) := ⟨hd⟩
  let e := imaginaryQuadraticEquivOfRoot d K a ha hdegree
  have hcan := classNumber_one_of_field_equiv K
    (ImaginaryQuadraticField d) e.symm hc
  rw [NumberField.discr_eq_discr_of_algEquiv K e.symm]
  exact imaginaryQuadratic_classNumber_one_discriminant_bound_37616
    d hsq hcan

theorem odd_large_classNumber_ne_one_37620
    (D : Nat) (hD : 1415264400 ≤ D)
    [Fact ((D : Int)%4=3)] (hsq : Squarefree D) :
    NumberField.classNumber
      (QuadraticField (((D : Int)+1)/4)) ≠ 1 := by
  exact odd_large_classNumber_ne_one_37616 D (by omega) hsq

theorem imaginaryQuadratic_large_classNumber_ne_one_37620
    (d : Nat) [Fact (0 < d)] (hsq : Squarefree d)
    (hd : 1415264400 ≤ d) :
    NumberField.classNumber (ImaginaryQuadraticField d) ≠ 1 := by
  exact imaginaryQuadratic_large_classNumber_ne_one_37616 d hsq (by omega)

theorem imaginaryQuadratic_classNumber_one_discriminant_bound_37620
    (d : Nat) [Fact (0 < d)] (hsq : Squarefree d)
    (hc : NumberField.classNumber (ImaginaryQuadraticField d)=1) :
    (NumberField.discr (ImaginaryQuadraticField d)).natAbs <
      1415264400 := by
  exact lt_trans (imaginaryQuadratic_classNumber_one_discriminant_bound_37616 d hsq hc) (by norm_num)

theorem totallyComplex_degree_two_classNumber_one_discriminant_bound_37620
    (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyComplex K]
    (hdegree : Module.finrank Rat K = 2)
    (hc : NumberField.classNumber K = 1) :
    (NumberField.discr K).natAbs < 1415264400 := by
  exact lt_trans (totallyComplex_degree_two_classNumber_one_discriminant_bound_37616 K hdegree hc) (by norm_num)


theorem odd_large_classNumber_ne_one_37628
    (D : Nat) (hD : 1415866384 ≤ D)
    [Fact ((D : Int)%4=3)] (hsq : Squarefree D) :
    NumberField.classNumber
      (QuadraticField (((D : Int)+1)/4)) ≠ 1 := by
  exact odd_large_classNumber_ne_one_37620 D (by omega) hsq

theorem imaginaryQuadratic_large_classNumber_ne_one_37628
    (d : Nat) [Fact (0 < d)] (hsq : Squarefree d)
    (hd : 1415866384 ≤ d) :
    NumberField.classNumber (ImaginaryQuadraticField d) ≠ 1 := by
  exact imaginaryQuadratic_large_classNumber_ne_one_37620 d hsq (by omega)

theorem imaginaryQuadratic_classNumber_one_discriminant_bound_37628
    (d : Nat) [Fact (0 < d)] (hsq : Squarefree d)
    (hc : NumberField.classNumber (ImaginaryQuadraticField d)=1) :
    (NumberField.discr (ImaginaryQuadraticField d)).natAbs <
      1415866384 := by
  exact lt_trans (imaginaryQuadratic_classNumber_one_discriminant_bound_37620 d hsq hc) (by norm_num)

theorem totallyComplex_degree_two_classNumber_one_discriminant_bound_37628
    (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyComplex K]
    (hdegree : Module.finrank Rat K = 2)
    (hc : NumberField.classNumber K = 1) :
    (NumberField.discr K).natAbs < 1415866384 := by
  exact lt_trans (totallyComplex_degree_two_classNumber_one_discriminant_bound_37620 K hdegree hc) (by norm_num)


theorem odd_large_classNumber_ne_one_194
    (D : Nat) (hD : (194 : Nat)^4 ≤ D)
    [Fact ((D : Int)%4=3)] (hsq : Squarefree D) :
    NumberField.classNumber
      (QuadraticField (((D : Int)+1)/4)) ≠ 1 := by
  exact odd_large_classNumber_ne_one_37628 D (by omega) hsq

theorem imaginaryQuadratic_large_classNumber_ne_one_194
    (d : Nat) [Fact (0 < d)] (hsq : Squarefree d)
    (hd : (194 : Nat)^4 ≤ d) :
    NumberField.classNumber (ImaginaryQuadraticField d) ≠ 1 := by
  exact imaginaryQuadratic_large_classNumber_ne_one_37628 d hsq (by omega)

theorem imaginaryQuadratic_classNumber_one_discriminant_bound_194
    (d : Nat) [Fact (0 < d)] (hsq : Squarefree d)
    (hc : NumberField.classNumber (ImaginaryQuadraticField d)=1) :
    (NumberField.discr (ImaginaryQuadraticField d)).natAbs <
      (194 : Nat)^4 := by
  exact lt_trans (imaginaryQuadratic_classNumber_one_discriminant_bound_37628 d hsq hc) (by norm_num)

theorem totallyComplex_degree_two_classNumber_one_discriminant_bound_194
    (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyComplex K]
    (hdegree : Module.finrank Rat K = 2)
    (hc : NumberField.classNumber K = 1) :
    (NumberField.discr K).natAbs < (194 : Nat)^4 := by
  exact lt_trans (totallyComplex_degree_two_classNumber_one_discriminant_bound_37628 K hdegree hc) (by norm_num)


theorem odd_large_classNumber_ne_one_37692
    (D : Nat) (hD : 1420686864 ≤ D)
    [Fact ((D : Int)%4=3)] (hsq : Squarefree D) :
    NumberField.classNumber
      (QuadraticField (((D : Int)+1)/4)) ≠ 1 := by
  exact odd_large_classNumber_ne_one_194 D (by omega) hsq

theorem imaginaryQuadratic_large_classNumber_ne_one_37692
    (d : Nat) [Fact (0 < d)] (hsq : Squarefree d)
    (hd : 1420686864 ≤ d) :
    NumberField.classNumber (ImaginaryQuadraticField d) ≠ 1 := by
  exact imaginaryQuadratic_large_classNumber_ne_one_194 d hsq (by omega)

theorem imaginaryQuadratic_classNumber_one_discriminant_bound_37692
    (d : Nat) [Fact (0 < d)] (hsq : Squarefree d)
    (hc : NumberField.classNumber (ImaginaryQuadraticField d)=1) :
    (NumberField.discr (ImaginaryQuadraticField d)).natAbs <
      1420686864 := by
  exact lt_trans (imaginaryQuadratic_classNumber_one_discriminant_bound_194 d hsq hc) (by norm_num)

theorem totallyComplex_degree_two_classNumber_one_discriminant_bound_37692
    (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyComplex K]
    (hdegree : Module.finrank Rat K = 2)
    (hc : NumberField.classNumber K = 1) :
    (NumberField.discr K).natAbs < 1420686864 := by
  exact lt_trans (totallyComplex_degree_two_classNumber_one_discriminant_bound_194 K hdegree hc) (by norm_num)


theorem odd_large_classNumber_ne_one_37710
    (D : Nat) (hD : 1422044100 ≤ D)
    [Fact ((D : Int)%4=3)] (hsq : Squarefree D) :
    NumberField.classNumber
      (QuadraticField (((D : Int)+1)/4)) ≠ 1 := by
  exact odd_large_classNumber_ne_one_37692 D (by omega) hsq

theorem imaginaryQuadratic_large_classNumber_ne_one_37710
    (d : Nat) [Fact (0 < d)] (hsq : Squarefree d)
    (hd : 1422044100 ≤ d) :
    NumberField.classNumber (ImaginaryQuadraticField d) ≠ 1 := by
  exact imaginaryQuadratic_large_classNumber_ne_one_37692 d hsq (by omega)

theorem imaginaryQuadratic_classNumber_one_discriminant_bound_37710
    (d : Nat) [Fact (0 < d)] (hsq : Squarefree d)
    (hc : NumberField.classNumber (ImaginaryQuadraticField d)=1) :
    (NumberField.discr (ImaginaryQuadraticField d)).natAbs <
      1422044100 := by
  exact lt_trans (imaginaryQuadratic_classNumber_one_discriminant_bound_37692 d hsq hc) (by norm_num)

theorem totallyComplex_degree_two_classNumber_one_discriminant_bound_37710
    (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyComplex K]
    (hdegree : Module.finrank Rat K = 2)
    (hc : NumberField.classNumber K = 1) :
    (NumberField.discr K).natAbs < 1422044100 := by
  exact lt_trans (totallyComplex_degree_two_classNumber_one_discriminant_bound_37692 K hdegree hc) (by norm_num)


theorem odd_large_classNumber_ne_one_37730
    (D : Nat) (hD : 1423552900 ≤ D)
    [Fact ((D : Int)%4=3)] (hsq : Squarefree D) :
    NumberField.classNumber
      (QuadraticField (((D : Int)+1)/4)) ≠ 1 := by
  exact odd_large_classNumber_ne_one_37710 D (by omega) hsq

theorem imaginaryQuadratic_large_classNumber_ne_one_37730
    (d : Nat) [Fact (0 < d)] (hsq : Squarefree d)
    (hd : 1423552900 ≤ d) :
    NumberField.classNumber (ImaginaryQuadraticField d) ≠ 1 := by
  exact imaginaryQuadratic_large_classNumber_ne_one_37710 d hsq (by omega)

theorem imaginaryQuadratic_classNumber_one_discriminant_bound_37730
    (d : Nat) [Fact (0 < d)] (hsq : Squarefree d)
    (hc : NumberField.classNumber (ImaginaryQuadraticField d)=1) :
    (NumberField.discr (ImaginaryQuadraticField d)).natAbs <
      1423552900 := by
  exact lt_trans (imaginaryQuadratic_classNumber_one_discriminant_bound_37710 d hsq hc) (by norm_num)

theorem totallyComplex_degree_two_classNumber_one_discriminant_bound_37730
    (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyComplex K]
    (hdegree : Module.finrank Rat K = 2)
    (hc : NumberField.classNumber K = 1) :
    (NumberField.discr K).natAbs < 1423552900 := by
  exact lt_trans (totallyComplex_degree_two_classNumber_one_discriminant_bound_37710 K hdegree hc) (by norm_num)


theorem odd_large_classNumber_ne_one_37744
    (D : Nat) (hD : 1424609536 ≤ D)
    [Fact ((D : Int)%4=3)] (hsq : Squarefree D) :
    NumberField.classNumber
      (QuadraticField (((D : Int)+1)/4)) ≠ 1 := by
  exact odd_large_classNumber_ne_one_37730 D (by omega) hsq

theorem imaginaryQuadratic_large_classNumber_ne_one_37744
    (d : Nat) [Fact (0 < d)] (hsq : Squarefree d)
    (hd : 1424609536 ≤ d) :
    NumberField.classNumber (ImaginaryQuadraticField d) ≠ 1 := by
  exact imaginaryQuadratic_large_classNumber_ne_one_37730 d hsq (by omega)

theorem imaginaryQuadratic_classNumber_one_discriminant_bound_37744
    (d : Nat) [Fact (0 < d)] (hsq : Squarefree d)
    (hc : NumberField.classNumber (ImaginaryQuadraticField d)=1) :
    (NumberField.discr (ImaginaryQuadraticField d)).natAbs <
      1424609536 := by
  exact lt_trans (imaginaryQuadratic_classNumber_one_discriminant_bound_37730 d hsq hc) (by norm_num)

theorem totallyComplex_degree_two_classNumber_one_discriminant_bound_37744
    (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyComplex K]
    (hdegree : Module.finrank Rat K = 2)
    (hc : NumberField.classNumber K = 1) :
    (NumberField.discr K).natAbs < 1424609536 := by
  exact lt_trans (totallyComplex_degree_two_classNumber_one_discriminant_bound_37730 K hdegree hc) (by norm_num)


end
end TenthDiscriminant.Threshold195

#print axioms TenthDiscriminant.Threshold195.totallyComplex_degree_two_classNumber_one_discriminant_bound_37616
#print axioms TenthDiscriminant.Threshold195.totallyComplex_degree_two_classNumber_one_discriminant_bound_37620
#print axioms TenthDiscriminant.Threshold195.totallyComplex_degree_two_classNumber_one_discriminant_bound_37628
#print axioms TenthDiscriminant.Threshold195.totallyComplex_degree_two_classNumber_one_discriminant_bound_194
#print axioms TenthDiscriminant.Threshold195.totallyComplex_degree_two_classNumber_one_discriminant_bound_37692
#print axioms TenthDiscriminant.Threshold195.totallyComplex_degree_two_classNumber_one_discriminant_bound_37710
#print axioms TenthDiscriminant.Threshold195.totallyComplex_degree_two_classNumber_one_discriminant_bound_37730
#print axioms TenthDiscriminant.Threshold195.totallyComplex_degree_two_classNumber_one_discriminant_bound_37744
#print axioms TenthDiscriminant.Phase491.prime_tail_491
#audit_namespace TenthDiscriminant.Phase491
#print axioms TenthDiscriminant.Phase476.prime_tail_489
#print axioms TenthDiscriminant.Phase476.block_shifted
#print axioms TenthDiscriminant.Phase486.thin_original_gram_upper_195
#print axioms TenthDiscriminant.Phase486.original_source_corrected_lower_195
#print axioms TenthDiscriminant.Threshold195.totallyComplex_degree_two_classNumber_one_discriminant_bound_37770
#print axioms TenthDiscriminant.Threshold195.totallyComplex_degree_two_classNumber_one_discriminant_bound_37800
#print axioms TenthDiscriminant.Threshold195.totallyComplex_degree_two_classNumber_one_discriminant_bound_38000
#print axioms TenthDiscriminant.Threshold195.totallyComplex_degree_two_classNumber_one_discriminant_bound_195
#print axioms TenthDiscriminant.Threshold195.field_discriminant_abs_le_163_via_195
#audit_namespace TenthDiscriminant.Phase486
#audit_namespace TenthDiscriminant.Threshold195
