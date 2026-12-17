import TenthDiscriminant.Phase479Aspect28Lower
import TenthDiscriminant.Phase480Aspect28Geometry
import TenthDiscriminant.Phase481Aspect28Domain196

/-! Phase482: compose the independently staged arithmetic and geometry
on one and the same aspect-28 Gram observable. Candidate, not verified. -/
namespace TenthDiscriminant.Phase482
open TenthDiscriminant FirstCertificate
open scoped BigOperators Classical
set_option autoImplicit false
noncomputable section

/-- One actual source chart: R=floor(D/4), S=floor(R/28),
rho=ceil(.4041*D^(3/4)). No old aspect-25 observable is substituted. -/
def originalSourceValue (D : Nat) : Real :=
  Real.log ((integerRectangularTraceGram
    (ellipsePairs D (Phase481.radius196 D)) D
    (Phase481.S28 D) (Tuned.R D) (Phase481.S28 D)).det : Real) /
      comparisonScale (Tuned.R D) (Phase481.S28 D)

theorem thin_original_gram_upper_196 (D : Nat) (hD : (196 : Nat)^4 ≤ D) :
    originalSourceValue D ≤
      (89/112 : Real)*Real.log D-10435/10000-2438/100000 := by
  unfold originalSourceValue
  obtain ⟨hs,hr,h28,hK,hrho,hrhoS⟩ := Phase481.stronger_dimensions_196 D hD
  have hD0 : 0 < D := by omega
  have hcount := (Phase481.count_capacity_196 D hD).1
  have hcard : 2*(Tuned.R D-1)+(Phase481.S28 D-1) <
      (ellipsePairs D (Phase481.radius196 D)).card := by omega
  have hRrho := (Phase481.radius_guards_196 D hD).2
  have hn := ellipsePairs_card_le_padded_upper_count D D (Phase481.radius196 D)
    (ellipseVerticalBound D (Phase481.radius196 D)) hD0 le_rfl le_rfl
  have hn' := hn.trans (Phase481.count_le_196 D hD)
  have hnpos : 0 < 4*(D : Real) := by
    have hDpos : (0 : Real) < D := by exact_mod_cast hD0
    positivity
  have hbound (q : Int × Int) (hq : q ∈ ellipsePairs D (Phase481.radius196 D)) :
      ‖pairEval D q‖ ≤ Phase481.radius196 D := by
    apply ellipsePoint_norm_le D (Phase481.radius196 D) hD0
    exact Finset.mem_image.mpr ⟨q,hq,rfl⟩
  have hupper := Phase480.normalized_original_gram_upper
    (ellipsePairs D (Phase481.radius196 D)) D (Tuned.R D) (Phase481.S28 D)
    (Phase481.radius196 D) (4*(D : Real))
    hD0 hs h28 hK hrho hrhoS hRrho hcard hnpos hn' hbound
  linarith only [hupper,Phase481.normalized_upper_196 D hD]

theorem original_source_corrected_lower_196
    (D : Nat) (hD : (196 : Nat)^4 ≤ D)
    [Fact ((D : Int)%4=3)] (hsq : Squarefree D)
    (hc : NumberField.classNumber (QuadraticField (((D : Int)+1)/4)) = 1) :
    (999997/1000000 : Real)*Real.log D-5933/1000+
      9189/100000+22793/100000+693147/4000000+
      1681/100000+1243/100000+8075/1000000 ≤ originalSourceValue D := by
  unfold originalSourceValue
  obtain ⟨hs,hr,h28,hK,hrho,hrhoS⟩ := Phase481.stronger_dimensions_196 D hD
  obtain ⟨hcount,hCS⟩ := Phase481.count_capacity_196 D hD
  have hC : 0 < (ellipsePairs D (Phase481.radius196 D)).card := by omega
  have hRC : Tuned.R D ≤ (ellipsePairs D (Phase481.radius196 D)).card := by omega
  have hselect := Nat.mul_le_mul_right (Phase481.S28 D) hRC
  have hpositive := Phase481.gram_pos_196 D hD
  have hlogR := (Phase481.log_R_bounds_sharp_196 D hD).1
  have hlogD := Phase481.log_floor_from_196 D hD
  have hlog : 2 ≤ Real.log (Tuned.R D) := by linarith only [hlogR,hlogD]
  have hsource := Phase479.original_source_lower D (Phase481.radius196 D)
    (Tuned.R D) (Phase481.S28 D) hsq hc (by omega)
    (Tuned.strict_inertness D) hr (by omega) h28 hK hlog hC hselect hCS hpositive
  have htwo := Phase408.log_two_sharp.1
  linarith only [hsource,hlogR,htwo]

end
end TenthDiscriminant.Phase482

namespace TenthDiscriminant.Threshold196
open FirstCertificate
open scoped BigOperators Classical
set_option autoImplicit false
noncomputable section

theorem odd_large_classNumber_ne_one_196
    (D : Nat) (hD : (196 : Nat)^4 ≤ D)
    [Fact ((D : Int)%4=3)] (hsq : Squarefree D) :
    NumberField.classNumber
      (QuadraticField (((D : Int)+1)/4)) ≠ 1 := by
  intro hc
  have hupper := Phase482.thin_original_gram_upper_196 D hD
  have hlower := Phase482.original_source_corrected_lower_196 D hD hsq hc
  exact Phase479.scalar_collision_196 (Real.log D) (Phase482.originalSourceValue D)
    (Phase481.log_floor_from_196 D hD) hupper hlower

/-- Preserve the original odd/even maximal-order chart split. -/
theorem imaginaryQuadratic_large_classNumber_ne_one_196
    (d : Nat) [Fact (0 < d)] (hsq : Squarefree d)
    (hd : (196 : Nat)^4 ≤ d) :
    NumberField.classNumber (ImaginaryQuadraticField d) ≠ 1 := by
  rcases squarefree_mod_four_cases d hsq with ho | he
  · letI : Fact ((d : Int)%4=3) := ⟨ho⟩
    intro hc
    have hh := classNumber_one_of_field_equiv _ _
      (quadraticChartEquiv d) hc
    exact odd_large_classNumber_ne_one_196 d hd hsq hh
  · letI : Fact ((d : Int)%4=1 ∨ (d : Int)%4=2) := ⟨he⟩
    exact even_classNumber_ne_one d hsq (by omega)

/-- Bound on the ACTUAL absolute field discriminant, not on a
source-parameter or determinant substituted for that field invariant. -/
theorem imaginaryQuadratic_classNumber_one_discriminant_bound_196
    (d : Nat) [Fact (0 < d)] (hsq : Squarefree d)
    (hc : NumberField.classNumber (ImaginaryQuadraticField d)=1) :
    (NumberField.discr (ImaginaryQuadraticField d)).natAbs <
      (196 : Nat)^4 := by
  have hrad : d < (196 : Nat)^4 := by
    by_contra h
    exact imaginaryQuadratic_large_classNumber_ne_one_196 d hsq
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
theorem totallyComplex_degree_two_classNumber_one_discriminant_bound_196
    (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyComplex K]
    (hdegree : Module.finrank Rat K = 2)
    (hc : NumberField.classNumber K = 1) :
    (NumberField.discr K).natAbs < (196 : Nat)^4 := by
  obtain ⟨d,hd,hsq,a,ha⟩ :=
    exists_squarefree_root_of_totallyComplex_degree_two K hdegree
  letI : Fact (0<d) := ⟨hd⟩
  let e := imaginaryQuadraticEquivOfRoot d K a ha hdegree
  have hcan := classNumber_one_of_field_equiv K
    (ImaginaryQuadraticField d) e.symm hc
  rw [NumberField.discr_eq_discr_of_algEquiv K e.symm]
  exact imaginaryQuadratic_classNumber_one_discriminant_bound_196
    d hsq hcan

/-- Exact rational fourth-power regression. -/
theorem fourth_power_196_control :
    (196 : Nat)^4 = 1475789056 ∧
    1475789056 < (315 : Nat)^4 := by
  norm_num

end
end TenthDiscriminant.Threshold196



/-! Contract the NEW determinant cutoff using the bounded Phase269
certificate, rather than calling an older global classification. -/
namespace TenthDiscriminant.Threshold196
set_option autoImplicit false
noncomputable section

theorem canonical_radicand_le_163_via_196 (d : Nat) [Fact (0 < d)]
    (hsq : Squarefree d)
    (hc : NumberField.classNumber (ImaginaryQuadraticField d) = 1) :
    d ≤ 163 := by
  by_contra hn
  have hd : d < (196 : Nat)^4 := by
    by_contra hh
    exact imaginaryQuadratic_large_classNumber_ne_one_196 d hsq (by omega) hc
  exact Phase269.classNumber_ne_one_below_322_of_large d hsq (by omega)
    (lt_trans hd (by norm_num : (196 : Nat)^4 < (322 : Nat)^4)) hc

theorem field_discriminant_mem_via_196
    (K : Type*) [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    (hdegree : Module.finrank Rat K = 2)
    (hc : NumberField.classNumber K = 1) :
    NumberField.discr K ∈ ([-4,-8,-3,-7,-11,-19,-43,-67,-163] : List Int) := by
  obtain ⟨d,hd,hsq,a,ha⟩ :=
    exists_squarefree_root_of_totallyComplex_degree_two K hdegree
  letI : Fact (0 < d) := ⟨hd⟩
  let e := imaginaryQuadraticEquivOfRoot d K a ha hdegree
  have hcan := classNumber_one_of_field_equiv K (ImaginaryQuadraticField d) e.symm hc
  have hr := canonical_radicand_le_163_via_196 d hsq hcan
  have hdisc : (NumberField.discr (ImaginaryQuadraticField d)).natAbs ≤ 652 := by
    rw [imaginaryQuadratic_discr_natAbs d hsq]
    dsimp [absoluteDiscriminantParameter]
    split_ifs <;> omega
  rw [NumberField.discr_eq_discr_of_algEquiv K e.symm]
  exact phase381_actual_discriminant_candidates_below_653 d hsq hcan hdisc

theorem field_discriminant_abs_le_163_via_196
    (K : Type*) [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    (hdegree : Module.finrank Rat K = 2)
    (hc : NumberField.classNumber K = 1) :
    (NumberField.discr K).natAbs ≤ 163 := by
  have hm := field_discriminant_mem_via_196 K hdegree hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with h | h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num

end
end TenthDiscriminant.Threshold196



#print axioms TenthDiscriminant.Phase482.thin_original_gram_upper_196
#print axioms TenthDiscriminant.Phase482.original_source_corrected_lower_196
#print axioms TenthDiscriminant.Threshold196.totallyComplex_degree_two_classNumber_one_discriminant_bound_196
#print axioms TenthDiscriminant.Threshold196.field_discriminant_abs_le_163_via_196
#audit_namespace TenthDiscriminant.Phase482
#audit_namespace TenthDiscriminant.Threshold196
