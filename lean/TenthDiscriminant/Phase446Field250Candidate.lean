import TenthDiscriminant.Phase444MaskedBudget
import TenthDiscriminant.Phase445Domain250

/-! Phase446: glue independently staged upper and lower source
transports at one named observable. The final field theorem remains
a candidate until exact-head compilation and axiom checks. -/
namespace TenthDiscriminant.Phase446
open TenthDiscriminant FirstCertificate
open scoped BigOperators Classical
set_option autoImplicit false
noncomputable section

/-- Single overlap interface for the geometry and arithmetic fibers:
the original ellipse, ordinary jets, trace Gram, and normalization. -/
def originalSourceValue (D : Nat) : Real :=
  Real.log ((integerRectangularTraceGram
    (ellipsePairs D (Tuned.radius256 D)) D
    (Tuned.S D) (Tuned.R D) (Tuned.S D)).det : Real) /
      comparisonScale (Tuned.R D) (Tuned.S D)

theorem thin_original_gram_upper_250 (D : Nat) (hD : (250 : Nat)^4 ≤ D) :
    originalSourceValue D ≤
      (4/5 : Real)*Real.log D-105807/100000-29591/1000000 := by
  unfold originalSourceValue
  obtain ⟨hs,hr,h25,hK,hrho,hrhoS⟩ := Tuned.stronger_dimensions_250 D hD
  have hD0 : 0 < D := by omega
  have hcard := Tuned.radius256_interpolation_count_250 D hD
  have hRrho := (Tuned.radius_guards_250 D hD).2
  have hn := ellipsePairs_card_le_padded_upper_count D D (Tuned.radius256 D)
    (ellipseVerticalBound D (Tuned.radius256 D)) hD0 le_rfl le_rfl
  have hn' := hn.trans (Tuned.count_le_250 D hD)
  have hnpos : 0 < 4*(D : Real) := by
    have hDpos : (0 : Real) < D := by exact_mod_cast hD0
    positivity
  have hbound (q : Int × Int) (hq : q ∈ ellipsePairs D (Tuned.radius256 D)) :
      ‖pairEval D q‖ ≤ Tuned.radius256 D := by
    apply ellipsePoint_norm_le D (Tuned.radius256 D) hD0
    exact Finset.mem_image.mpr ⟨q,hq,rfl⟩
  have hupper := Phase444.normalized_original_gram_upper
    (ellipsePairs D (Tuned.radius256 D)) D (Tuned.R D) (Tuned.S D)
    (Tuned.radius256 D) (4*(D : Real))
    hD0 hs h25 hK hrho hrhoS hRrho hcard hnpos hn' hbound
  linarith only [hupper,Tuned.normalized_upper_250 D hD]


theorem original_source_joint_selection_lower_250
    (D : Nat) (hD : (250 : Nat)^4 ≤ D)
    [Fact ((D : Int)%4=3)] (hsq : Squarefree D)
    (hc : NumberField.classNumber (QuadraticField (((D : Int)+1)/4)) = 1) :
    (999997/1000000 : Real)*Real.log D-57103/10000+
      Real.log 2/4+((4659/625000 : Real)-16895455/(625000*(D : Real)))+
      ((6931/1000000 : Real)-2/(Tuned.R D : Real))+
      (111/25000 : Real)+(1386/100000 : Real) ≤ originalSourceValue D := by
  unfold originalSourceValue
  exact Phase445.original_source_joint_selection_lower_250 D hD hsq hc

end
end TenthDiscriminant.Phase446

namespace TenthDiscriminant.Threshold250
open FirstCertificate
open scoped BigOperators Classical
set_option autoImplicit false
noncomputable section

theorem odd_large_classNumber_ne_one_250
    (D : Nat) (hD : (250 : Nat)^4 ≤ D)
    [Fact ((D : Int)%4=3)] (hsq : Squarefree D) :
    NumberField.classNumber
      (QuadraticField (((D : Int)+1)/4)) ≠ 1 := by
  intro hc
  have hupper := Phase446.thin_original_gram_upper_250 D hD
  have hlower := Phase446.original_source_joint_selection_lower_250 D hD hsq hc
  exact Phase445.no_scalar_overlap_250 D hD (Phase446.originalSourceValue D) hupper hlower

/-- Preserve the original odd/even maximal-order chart split. -/
theorem imaginaryQuadratic_large_classNumber_ne_one_250
    (d : Nat) [Fact (0 < d)] (hsq : Squarefree d)
    (hd : (250 : Nat)^4 ≤ d) :
    NumberField.classNumber (ImaginaryQuadraticField d) ≠ 1 := by
  rcases squarefree_mod_four_cases d hsq with ho | he
  · letI : Fact ((d : Int)%4=3) := ⟨ho⟩
    intro hc
    have hh := classNumber_one_of_field_equiv _ _
      (quadraticChartEquiv d) hc
    exact odd_large_classNumber_ne_one_250 d hd hsq hh
  · letI : Fact ((d : Int)%4=1 ∨ (d : Int)%4=2) := ⟨he⟩
    exact even_classNumber_ne_one d hsq (by omega)

/-- Bound on the ACTUAL absolute field discriminant, not on a
source-parameter or determinant substituted for that field invariant. -/
theorem imaginaryQuadratic_classNumber_one_discriminant_bound_250
    (d : Nat) [Fact (0 < d)] (hsq : Squarefree d)
    (hc : NumberField.classNumber (ImaginaryQuadraticField d)=1) :
    (NumberField.discr (ImaginaryQuadraticField d)).natAbs <
      (250 : Nat)^4 := by
  have hrad : d < (250 : Nat)^4 := by
    by_contra h
    exact imaginaryQuadratic_large_classNumber_ne_one_250 d hsq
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
theorem totallyComplex_degree_two_classNumber_one_discriminant_bound_250
    (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyComplex K]
    (hdegree : Module.finrank Rat K = 2)
    (hc : NumberField.classNumber K = 1) :
    (NumberField.discr K).natAbs < (250 : Nat)^4 := by
  obtain ⟨d,hd,hsq,a,ha⟩ :=
    exists_squarefree_root_of_totallyComplex_degree_two K hdegree
  letI : Fact (0<d) := ⟨hd⟩
  let e := imaginaryQuadraticEquivOfRoot d K a ha hdegree
  have hcan := classNumber_one_of_field_equiv K
    (ImaginaryQuadraticField d) e.symm hc
  rw [NumberField.discr_eq_discr_of_algEquiv K e.symm]
  exact imaginaryQuadratic_classNumber_one_discriminant_bound_250
    d hsq hcan

/-- Exact rational fourth-power regression. -/
theorem fourth_power_250_control :
    (250 : Nat)^4 = 3906250000 ∧
    3906250000 < (315 : Nat)^4 := by
  norm_num

end
end TenthDiscriminant.Threshold250



/-! Contract the NEW determinant cutoff using the bounded Phase269
certificate, rather than calling an older global classification. -/
namespace TenthDiscriminant.Threshold250
set_option autoImplicit false
noncomputable section

theorem canonical_radicand_le_163_via_250 (d : Nat) [Fact (0 < d)]
    (hsq : Squarefree d)
    (hc : NumberField.classNumber (ImaginaryQuadraticField d) = 1) :
    d ≤ 163 := by
  by_contra hn
  have hd : d < (250 : Nat)^4 := by
    by_contra hh
    exact imaginaryQuadratic_large_classNumber_ne_one_250 d hsq (by omega) hc
  exact Phase269.classNumber_ne_one_below_322_of_large d hsq (by omega)
    (lt_trans hd (by norm_num : (250 : Nat)^4 < (322 : Nat)^4)) hc

theorem field_discriminant_mem_via_250
    (K : Type*) [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    (hdegree : Module.finrank Rat K = 2)
    (hc : NumberField.classNumber K = 1) :
    NumberField.discr K ∈ ([-4,-8,-3,-7,-11,-19,-43,-67,-163] : List Int) := by
  obtain ⟨d,hd,hsq,a,ha⟩ :=
    exists_squarefree_root_of_totallyComplex_degree_two K hdegree
  letI : Fact (0 < d) := ⟨hd⟩
  let e := imaginaryQuadraticEquivOfRoot d K a ha hdegree
  have hcan := classNumber_one_of_field_equiv K (ImaginaryQuadraticField d) e.symm hc
  have hr := canonical_radicand_le_163_via_250 d hsq hcan
  have hdisc : (NumberField.discr (ImaginaryQuadraticField d)).natAbs ≤ 652 := by
    rw [imaginaryQuadratic_discr_natAbs d hsq]
    dsimp [absoluteDiscriminantParameter]
    split_ifs <;> omega
  rw [NumberField.discr_eq_discr_of_algEquiv K e.symm]
  exact phase381_actual_discriminant_candidates_below_653 d hsq hcan hdisc

theorem field_discriminant_abs_le_163_via_250
    (K : Type*) [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    (hdegree : Module.finrank Rat K = 2)
    (hc : NumberField.classNumber K = 1) :
    (NumberField.discr K).natAbs ≤ 163 := by
  have hm := field_discriminant_mem_via_250 K hdegree hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with h | h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num

end
end TenthDiscriminant.Threshold250



#print axioms TenthDiscriminant.Phase446.thin_original_gram_upper_250
#print axioms TenthDiscriminant.Phase446.original_source_joint_selection_lower_250
#print axioms TenthDiscriminant.Threshold250.totallyComplex_degree_two_classNumber_one_discriminant_bound_250
#print axioms TenthDiscriminant.Threshold250.field_discriminant_abs_le_163_via_250
#audit_namespace TenthDiscriminant.Phase446
#audit_namespace TenthDiscriminant.Threshold250
