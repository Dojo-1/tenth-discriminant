import TenthDiscriminant.Phase408Field256Candidate
import TenthDiscriminant.Phase269Finite321Certified
import TenthDiscriminant.Phase381Finite653
import TenthDiscriminant.RemainingPositiveClassNumber

/-! Compose the checked original Gram bound with the closed bounded
CRT certificate. Keep the radicand, actual discriminant, and Gram
determinant distinct. Do not appeal to the earlier global classification. -/
namespace TenthDiscriminant.Phase432
set_option autoImplicit false
noncomputable section

/-- The arithmetic contraction accepts any certified upper radicand cap
inside the Phase269 domain. -/
theorem radicand_le_163_of_finite_cap (d : Nat) [Fact (0 < d)]
    (hsq : Squarefree d)
    (hc : NumberField.classNumber (ImaginaryQuadraticField d) = 1)
    (hcap : d < (322 : Nat)^4) : d ≤ 163 := by
  by_contra h
  exact Phase269.classNumber_ne_one_below_322_of_large d hsq
    (by omega) hcap hc

/-- Return from the actual determinant-route field bound to the
squarefree radicand before applying the finite CRT certificate. -/
theorem radicand_lt_256_via_gram (d : Nat) [Fact (0 < d)]
    (hsq : Squarefree d)
    (hc : NumberField.classNumber (ImaginaryQuadraticField d) = 1) :
    d < (256 : Nat)^4 := by
  have hb := Threshold256.imaginaryQuadratic_classNumber_one_discriminant_bound_256
    d hsq hc
  rw [imaginaryQuadratic_discr_natAbs d hsq] at hb
  dsimp [absoluteDiscriminantParameter] at hb
  split_ifs at hb <;> omega

theorem radicand_le_163_via_gram_crt (d : Nat) [Fact (0 < d)]
    (hsq : Squarefree d)
    (hc : NumberField.classNumber (ImaginaryQuadraticField d) = 1) :
    d ≤ 163 := by
  exact radicand_le_163_of_finite_cap d hsq hc
    (lt_trans (radicand_lt_256_via_gram d hsq hc)
      (by norm_num : (256 : Nat)^4 < (322 : Nat)^4))

/-- The small gate is separately computed, not a global classifier.
The reverse implication uses the existing positive Minkowski proofs. -/
theorem canonical_classNumber_one_iff_via_gram_crt (d : Nat) [Fact (0 < d)]
    (hsq : Squarefree d) :
    NumberField.classNumber (ImaginaryQuadraticField d) = 1 ↔
      d ∈ ([1,2,3,7,11,19,43,67,163] : List Nat) := by
  constructor
  · intro hc
    have hr := radicand_le_163_via_gram_crt d hsq hc
    exact phase381_classNumber_one_candidates_below_653 d hsq hc (by omega)
  · exact known_nine_classNumber_one d

/-- The signed maximal-order discriminant list, not the radicand list. -/
theorem canonical_discriminant_mem_via_gram_crt (d : Nat) [Fact (0 < d)]
    (hsq : Squarefree d)
    (hc : NumberField.classNumber (ImaginaryQuadraticField d) = 1) :
    NumberField.discr (ImaginaryQuadraticField d) ∈
      ([-4,-8,-3,-7,-11,-19,-43,-67,-163] : List Int) := by
  have hr := radicand_le_163_via_gram_crt d hsq hc
  have hdisc : (NumberField.discr (ImaginaryQuadraticField d)).natAbs ≤ 652 := by
    rw [imaginaryQuadratic_discr_natAbs d hsq]
    dsimp [absoluteDiscriminantParameter]
    split_ifs <;> omega
  exact phase381_actual_discriminant_candidates_below_653 d hsq hc hdisc

/-- Intrinsic field interface: no supplied generator or global classification. -/
theorem field_classNumber_one_iff_via_gram_crt
    (K : Type*) [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    (hdegree : Module.finrank Rat K = 2) :
    NumberField.classNumber K = 1 ↔
      ∃ d : Nat, 0 < d ∧ Squarefree d ∧
        d ∈ ([1,2,3,7,11,19,43,67,163] : List Nat) ∧
        Nonempty (ImaginaryQuadraticField d ≃ₐ[Rat] K) := by
  constructor
  · intro hc
    obtain ⟨d,hd,hsq,a,ha⟩ := exists_squarefree_root_of_totallyComplex_degree_two K hdegree
    letI : Fact (0 < d) := ⟨hd⟩
    let e := imaginaryQuadraticEquivOfRoot d K a ha hdegree
    have hcan := classNumber_one_of_field_equiv K (ImaginaryQuadraticField d) e.symm hc
    exact ⟨d,hd,hsq,(canonical_classNumber_one_iff_via_gram_crt d hsq).mp hcan,⟨e⟩⟩
  · rintro ⟨d,hd,hsq,hmem,⟨e⟩⟩
    letI : Fact (0 < d) := ⟨hd⟩
    exact classNumber_one_of_field_equiv (ImaginaryQuadraticField d) K e
      ((canonical_classNumber_one_iff_via_gram_crt d hsq).mpr hmem)

/-- Actual signed field discriminant, with the original Gram route
and finite contraction both used in the proof. -/
theorem field_discriminant_mem_via_gram_crt
    (K : Type*) [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    (hdegree : Module.finrank Rat K = 2)
    (hc : NumberField.classNumber K = 1) :
    NumberField.discr K ∈ ([-4,-8,-3,-7,-11,-19,-43,-67,-163] : List Int) := by
  obtain ⟨d,hd,hsq,a,ha⟩ := exists_squarefree_root_of_totallyComplex_degree_two K hdegree
  letI : Fact (0 < d) := ⟨hd⟩
  let e := imaginaryQuadraticEquivOfRoot d K a ha hdegree
  have hcan := classNumber_one_of_field_equiv K (ImaginaryQuadraticField d) e.symm hc
  rw [NumberField.discr_eq_discr_of_algEquiv K e.symm]
  exact canonical_discriminant_mem_via_gram_crt d hsq hcan

theorem field_discriminant_abs_le_163_via_gram_crt
    (K : Type*) [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    (hdegree : Module.finrank Rat K = 2)
    (hc : NumberField.classNumber K = 1) :
    (NumberField.discr K).natAbs ≤ 163 := by
  have hm := field_discriminant_mem_via_gram_crt K hdegree hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with h | h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num

end
end TenthDiscriminant.Phase432

#print axioms TenthDiscriminant.Phase432.radicand_le_163_via_gram_crt
#print axioms TenthDiscriminant.Phase432.field_classNumber_one_iff_via_gram_crt
#print axioms TenthDiscriminant.Phase432.field_discriminant_abs_le_163_via_gram_crt
