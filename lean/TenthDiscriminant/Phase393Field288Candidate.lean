import TenthDiscriminant.Phase393DirectThin288
import TenthDiscriminant.Phase393JointLower288
import TenthDiscriminant.ThinIntegratedEndpoint

/-! Phase393 research candidate: actual-field return for 288^4 via direct
original thin-Gram analytic upper and the SAME existing joint prime
row budget. No Phase392 extra column factor and no nine-field classification.
This module is NOT kernel checked until exact-head Lean receipt exists. -/

namespace TenthDiscriminant.Phase393
open TenthDiscriminant
open TenthDiscriminant.FirstCertificate
set_option autoImplicit false
noncomputable section

theorem strong_scalar_separation_288_with_sharp_radius (D : Nat)
    (hD : (288 : Nat)^4 ≤ D) :
    (4/5 : Real)*Real.log D-9899/10000 <
      (999997/1000000 : Real)*Real.log D-57103/10000 +
      Real.log 2/4 +
      ((4659/625000 : Real)-16895455/(625000*(D : Real))) +
      ((6931/1000000 : Real)-2/(Tuned.R D : Real)) +
      ((873747/250000000 : Real)-40/(Tuned.R D : Real)) := by
  have hlog := log_floor_from_288 D hD
  have hlog2 := TenthDiscriminant.log_two_rational_control.1
  have hDint : 6879707136 ≤ D := by
    have he : (288 : Nat)^4 = 6879707136 := by norm_num
    simpa only [he] using hD
  have hDreal : (6879707136 : Real) ≤ (D : Real) :=
    by exact_mod_cast hDint
  have hDpos : (0 : Real) < D := by linarith
  have hDden : (0 : Real) < 625000*(D : Real) := by positivity
  have hDerr : (16895455 : Real)/(625000*(D : Real)) ≤ 1/100000 := by
    apply (div_le_iff₀ hDden).2
    nlinarith only [hDreal]
  have hRnat : 100000000 ≤ Tuned.R D := by
    unfold Tuned.R envelopeR
    omega
  have hRreal : (100000000 : Real) ≤ Tuned.R D :=
    by exact_mod_cast hRnat
  have hRpos : (0 : Real) < (Tuned.R D : Real) := by linarith
  have hRerr : (2 : Real)/(Tuned.R D : Real) +
      40/(Tuned.R D : Real) ≤ 1/1000000 := by
    calc
      (2 : Real)/(Tuned.R D : Real) +
        40/(Tuned.R D : Real) = 42/(Tuned.R D : Real) := by ring
      _ ≤ 1/1000000 := by
        apply (div_le_iff₀ hRpos).2
        nlinarith only [hRreal]
  linarith only [hlog,hlog2,hDerr,hRerr]

/-- Purely conditional numeric contradiction. NOT a bound on any
field or sampled Gram unless separate same-original-source inequalities
are proved at this weaker domain. -/
theorem no_scalar_overlap_288_with_sharp_radius
    (D : Nat) (hD : (288 : Nat)^4 ≤ D) (g : Real)
    (hUpper : g ≤ (4/5 : Real)*Real.log D-9899/10000)
    (hLower :
      (999997/1000000 : Real)*Real.log D-57103/10000 +
      Real.log 2/4 +
      ((4659/625000 : Real)-16895455/(625000*(D : Real))) +
      ((6931/1000000 : Real)-2/(Tuned.R D : Real)) +
      ((873747/250000000 : Real)-40/(Tuned.R D : Real)) ≤ g) :
    False := by
  have hgap := strong_scalar_separation_288_with_sharp_radius D hD
  linarith


/-- The selected new envelopes do NOT already separate at 287^4.
This is a falsifier of these constants, not of the determinant method. -/
theorem affine_287_not_strict :
    ¬ ((4/5 : Real)*Real.log ((287^4 : Nat) : Real)-9899/10000 <
      (999997/1000000 : Real)*Real.log ((287^4 : Nat) : Real)-57103/10000 +
      Real.log 2/4 +
      ((4659/625000 : Real)-16895455/(625000*((287^4 : Nat) : Real))) +
      ((6931/1000000 : Real)-2/(Tuned.R (287^4) : Real)) +
      ((873747/250000000 : Real)-40/(Tuned.R (287^4) : Real))) := by
  have hu : Real.log ((287^4 : Nat) : Real) ≤
      4*(56595/10000 : Real) := by
    rw [show (287^4 : Nat) = (287 : Nat)^4 by norm_num,
      Nat.cast_pow, Real.log_pow]
    nlinarith only [log_287_enclosure.2]
  have h2 := TenthDiscriminant.log_two_rational_control.2
  have hposR : (0 : Real) < Tuned.R (287^4) := by norm_num [Tuned.R,envelopeR]
  have he1 : (0 : Real) ≤ 16895455/(625000*((287^4 : Nat) : Real)) := by positivity
  have he2 : (0 : Real) ≤ 2/(Tuned.R (287^4) : Real) := by positivity
  have he3 : (0 : Real) ≤ 40/(Tuned.R (287^4) : Real) := by positivity
  intro hbad
  linarith only [hu,h2,he1,he2,he3,hbad]

theorem exact_conservative_scalar_budget :
    ((999997/1000000 : Rat)-4/5)*(226516/10000)-57103/10000+
    6931/40000+4659/625000+6931/1000000+873747/250000000+
    9899/10000-1/100000-1/1000000 = 2491083/2500000000 := by norm_num


end
end TenthDiscriminant.Phase393

namespace TenthDiscriminant.Threshold288
open FirstCertificate
open scoped BigOperators Classical
set_option autoImplicit false
noncomputable section

theorem odd_large_classNumber_ne_one_288
    (D : Nat) (hD : (288 : Nat)^4 ≤ D)
    [Fact ((D : Int)%4=3)] (hsq : Squarefree D) :
    NumberField.classNumber
      (QuadraticField (((D : Int)+1)/4)) ≠ 1 := by
  intro hc
  have hupper := TenthDiscriminant.Phase393.thin_original_gram_upper_288 D hD
  have hpositive := Tuned.thin_original_integer_gram_pos_14 D (by omega)
  have hlower := TenthDiscriminant.Phase393.original_source_joint_normalized_lower_288
    (ellipsePairs D (Tuned.thinRadius D)) D hD hsq hc hpositive
  exact TenthDiscriminant.Phase393.no_scalar_overlap_288_with_sharp_radius
    D hD _ hupper hlower

/-- Preserve the original odd/even maximal-order chart split. -/
theorem imaginaryQuadratic_large_classNumber_ne_one_288
    (d : Nat) [Fact (0 < d)] (hsq : Squarefree d)
    (hd : (288 : Nat)^4 ≤ d) :
    NumberField.classNumber (ImaginaryQuadraticField d) ≠ 1 := by
  rcases squarefree_mod_four_cases d hsq with ho | he
  · letI : Fact ((d : Int)%4=3) := ⟨ho⟩
    intro hc
    have hh := classNumber_one_of_field_equiv _ _
      (quadraticChartEquiv d) hc
    exact odd_large_classNumber_ne_one_288 d hd hsq hh
  · letI : Fact ((d : Int)%4=1 ∨ (d : Int)%4=2) := ⟨he⟩
    exact even_classNumber_ne_one d hsq (by omega)

/-- Bound on the ACTUAL absolute field discriminant, not on a
source-parameter or determinant substituted for that field invariant. -/
theorem imaginaryQuadratic_classNumber_one_discriminant_bound_288
    (d : Nat) [Fact (0 < d)] (hsq : Squarefree d)
    (hc : NumberField.classNumber (ImaginaryQuadraticField d)=1) :
    (NumberField.discr (ImaginaryQuadraticField d)).natAbs <
      (288 : Nat)^4 := by
  have hrad : d < (288 : Nat)^4 := by
    by_contra h
    exact imaginaryQuadratic_large_classNumber_ne_one_288 d hsq
      (by omega) hc
  rw [imaginaryQuadratic_discr_natAbs d hsq]
  rcases squarefree_mod_four_cases d hsq with ho | he
  · simpa [absoluteDiscriminantParameter,ho] using hrad
  · letI : Fact ((d : Int)%4=1 ∨ (d : Int)%4=2) := ⟨he⟩
    have hn := even_classNumber_one_only_one_or_two d hsq hc
    have hnot : ¬ (d : Int)%4=3 := by omega
    simp only [absoluteDiscriminantParameter,if_neg hnot]
    omega

/-- Research-target field statement; depends solely on the source
comparison and the existing maximal-order equivalence transport,
not on the classification of nine Heegner discriminants. -/
theorem totallyComplex_degree_two_classNumber_one_discriminant_bound_288
    (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyComplex K]
    (hdegree : Module.finrank Rat K = 2)
    (hc : NumberField.classNumber K = 1) :
    (NumberField.discr K).natAbs < (288 : Nat)^4 := by
  obtain ⟨d,hd,hsq,a,ha⟩ :=
    exists_squarefree_root_of_totallyComplex_degree_two K hdegree
  letI : Fact (0<d) := ⟨hd⟩
  let e := imaginaryQuadraticEquivOfRoot d K a ha hdegree
  have hcan := classNumber_one_of_field_equiv K
    (ImaginaryQuadraticField d) e.symm hc
  rw [NumberField.discr_eq_discr_of_algEquiv K e.symm]
  exact imaginaryQuadratic_classNumber_one_discriminant_bound_288
    d hsq hcan

/-- Exact rational fourth-power regression. -/
theorem fourth_power_288_control :
    (288 : Nat)^4 = 6879707136 ∧
    6879707136 < (315 : Nat)^4 := by
  norm_num

end
end TenthDiscriminant.Threshold288

#print axioms TenthDiscriminant.Threshold288.totallyComplex_degree_two_classNumber_one_discriminant_bound_288
