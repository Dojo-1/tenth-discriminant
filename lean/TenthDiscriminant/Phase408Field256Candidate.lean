import TenthDiscriminant.Phase408UniformColumnGain
import TenthDiscriminant.ThinIntegratedEndpoint

/-! Phase408 research candidate: complete source-to-field statement chain.
No claim of a kernel-checked bound until the exact head builds and all
source-fidelity and independent semantic gates pass. -/

namespace TenthDiscriminant.Phase408
open scoped BigOperators Classical
open TenthDiscriminant
open TenthDiscriminant.FirstCertificate
open TenthDiscriminant.Phase259
open TenthDiscriminant.Phase331
set_option autoImplicit false
noncomputable section

theorem original_source_joint_selection_lower_256
    (D : Nat)
    (hD : (256 : Nat)^4 ≤ D)
    [Fact ((D : Int)%4=3)] (hsq : Squarefree D)
    (hc : NumberField.classNumber
       (QuadraticField (((D : Int)+1)/4)) = 1)
    :
    (999997/1000000 : Real)*Real.log D-57103/10000 +
      Real.log 2/4 +
      ((4659/625000 : Real)-16895455/(625000*(D : Real))) +
      ((6931/1000000 : Real)-2/(Tuned.R D : Real)) +
      ((873747/250000000 : Real)-40/(Tuned.R D : Real)) +
      (1386/100000 : Real) ≤
      Real.log ((integerRectangularTraceGram (ellipsePairs D (Tuned.radius256 D)) D
        (Tuned.S D) (Tuned.R D) (Tuned.S D)).det : Real) /
          comparisonScale (Tuned.R D) (Tuned.S D) := by
  let R := Tuned.R D
  let S := Tuned.S D
  let Q := ellipsePairs D (Tuned.radius256 D)
  have hd := Tuned.dimensions_256 D hD
  have hR : 0 < R := by dsimp [R]; omega
  have hS : 0 < S := by dsimp [S]; omega
  have hcap : D ≤ 5*R := by
    change D ≤ 5*(D/4)
    omega
  have hpositive := Tuned.radius256_integer_gram_pos D hD
  obtain ⟨hC,hRC,hCS,hRbig⟩ := radius256_capacity D hD
  have hselect : R*S ≤ Q.card*S := Nat.mul_le_mul_right S hRC
  have hsource := joint_selection_log_of_pos D (Tuned.radius256 D) R S
    hsq hc (by omega) (Tuned.strict_inertness D) hC hselect hpositive
  have hodd := Tuned.recovered_mass_le_exact_odd_256 D hD
  have hsplit := jointOddMass_ge_old_plus_three_five_and_ten
    R S (by omega)
  have hexp : jointBinaryGramExponent R S =
      binaryNullGramExponent R S + 2*R*floorMass 4 S := by
    simpa only [floorMass] using jointBinaryGramExponent_eq_old_add R S
  have hexpReal :
      (jointBinaryGramExponent R S : Real) =
      (binaryNullGramExponent R S : Real) +
      ((2*R*floorMass 4 S : Nat) : Real) := by
    rw [hexp]
    push_cast
    ring
  rw [hexpReal] at hsource
  have hmass :
      (binaryNullGramExponent R S : Real)*Real.log 2 +
      ((2*R*floorMass 4 S : Nat) : Real)*Real.log 2 +
      recoveredPrimeMassLower R S FirstEnderInterval.tailBudget +
      (horizontalPrimeMass R S : Real)/500 +
      (((2*R*(∑ p ∈ TenthDiscriminant.Phase323.oddHorizontalPrimes,
         floorMass (p*p) S) : Nat) : Real)*(189/100 : Real)) +
      extraMass R S Q.card ≤
        Real.log ((integerRectangularTraceGram Q D S R S).det : Real) := by
    nlinarith only [hsource,hodd,hsplit]
  have hp := comparisonScale_pos R S hR hS
  have hscaled := div_le_div_of_nonneg_right hmass hp.le
  simp only [add_div] at hscaled
  have hbase := Tuned.recovered_normalized_lower_256 D hD
  have hbin := normalized_binary_quarter R S hR hS
  have hthree := normalizedHorizontalGain_lower
    D R S (by omega) hR hS hcap (by
      dsimp [R,S]
      rfl)
  change (4659/625000 : Real)-16895455/(625000*(D : Real)) ≤
    ((horizontalPrimeMass R S : Real)/500)/comparisonScale R S at hthree
  have hbinary := normalized_new_horizontal_binary_gain R S hR hS (by
    dsimp [R,S]
    rfl)
  have hten := normalized_ten_prime_horizontal_gain R S hR hS (by
    dsimp [R,S]
    rfl)
  have hextra := normalized_extraMass_lower D hD
  dsimp [R,S,Q] at *
  linarith only [hscaled,hbase,hbin,hthree,hbinary,hten,hextra]

end
end TenthDiscriminant.Phase408

#print axioms TenthDiscriminant.Phase408.original_source_joint_selection_lower_256

namespace TenthDiscriminant.Phase408
open FirstCertificate
set_option autoImplicit false
noncomputable section

/-- Scalar contradiction from exactly the new source lower and upper.
Every error term is weakened explicitly; no numerical log oracle. -/
theorem no_scalar_overlap_256 (D : Nat) (hD : (256 : Nat)^4 ≤ D)
    (L : Real)
    (hupper : L ≤ (4/5 : Real)*Real.log D-106958/100000)
    (hlower : (999997/1000000 : Real)*Real.log D-57103/10000+
      Real.log 2/4+((4659/625000 : Real)-16895455/(625000*(D : Real)))+
      ((6931/1000000 : Real)-2/(Tuned.R D : Real))+
      ((873747/250000000 : Real)-40/(Tuned.R D : Real))+
      (1386/100000 : Real) ≤ L) : False := by
  have hfloor := log_floor_from_256 D hD
  have htwo := log_two_sharp.1
  have hlarge : (4294967296 : Real) ≤ D := by exact_mod_cast hD
  have hDpos : (0 : Real) < D := by linarith
  have hRn := (radius256_capacity D hD).2.2.2
  have hR : (1000000000 : Real) ≤ Tuned.R D := by exact_mod_cast hRn
  have hRpos : (0 : Real) < Tuned.R D := by linarith
  have hd : (16895455 : Real)/(625000*(D : Real)) ≤ 1/100000 := by
    apply (div_le_iff₀ (by positivity : 0 < 625000*(D : Real))).2
    linarith only [hlarge]
  have h2 : (2 : Real)/(Tuned.R D : Real) ≤ 2/1000000000 := by
    apply (div_le_iff₀ hRpos).2
    linarith
  have h40 : (40 : Real)/(Tuned.R D : Real) ≤ 40/1000000000 := by
    apply (div_le_iff₀ hRpos).2
    linarith
  linarith only [hupper,hlower,hfloor,htwo,hd,h2,h40]

end
end TenthDiscriminant.Phase408

#print axioms TenthDiscriminant.Phase408.no_scalar_overlap_256

namespace TenthDiscriminant.Threshold256
open FirstCertificate
open scoped BigOperators Classical
set_option autoImplicit false
noncomputable section

theorem odd_large_classNumber_ne_one_256
    (D : Nat) (hD : (256 : Nat)^4 ≤ D)
    [Fact ((D : Int)%4=3)] (hsq : Squarefree D) :
    NumberField.classNumber
      (QuadraticField (((D : Int)+1)/4)) ≠ 1 := by
  intro hc
  have hupper := Phase408.thin_original_gram_upper_256 D hD
  have hlower := Phase408.original_source_joint_selection_lower_256 D hD hsq hc
  exact Phase408.no_scalar_overlap_256 D hD _ hupper hlower

/-- Preserve the original odd/even maximal-order chart split. -/
theorem imaginaryQuadratic_large_classNumber_ne_one_256
    (d : Nat) [Fact (0 < d)] (hsq : Squarefree d)
    (hd : (256 : Nat)^4 ≤ d) :
    NumberField.classNumber (ImaginaryQuadraticField d) ≠ 1 := by
  rcases squarefree_mod_four_cases d hsq with ho | he
  · letI : Fact ((d : Int)%4=3) := ⟨ho⟩
    intro hc
    have hh := classNumber_one_of_field_equiv _ _
      (quadraticChartEquiv d) hc
    exact odd_large_classNumber_ne_one_256 d hd hsq hh
  · letI : Fact ((d : Int)%4=1 ∨ (d : Int)%4=2) := ⟨he⟩
    exact even_classNumber_ne_one d hsq (by omega)

/-- Bound on the ACTUAL absolute field discriminant, not on a
source-parameter or determinant substituted for that field invariant. -/
theorem imaginaryQuadratic_classNumber_one_discriminant_bound_256
    (d : Nat) [Fact (0 < d)] (hsq : Squarefree d)
    (hc : NumberField.classNumber (ImaginaryQuadraticField d)=1) :
    (NumberField.discr (ImaginaryQuadraticField d)).natAbs <
      (256 : Nat)^4 := by
  have hrad : d < (256 : Nat)^4 := by
    by_contra h
    exact imaginaryQuadratic_large_classNumber_ne_one_256 d hsq
      (by omega) hc
  rw [imaginaryQuadratic_discr_natAbs d hsq]
  rcases squarefree_mod_four_cases d hsq with ho | he
  · simpa [absoluteDiscriminantParameter,ho] using hrad
  · letI : Fact ((d : Int)%4=1 ∨ (d : Int)%4=2) := ⟨he⟩
    have hn := even_classNumber_one_only_one_or_two d hsq hc
    have hnot : ¬ (d : Int)%4=3 := by omega
    simp only [absoluteDiscriminantParameter,if_neg hnot]
    omega

/-- Research-target field statement (uncompiled); depends solely on the source
comparison and the existing maximal-order equivalence transport,
not on the classification of nine Heegner discriminants. -/
theorem totallyComplex_degree_two_classNumber_one_discriminant_bound_256
    (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyComplex K]
    (hdegree : Module.finrank Rat K = 2)
    (hc : NumberField.classNumber K = 1) :
    (NumberField.discr K).natAbs < (256 : Nat)^4 := by
  obtain ⟨d,hd,hsq,a,ha⟩ :=
    exists_squarefree_root_of_totallyComplex_degree_two K hdegree
  letI : Fact (0<d) := ⟨hd⟩
  let e := imaginaryQuadraticEquivOfRoot d K a ha hdegree
  have hcan := classNumber_one_of_field_equiv K
    (ImaginaryQuadraticField d) e.symm hc
  rw [NumberField.discr_eq_discr_of_algEquiv K e.symm]
  exact imaginaryQuadratic_classNumber_one_discriminant_bound_256
    d hsq hcan

/-- Exact rational fourth-power regression. -/
theorem fourth_power_256_control :
    (256 : Nat)^4 = 4294967296 ∧
    4294967296 < (315 : Nat)^4 := by
  norm_num

end
end TenthDiscriminant.Threshold256

#print axioms TenthDiscriminant.Threshold256.totallyComplex_degree_two_classNumber_one_discriminant_bound_256
