import TenthDiscriminant.Phase393Guards288
import TenthDiscriminant.Phase363JointLower301

/-! Phase393 sharper scalar envelope for the SAME existing Phase331
prime budget, not an extra determinant factor. Research candidate. -/
namespace TenthDiscriminant.FirstCertificate.Tuned
open TenthDiscriminant.RadialCutoff
open TenthDiscriminant.Phase393
set_option autoImplicit false
noncomputable section

theorem normalized_lower_288 (D : Nat) (hD : (288 : Nat)^4 ≤ D) :
    (999997/1000000 : Real)*Real.log D-58004/10000 ≤
      rawPrimeMassLower (R D) (S D)
        FirstEnderInterval.tailBudget/comparisonScale (R D) (S D) := by
  have hd := dimensions_288 D hD
  have hl := (log_R_bounds_sharp_288 D hD).1
  have hlog := log_floor_from_288 D hD
  have hK := aspect_ratio_sharp_288 D hD
  have hm := rawPrimeMassLower_aspect_ratio (R D) (S D)
    (250001/10000 : Real) hd.1 hd.2.1 (by norm_num) hK (by linarith)
  linarith only [hm,hl]

theorem recovered_normalized_lower_288 (D : Nat)
    (hD : (288 : Nat)^4 ≤ D) :
    (999997/1000000 : Real)*Real.log D-57103/10000 ≤
      recoveredPrimeMassLower (R D) (S D)
        FirstEnderInterval.tailBudget/comparisonScale (R D) (S D) := by
  have hd := dimensions_288 D hD
  have hS : 500000 ≤ S D := hd.2.1
  have h25 : 25*S D ≤ R D := by unfold S; omega
  have hfloor : R D ≤ 25*S D+24 := by unfold S; omega
  have hh := phase200_raw_normalized_add_gain_322 (R D) (S D)
    FirstEnderInterval.tailBudget hS h25 hfloor
  linarith [normalized_lower_288 D hD]

/-- The recovered lower mass remains below the exact original odd
production mass at the smaller domain. -/
theorem recovered_mass_le_exact_odd_288 (D : Nat)
    (hD : (288 : Nat)^4 ≤ D) :
    recoveredPrimeMassLower (R D) (S D)
      FirstEnderInterval.tailBudget ≤ exactOddPrimeMass (R D) (S D) := by
  have hd := dimensions_288 D hD
  have hs : 1 ≤ S D := by omega
  have htail := certifiedPrimeMassLower_antitone_tail
    (R D) (S D) hs FirstEnderInterval.tail_le_budget
  have hrec :
      recoveredPrimeMassLower (R D) (S D)
        FirstEnderInterval.tailBudget ≤
      recoveredPrimeMassLower (R D) (S D) (enderTailIntegral 10000) := by
    unfold recoveredPrimeMassLower
    linarith [htail]
  have hprod := recoveredPrimeMassLower_le_production
    (R D) (S D) (enderTailIntegral 10000) (by omega) hs
  have hmass := enderPrimeMassLower_le_exact_production
    (R D) (S D) 10000 (by omega) hs (by decide) hd.2.2.2.1
  exact hrec.trans (hprod.trans hmass)

end
end TenthDiscriminant.FirstCertificate.Tuned

namespace TenthDiscriminant.Phase393
open scoped BigOperators Classical
open TenthDiscriminant
open TenthDiscriminant.FirstCertificate
open TenthDiscriminant.Phase259
open TenthDiscriminant.Phase331
set_option autoImplicit false
noncomputable section

theorem original_source_joint_normalized_lower_288
    (Q : Finset (Int × Int)) (D : Nat)
    (hD : (288 : Nat)^4 ≤ D)
    [Fact ((D : Int)%4=3)] (hsq : Squarefree D)
    (hc : NumberField.classNumber
       (QuadraticField (((D : Int)+1)/4)) = 1)
    (hpositive : 0 < (integerRectangularTraceGram Q D
      (Tuned.S D) (Tuned.R D) (Tuned.S D)).det) :
    (999997/1000000 : Real)*Real.log D-57103/10000 +
      Real.log 2/4 +
      ((4659/625000 : Real)-16895455/(625000*(D : Real))) +
      ((6931/1000000 : Real)-2/(Tuned.R D : Real)) +
      ((873747/250000000 : Real)-40/(Tuned.R D : Real)) ≤
      Real.log ((integerRectangularTraceGram Q D
        (Tuned.S D) (Tuned.R D) (Tuned.S D)).det : Real) /
          comparisonScale (Tuned.R D) (Tuned.S D) := by
  let R := Tuned.R D
  let S := Tuned.S D
  have hd := Tuned.dimensions_288 D hD
  have hR : 0 < R := by dsimp [R]; omega
  have hS : 0 < S := by dsimp [S]; omega
  have hcap : D ≤ 5*R := by
    change D ≤ 5*(D/4)
    omega
  have hsource := TenthDiscriminant.Phase331.joint_binary_odd_log_of_pos
    Q D R S hsq hc (Tuned.strict_inertness D) hpositive
  have hodd := Tuned.recovered_mass_le_exact_odd_288 D hD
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
         floorMass (p*p) S) : Nat) : Real)*(189/100 : Real)) ≤
        Real.log ((integerRectangularTraceGram Q D S R S).det : Real) := by
    nlinarith only [hsource,hodd,hsplit]
  have hp := comparisonScale_pos R S hR hS
  have hscaled := div_le_div_of_nonneg_right hmass hp.le
  simp only [add_div] at hscaled
  have hbase := Tuned.recovered_normalized_lower_288 D hD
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
  dsimp [R,S] at *
  linarith only [hscaled,hbase,hbin,hthree,hbinary,hten]

end
end TenthDiscriminant.Phase393

#print axioms TenthDiscriminant.Phase393.original_source_joint_normalized_lower_288
