import TenthDiscriminant.Phase436DiscreteBudget
import TenthDiscriminant.Phase437Domain252
import TenthDiscriminant.Phase408Field256Candidate
import TenthDiscriminant.Phase269Finite321Certified
import TenthDiscriminant.Phase381Finite653

/-! Phase438 candidate: finish the same-source 252^4 proof.
The ten-prime term replaces its previous lower bound within the ONE
joint odd mass, not an extra divisor. The field transport is separated
from the finite CRT contraction. Exact-head kernel verification required. -/
namespace TenthDiscriminant.Phase438
open scoped BigOperators Classical
open TenthDiscriminant
open TenthDiscriminant.FirstCertificate
open TenthDiscriminant.Phase259 TenthDiscriminant.Phase331
open TenthDiscriminant.Phase323 TenthDiscriminant.Phase408 TenthDiscriminant.Phase437
set_option autoImplicit false
noncomputable section

private theorem log_lower_7 : (1945910/1000000 : Real) ≤ Real.log 7 := by
  have hc : checkPositiveLogBounds 8 7 2 (1945910/1000000) (1945911/1000000) = true := by
    norm_num [checkPositiveLogBounds,binaryLogLowerRat,binaryLogUpperRat,
      oddLogPrefixRat,oddLogRemainderRat,Finset.sum_range_succ]
  have h := checkPositiveLogBounds_sound 8 7 2 (1945910/1000000) (1945911/1000000) hc
  norm_num at h
  linarith only [h.1]

private theorem log_lower_11 : (2397895/1000000 : Real) ≤ Real.log 11 := by
  have hc : checkPositiveLogBounds 8 11 3 (2397895/1000000) (2397896/1000000) = true := by
    norm_num [checkPositiveLogBounds,binaryLogLowerRat,binaryLogUpperRat,
      oddLogPrefixRat,oddLogRemainderRat,Finset.sum_range_succ]
  have h := checkPositiveLogBounds_sound 8 11 3 (2397895/1000000) (2397896/1000000) hc
  norm_num at h
  linarith only [h.1]

private theorem log_lower_13 : (2564949/1000000 : Real) ≤ Real.log 13 := by
  have hc : checkPositiveLogBounds 8 13 3 (2564949/1000000) (2564950/1000000) = true := by
    norm_num [checkPositiveLogBounds,binaryLogLowerRat,binaryLogUpperRat,
      oddLogPrefixRat,oddLogRemainderRat,Finset.sum_range_succ]
  have h := checkPositiveLogBounds_sound 8 13 3 (2564949/1000000) (2564950/1000000) hc
  norm_num at h
  linarith only [h.1]

private theorem log_lower_17 : (2833213/1000000 : Real) ≤ Real.log 17 := by
  have hc : checkPositiveLogBounds 8 17 4 (2833213/1000000) (2833214/1000000) = true := by
    norm_num [checkPositiveLogBounds,binaryLogLowerRat,binaryLogUpperRat,
      oddLogPrefixRat,oddLogRemainderRat,Finset.sum_range_succ]
  have h := checkPositiveLogBounds_sound 8 17 4 (2833213/1000000) (2833214/1000000) hc
  norm_num at h
  linarith only [h.1]

private theorem log_lower_19 : (2944438/1000000 : Real) ≤ Real.log 19 := by
  have hc : checkPositiveLogBounds 8 19 4 (2944438/1000000) (2944439/1000000) = true := by
    norm_num [checkPositiveLogBounds,binaryLogLowerRat,binaryLogUpperRat,
      oddLogPrefixRat,oddLogRemainderRat,Finset.sum_range_succ]
  have h := checkPositiveLogBounds_sound 8 19 4 (2944438/1000000) (2944439/1000000) hc
  norm_num at h
  linarith only [h.1]

private theorem log_lower_23 : (3135494/1000000 : Real) ≤ Real.log 23 := by
  have hc : checkPositiveLogBounds 8 23 4 (3135494/1000000) (3135495/1000000) = true := by
    norm_num [checkPositiveLogBounds,binaryLogLowerRat,binaryLogUpperRat,
      oddLogPrefixRat,oddLogRemainderRat,Finset.sum_range_succ]
  have h := checkPositiveLogBounds_sound 8 23 4 (3135494/1000000) (3135495/1000000) hc
  norm_num at h
  linarith only [h.1]

private theorem log_lower_29 : (3367295/1000000 : Real) ≤ Real.log 29 := by
  have hc : checkPositiveLogBounds 8 29 4 (3367295/1000000) (3367296/1000000) = true := by
    norm_num [checkPositiveLogBounds,binaryLogLowerRat,binaryLogUpperRat,
      oddLogPrefixRat,oddLogRemainderRat,Finset.sum_range_succ]
  have h := checkPositiveLogBounds_sound 8 29 4 (3367295/1000000) (3367296/1000000) hc
  norm_num at h
  linarith only [h.1]

private theorem log_lower_31 : (3433987/1000000 : Real) ≤ Real.log 31 := by
  have hc : checkPositiveLogBounds 8 31 4 (3433987/1000000) (3433988/1000000) = true := by
    norm_num [checkPositiveLogBounds,binaryLogLowerRat,binaryLogUpperRat,
      oddLogPrefixRat,oddLogRemainderRat,Finset.sum_range_succ]
  have h := checkPositiveLogBounds_sound 8 31 4 (3433987/1000000) (3433988/1000000) hc
  norm_num at h
  linarith only [h.1]

private theorem log_lower_37 : (3610917/1000000 : Real) ≤ Real.log 37 := by
  have hc : checkPositiveLogBounds 8 37 5 (3610917/1000000) (3610918/1000000) = true := by
    norm_num [checkPositiveLogBounds,binaryLogLowerRat,binaryLogUpperRat,
      oddLogPrefixRat,oddLogRemainderRat,Finset.sum_range_succ]
  have h := checkPositiveLogBounds_sound 8 37 5 (3610917/1000000) (3610918/1000000) hc
  norm_num at h
  linarith only [h.1]

private theorem log_lower_41 : (3713572/1000000 : Real) ≤ Real.log 41 := by
  have hc : checkPositiveLogBounds 8 41 5 (3713572/1000000) (3713573/1000000) = true := by
    norm_num [checkPositiveLogBounds,binaryLogLowerRat,binaryLogUpperRat,
      oddLogPrefixRat,oddLogRemainderRat,Finset.sum_range_succ]
  have h := checkPositiveLogBounds_sound 8 41 5 (3713572/1000000) (3713573/1000000) hc
  norm_num at h
  linarith only [h.1]



def tenCoeff (p : Nat) : Real :=
  1/((25000001/1000000 : Real)*(p : Real)^2)-2/1000000000

def tenMassNum (p : Nat) : Nat :=
  match p with
  | 7 => 1588494
  | 11 => 792687
  | 13 => 607083
  | 17 => 392134
  | 19 => 326247
  | 23 => 237082
  | 29 => 160149
  | 31 => 142927
  | 37 => 105498
  | 41 => 88358
  | _ => 0

def tenMass (R S : Nat) : Real :=
  ∑ p ∈ oddHorizontalPrimes,
    (2*R*floorMass (p*p) S : Nat)*Real.log (p : Real)

private theorem ten_mass_num_sum :
    (∑ p ∈ oddHorizontalPrimes,tenMassNum p) = 4440659 := by
  decide +kernel

private theorem ten_log_lower (p : Nat) (hp : p ∈ oddHorizontalPrimes) :
    primeLogFloor p ≤ Real.log (p : Real) := by
  simp [oddHorizontalPrimes] at hp
  rcases hp with h|h|h|h|h|h|h|h|h|h <;> subst p
  all_goals first
    | simpa [primeLogFloor] using log_lower_7
    | simpa [primeLogFloor] using log_lower_11
    | simpa [primeLogFloor] using log_lower_13
    | simpa [primeLogFloor] using log_lower_17
    | simpa [primeLogFloor] using log_lower_19
    | simpa [primeLogFloor] using log_lower_23
    | simpa [primeLogFloor] using log_lower_29
    | simpa [primeLogFloor] using log_lower_31
    | simpa [primeLogFloor] using log_lower_37
    | simpa [primeLogFloor] using log_lower_41

private theorem ten_point_constants (p : Nat) (hp : p ∈ oddHorizontalPrimes) :
    0 < p ∧ 0 ≤ tenCoeff p ∧ 0 ≤ primeLogFloor p ∧
      (tenMassNum p : Real)/1000000000 ≤ tenCoeff p*primeLogFloor p := by
  simp [oddHorizontalPrimes] at hp
  rcases hp with h|h|h|h|h|h|h|h|h|h <;> subst p <;>
    norm_num [tenCoeff,primeLogFloor,tenMassNum]

/-- Retain the actual integral floorMass source and its rounding debt. -/
theorem ten_coeff_le_source (R S p : Nat) (hR : 0 < R) (hS : 0 < S)
    (hRbig : 1000000000 ≤ R)
    (hK : (R : Real) ≤ (25000001/1000000 : Real)*S) (hp : 0 < p) :
    tenCoeff p ≤ ((2*R*floorMass (p*p) S : Nat) : Real)/comparisonScale R S := by
  let F := floorMass (p*p) S
  let K : Real := 25000001/1000000
  have hr : (0 : Real) < R := by exact_mod_cast hR
  have hs : (0 : Real) < S := by exact_mod_cast hS
  have hpR : (0 : Real) < p := by exact_mod_cast hp
  have hk : 0 < K := by dsimp [K]; norm_num
  have hr0 : (1000000000 : Real) ≤ R := by exact_mod_cast hRbig
  have hm := floorMass_lower (p*p) S (Nat.mul_pos hp hp)
  have hweak : S*S ≤ 2*(p*p)*F+2*(p*p)*S := by
    apply hm.trans
    change 2*(p*p)*F+(2*(p*p)-1)*S ≤ 2*(p*p)*F+2*(p*p)*S
    exact Nat.add_le_add_left (Nat.mul_le_mul_right S (Nat.sub_le (2*(p*p)) 1)) _
  have hweakR : (S : Real)*(S : Real) ≤
      2*((p : Real)*(p : Real))*(F : Real)+2*((p : Real)*(p : Real))*(S : Real) := by
    exact_mod_cast hweak
  have hdiv : (S : Real)^2/(p : Real)^2 ≤ 2*(F : Real)+2*(S : Real) := by
    apply (div_le_iff₀ (sq_pos_of_pos hpR)).2
    nlinarith only [hweakR]
  have hFs : (S : Real)/(p : Real)^2-2 ≤ 2*(F : Real)/(S : Real) := by
    apply (le_div_iff₀ hs).2
    calc
      _ = (S : Real)^2/(p : Real)^2-2*(S : Real) := by ring
      _ ≤ _ := by linarith only [hdiv]
  have hnorm : (S : Real)/((p : Real)^2*(R : Real))-2/(R : Real) ≤
      ((2*R*F : Nat) : Real)/comparisonScale R S := by
    calc
      _ = ((S : Real)/(p : Real)^2-2)/(R : Real) := by
        field_simp [hpR.ne',hr.ne'] <;> ring <;> simp
      _ ≤ (2*(F : Real)/(S : Real))/(R : Real) :=
        div_le_div_of_nonneg_right hFs hr.le
      _ = _ := by
        unfold comparisonScale
        push_cast
        field_simp [hr.ne',hs.ne'] <;> ring <;> simp
  have hratio : 1/K ≤ (S : Real)/(R : Real) := by
    apply (div_le_div_iff₀ hk hr).2
    rw [one_mul,mul_comm (S : Real) K]
    exact hK
  have hrec : 1/(K*(p : Real)^2) ≤ (S : Real)/((p : Real)^2*(R : Real)) := by
    calc
      _ = (1/K)/(p : Real)^2 := by
        field_simp [hk.ne',hpR.ne'] <;> ring <;> simp
      _ ≤ ((S : Real)/(R : Real))/(p : Real)^2 :=
        div_le_div_of_nonneg_right hratio (sq_nonneg _)
      _ = _ := by field_simp [hpR.ne',hr.ne'] <;> ring <;> simp
  have hdebt : (2 : Real)/(R : Real) ≤ 2/1000000000 := by
    apply (div_le_div_iff₀ hr (by norm_num)).2
    linarith only [hr0]
  change 1/(K*(p : Real)^2)-2/1000000000 ≤
      ((2*R*F : Nat) : Real)/comparisonScale R S
  linarith only [hnorm,hrec,hdebt]

theorem normalized_ten_prime_lower (R S : Nat) (hR : 0 < R) (hS : 0 < S)
    (hRbig : 1000000000 ≤ R)
    (hK : (R : Real) ≤ (25000001/1000000 : Real)*S) :
    (111/25000 : Real) ≤ tenMass R S/comparisonScale R S := by
  have hsum : (∑ p ∈ oddHorizontalPrimes,(tenMassNum p : Real)/1000000000) ≤
      ∑ p ∈ oddHorizontalPrimes,
        (((2*R*floorMass (p*p) S : Nat) : Real)/comparisonScale R S)*
          Real.log (p : Real) := by
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨hp0,hnonneg,hlog0,hnum⟩ := ten_point_constants p hp
    have hcoef := ten_coeff_le_source R S p hR hS hRbig hK hp0
    have hlog := ten_log_lower p hp
    exact hnum.trans (mul_le_mul hcoef hlog hlog0 (hnonneg.trans hcoef))
  rw [← Finset.sum_div,← Nat.cast_sum,ten_mass_num_sum] at hsum
  unfold tenMass
  rw [Finset.sum_div]
  have he : (∑ p ∈ oddHorizontalPrimes,
      (((2*R*floorMass (p*p) S : Nat) : Real)*Real.log (p : Real))/comparisonScale R S) =
      ∑ p ∈ oddHorizontalPrimes,
        (((2*R*floorMass (p*p) S : Nat) : Real)/comparisonScale R S)*Real.log (p : Real) := by
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [he]
  linarith only [hsum]

/-- New geometric upper on the unchanged ellipse and full ordinary-jet
Gram. No call to the older 256-domain upper is used. -/
theorem thin_original_gram_upper_252 (D : Nat) (hD : (252 : Nat)^4 ≤ D) :
    Real.log ((integerRectangularTraceGram
      (ellipsePairs D (Tuned.radius256 D)) D
      (Tuned.S D) (Tuned.R D) (Tuned.S D)).det : Real) /
      comparisonScale (Tuned.R D) (Tuned.S D) ≤
      (4/5 : Real)*Real.log D-105807/100000-22839/1000000 := by
  obtain ⟨hs,hr,h25,hK,hrho,hrhoS⟩ := Tuned.stronger_dimensions_252 D hD
  have hD0 : 0 < D := by omega
  have hcard := Tuned.radius256_interpolation_count_252 D hD
  have hRrho := (Tuned.radius_guards_252 D hD).2
  have hn := ellipsePairs_card_le_padded_upper_count D D (Tuned.radius256 D)
    (ellipseVerticalBound D (Tuned.radius256 D)) hD0 le_rfl le_rfl
  have hn' := hn.trans (Tuned.count_le_252 D hD)
  have hnpos : 0 < 4*(D : Real) := by
    have hDpos : (0 : Real) < D := by exact_mod_cast hD0
    positivity
  have hbound (q : Int × Int) (hq : q ∈ ellipsePairs D (Tuned.radius256 D)) :
      ‖pairEval D q‖ ≤ Tuned.radius256 D := by
    apply ellipsePoint_norm_le D (Tuned.radius256 D) hD0
    exact Finset.mem_image.mpr ⟨q,hq,rfl⟩
  have hupper := Phase436.normalized_original_gram_upper
    (ellipsePairs D (Tuned.radius256 D)) D (Tuned.R D) (Tuned.S D)
    (Tuned.radius256 D) (4*(D : Real))
    hD0 hs h25 hK hrho hrhoS hRrho hcard hnpos hn' hbound
  linarith only [hupper,Tuned.normalized_upper_252 D hD]

theorem original_source_joint_selection_lower_252
    (D : Nat)
    (hD : (252 : Nat)^4 ≤ D)
    [Fact ((D : Int)%4=3)] (hsq : Squarefree D)
    (hc : NumberField.classNumber
       (QuadraticField (((D : Int)+1)/4)) = 1)
    :
    (999997/1000000 : Real)*Real.log D-57103/10000 +
      Real.log 2/4 +
      ((4659/625000 : Real)-16895455/(625000*(D : Real))) +
      ((6931/1000000 : Real)-2/(Tuned.R D : Real)) +
      (111/25000 : Real) +
      (1386/100000 : Real) ≤
      Real.log ((integerRectangularTraceGram (ellipsePairs D (Tuned.radius256 D)) D
        (Tuned.S D) (Tuned.R D) (Tuned.S D)).det : Real) /
          comparisonScale (Tuned.R D) (Tuned.S D) := by
  let R := Tuned.R D
  let S := Tuned.S D
  let Q := ellipsePairs D (Tuned.radius256 D)
  have hd := Tuned.dimensions_252 D hD
  have hR : 0 < R := by dsimp [R]; omega
  have hS : 0 < S := by dsimp [S]; omega
  have hcap : D ≤ 5*R := by
    change D ≤ 5*(D/4)
    omega
  have hpositive := Tuned.radius256_integer_gram_pos_252 D hD
  obtain ⟨hC,hRC,hCS,hRbig⟩ := radius256_capacity_252 D hD
  have hselect : R*S ≤ Q.card*S := Nat.mul_le_mul_right S hRC
  have hsource := joint_selection_log_of_pos D (Tuned.radius256 D) R S
    hsq hc (by omega) (Tuned.strict_inertness D) hC hselect hpositive
  have hodd := Tuned.recovered_mass_le_exact_odd_252 D hD
  have h35 := TenthDiscriminant.Phase262.enhancedOddMass_ge_old_plus_horizontal
    R S (by omega)
  have heq := jointOddMass_eq_enhanced_plus_ten R S (by omega)
  have hsplit : exactOddPrimeMass R S+(horizontalPrimeMass R S : Real)/500+
      tenMass R S ≤ jointOddMass R S := by
    change _ ≤ jointOddMass R S
    rw [heq]
    exact add_le_add_right h35 _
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
      tenMass R S +
      extraMass R S Q.card ≤
        Real.log ((integerRectangularTraceGram Q D S R S).det : Real) := by
    nlinarith only [hsource,hodd,hsplit]
  have hp := comparisonScale_pos R S hR hS
  have hscaled := div_le_div_of_nonneg_right hmass hp.le
  simp only [add_div] at hscaled
  have hbase := Tuned.recovered_normalized_lower_252 D hD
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
  have hK := (Tuned.stronger_dimensions_252 D hD).2.2.2.1
  have hten := normalized_ten_prime_lower R S hR hS hRbig hK
  have hextra := normalized_extraMass_lower_252 D hD
  dsimp [R,S,Q] at *
  linarith only [hscaled,hbase,hbin,hthree,hbinary,hten,hextra]


end
end TenthDiscriminant.Phase438

namespace TenthDiscriminant.Threshold252
open FirstCertificate
open scoped BigOperators Classical
set_option autoImplicit false
noncomputable section

theorem odd_large_classNumber_ne_one_252
    (D : Nat) (hD : (252 : Nat)^4 ≤ D)
    [Fact ((D : Int)%4=3)] (hsq : Squarefree D) :
    NumberField.classNumber
      (QuadraticField (((D : Int)+1)/4)) ≠ 1 := by
  intro hc
  have hupper := Phase438.thin_original_gram_upper_252 D hD
  have hlower := Phase438.original_source_joint_selection_lower_252 D hD hsq hc
  exact Phase437.no_scalar_overlap_252 D hD _ hupper hlower

/-- Preserve the original odd/even maximal-order chart split. -/
theorem imaginaryQuadratic_large_classNumber_ne_one_252
    (d : Nat) [Fact (0 < d)] (hsq : Squarefree d)
    (hd : (252 : Nat)^4 ≤ d) :
    NumberField.classNumber (ImaginaryQuadraticField d) ≠ 1 := by
  rcases squarefree_mod_four_cases d hsq with ho | he
  · letI : Fact ((d : Int)%4=3) := ⟨ho⟩
    intro hc
    have hh := classNumber_one_of_field_equiv _ _
      (quadraticChartEquiv d) hc
    exact odd_large_classNumber_ne_one_252 d hd hsq hh
  · letI : Fact ((d : Int)%4=1 ∨ (d : Int)%4=2) := ⟨he⟩
    exact even_classNumber_ne_one d hsq (by omega)

/-- Bound on the ACTUAL absolute field discriminant, not on a
source-parameter or determinant substituted for that field invariant. -/
theorem imaginaryQuadratic_classNumber_one_discriminant_bound_252
    (d : Nat) [Fact (0 < d)] (hsq : Squarefree d)
    (hc : NumberField.classNumber (ImaginaryQuadraticField d)=1) :
    (NumberField.discr (ImaginaryQuadraticField d)).natAbs <
      (252 : Nat)^4 := by
  have hrad : d < (252 : Nat)^4 := by
    by_contra h
    exact imaginaryQuadratic_large_classNumber_ne_one_252 d hsq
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
theorem totallyComplex_degree_two_classNumber_one_discriminant_bound_252
    (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyComplex K]
    (hdegree : Module.finrank Rat K = 2)
    (hc : NumberField.classNumber K = 1) :
    (NumberField.discr K).natAbs < (252 : Nat)^4 := by
  obtain ⟨d,hd,hsq,a,ha⟩ :=
    exists_squarefree_root_of_totallyComplex_degree_two K hdegree
  letI : Fact (0<d) := ⟨hd⟩
  let e := imaginaryQuadraticEquivOfRoot d K a ha hdegree
  have hcan := classNumber_one_of_field_equiv K
    (ImaginaryQuadraticField d) e.symm hc
  rw [NumberField.discr_eq_discr_of_algEquiv K e.symm]
  exact imaginaryQuadratic_classNumber_one_discriminant_bound_252
    d hsq hcan

/-- Exact rational fourth-power regression. -/
theorem fourth_power_252_control :
    (252 : Nat)^4 = 4032758016 ∧
    4032758016 < (315 : Nat)^4 := by
  norm_num

end
end TenthDiscriminant.Threshold252



/-- Contract the NEW determinant cutoff using the bounded Phase269
certificate, rather than calling an older global classification. -/
namespace TenthDiscriminant.Threshold252
set_option autoImplicit false
noncomputable section

theorem canonical_radicand_le_163_via_252 (d : Nat) [Fact (0 < d)]
    (hsq : Squarefree d)
    (hc : NumberField.classNumber (ImaginaryQuadraticField d) = 1) :
    d ≤ 163 := by
  by_contra hn
  have hd : d < (252 : Nat)^4 := by
    by_contra hh
    exact imaginaryQuadratic_large_classNumber_ne_one_252 d hsq (by omega) hc
  exact Phase269.classNumber_ne_one_below_322_of_large d hsq (by omega)
    (lt_trans hd (by norm_num : (252 : Nat)^4 < (322 : Nat)^4)) hc

theorem field_discriminant_mem_via_252
    (K : Type*) [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    (hdegree : Module.finrank Rat K = 2)
    (hc : NumberField.classNumber K = 1) :
    NumberField.discr K ∈ ([-4,-8,-3,-7,-11,-19,-43,-67,-163] : List Int) := by
  obtain ⟨d,hd,hsq,a,ha⟩ :=
    exists_squarefree_root_of_totallyComplex_degree_two K hdegree
  letI : Fact (0 < d) := ⟨hd⟩
  let e := imaginaryQuadraticEquivOfRoot d K a ha hdegree
  have hcan := classNumber_one_of_field_equiv K (ImaginaryQuadraticField d) e.symm hc
  have hr := canonical_radicand_le_163_via_252 d hsq hcan
  have hdisc : (NumberField.discr (ImaginaryQuadraticField d)).natAbs ≤ 652 := by
    rw [imaginaryQuadratic_discr_natAbs d hsq]
    dsimp [absoluteDiscriminantParameter]
    split_ifs <;> omega
  rw [NumberField.discr_eq_discr_of_algEquiv K e.symm]
  exact phase381_actual_discriminant_candidates_below_653 d hsq hcan hdisc

theorem field_discriminant_abs_le_163_via_252
    (K : Type*) [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    (hdegree : Module.finrank Rat K = 2)
    (hc : NumberField.classNumber K = 1) :
    (NumberField.discr K).natAbs ≤ 163 := by
  have hm := field_discriminant_mem_via_252 K hdegree hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with h | h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num

end
end TenthDiscriminant.Threshold252


#print axioms TenthDiscriminant.Phase438.normalized_ten_prime_lower
#print axioms TenthDiscriminant.Phase438.thin_original_gram_upper_252
#print axioms TenthDiscriminant.Phase438.original_source_joint_selection_lower_252
#print axioms TenthDiscriminant.Threshold252.totallyComplex_degree_two_classNumber_one_discriminant_bound_252
#print axioms TenthDiscriminant.Threshold252.field_discriminant_abs_le_163_via_252
#audit_namespace TenthDiscriminant.Phase438
#audit_namespace TenthDiscriminant.Threshold252
