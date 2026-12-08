import TenthDiscriminant.Phase408JointSelectionLog
import TenthDiscriminant.LogEnclosure

/-! Phase408: uniform normalized lower bound for the additional
ordinary-jet columns, with explicit finite logarithm certificates.
Research candidate, exact-head Lean compilation required. -/
namespace TenthDiscriminant.Phase408
open scoped BigOperators Classical
open TenthDiscriminant.FirstCertificate
open TenthDiscriminant.Phase323
set_option autoImplicit false
noncomputable section

def reciprocalLayers (p : Nat) : Real :=
  ∑ e ∈ Finset.Ico 2 7, (1/(p : Real)^e)

def normalizedColumnFloor (p : Nat) : Real :=
  reciprocalLayers p/52-1/200000000

theorem normalized_selection_layer (R S C P : Nat)
    (hR : 0 < R) (hS : 0 < S) (hC : 0 < C) (hP : 0 < P) :
    (S : Real)/C*(1/(P : Real))-1/(R : Real) ≤
      (2*floorSum (R*S) (C*P) : Nat)/comparisonScale R S := by
  have hRr : (0 : Real) < R := by exact_mod_cast hR
  have hSr : (0 : Real) < S := by exact_mod_cast hS
  have hCr : (0 : Real) < C := by exact_mod_cast hC
  have hPr : (0 : Real) < P := by exact_mod_cast hP
  have h := floorSum_quadratic_lower (R*S) (C*P) (Nat.mul_pos hC hP)
  have hc : ((R : Real)*S)^2 ≤
      2*((C : Real)*P)*(floorSum (R*S) (C*P) : Real)+
        ((C : Real)*P)*((R : Real)*S) := by exact_mod_cast h
  have hd : ((R : Real)*S)^2/((C : Real)*P) ≤
      2*(floorSum (R*S) (C*P) : Real)+(R : Real)*S := by
    apply (div_le_iff₀ (mul_pos hCr hPr)).2
    nlinarith only [hc]
  apply (le_div_iff₀ (comparisonScale_pos R S hR hS)).2
  have he : ((S : Real)/C*(1/(P : Real))-1/(R : Real)) *
      comparisonScale R S =
      ((R : Real)*S)^2/((C : Real)*P)-(R : Real)*S := by
    unfold comparisonScale
    field_simp [hRr.ne',hCr.ne',hPr.ne']
    <;> ring
  rw [he]
  push_cast
  linarith only [hd]

theorem normalized_selection_cost (R S C p : Nat)
    (hR : 0 < R) (hS : 0 < S) (hC : 0 < C) (hp : 0 < p) :
    (S : Real)/C*reciprocalLayers p-5/(R : Real) ≤
      (2*selectionCost (R*S) C p : Nat)/comparisonScale R S := by
  have h : (∑ e ∈ Finset.Ico 2 7,
      ((S : Real)/C*(1/(p : Real)^e)-1/(R : Real))) ≤
      ∑ e ∈ Finset.Ico 2 7,
        ((2*floorSum (R*S) (C*p^e) : Nat)/comparisonScale R S) := by
    apply Finset.sum_le_sum
    intro e he
    simpa only [Nat.cast_pow] using
      normalized_selection_layer R S C (p^e) hR hS hC (pow_pos hp _)
  have hcard : (Finset.Ico 2 7).card = 5 := by decide
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,hcard] at h
  simp only [nsmul_eq_mul] at h
  have hr : (2*selectionCost (R*S) C p : Nat)/comparisonScale R S =
      ∑ e ∈ Finset.Ico 2 7,
        ((2*floorSum (R*S) (C*p^e) : Nat)/comparisonScale R S) := by
    unfold selectionCost
    push_cast
    rw [Finset.mul_sum,Finset.sum_div]
  rw [hr]
  unfold reciprocalLayers
  simpa only [Nat.cast_ofNat, div_eq_mul_inv, one_mul] using h

/-- All dimensional hypotheses are from the same new radius. -/
theorem radius256_capacity (D : Nat) (hD : (256 : Nat)^4 ≤ D) :
    0 < (ellipsePairs D (Tuned.radius256 D)).card ∧
    Tuned.R D ≤ (ellipsePairs D (Tuned.radius256 D)).card ∧
    (ellipsePairs D (Tuned.radius256 D)).card ≤ 52*Tuned.S D ∧
    1000000000 ≤ Tuned.R D := by
  let C := (ellipsePairs D (Tuned.radius256 D)).card
  have hcount := Tuned.radius256_interpolation_count D hD
  have hd := Tuned.dimensions_256 D hD
  have hR : 1000000000 ≤ Tuned.R D := by
    unfold Tuned.R envelopeR
    omega
  have hC : Tuned.R D ≤ C := by dsimp [C]; omega
  have hD0 : 0 < D := by omega
  have hu := ellipsePairs_card_le_padded_upper_count D D (Tuned.radius256 D)
    (ellipseVerticalBound D (Tuned.radius256 D)) hD0 le_rfl le_rfl
  have hu' := hu.trans (Tuned.count_le_sharp_256 D hD)
  have hf : D ≤ 100*Tuned.S D+99 := by unfold Tuned.S Tuned.R envelopeR; omega
  have hfR : (D : Real) ≤ 100*(Tuned.S D : Real)+99 := by exact_mod_cast hf
  have hlarge : (4294967296 : Real) ≤ D := by exact_mod_cast hD
  have h52 : (C : Real) ≤ 52*(Tuned.S D : Real) := by
    dsimp [C] at *
    linarith only [hu',hfR,hlarge]
  exact ⟨by omega,hC,by exact_mod_cast h52,hR⟩

theorem uniform_column_floor (D p : Nat) (hD : (256 : Nat)^4 ≤ D)
    (hp : 0 < p) :
    normalizedColumnFloor p ≤
      (2*selectionCost (Tuned.R D*Tuned.S D)
        (ellipsePairs D (Tuned.radius256 D)).card p : Nat)/
        comparisonScale (Tuned.R D) (Tuned.S D) := by
  let R := Tuned.R D
  let S := Tuned.S D
  let C := (ellipsePairs D (Tuned.radius256 D)).card
  obtain ⟨hC,hRC,hCS,hR⟩ := radius256_capacity D hD
  have hd := Tuned.dimensions_256 D hD
  have hR0 : 0 < R := by dsimp [R]; omega
  have hS0 : 0 < S := by dsimp [S]; omega
  have hCr : (0 : Real) < C := by exact_mod_cast hC
  have hRr : (0 : Real) < R := by exact_mod_cast hR0
  have hratio : (1/52 : Real) ≤ (S : Real)/C := by
    apply (le_div_iff₀ hCr).2
    have hh : (C : Real) ≤ 52*(S : Real) := by exact_mod_cast hCS
    linarith
  have hdebt : (5 : Real)/R ≤ 1/200000000 := by
    apply (div_le_iff₀ hRr).2
    have hh : (1000000000 : Real) ≤ R := by exact_mod_cast hR
    linarith
  have hnonneg : 0 ≤ reciprocalLayers p := by
    unfold reciprocalLayers
    positivity
  have hm := mul_le_mul_of_nonneg_right hratio hnonneg
  have hcost := normalized_selection_cost R S C p hR0 hS0 hC hp
  unfold normalizedColumnFloor
  dsimp [R,S,C] at *
  linarith only [hm,hdebt,hcost]

private theorem log_lower_2 : (693147/1000000 : Real) ≤ Real.log 2 := by
  have hc : checkPositiveLogBounds 8 2 1 (693147/1000000) (693148/1000000) = true := by
    norm_num [checkPositiveLogBounds,binaryLogLowerRat,binaryLogUpperRat,
      oddLogPrefixRat,oddLogRemainderRat,Finset.sum_range_succ]
  have h := checkPositiveLogBounds_sound 8 2 1 (693147/1000000) (693148/1000000) hc
  norm_num at h
  linarith only [h.1]

private theorem log_lower_3 : (1098612/1000000 : Real) ≤ Real.log 3 := by
  have hc : checkPositiveLogBounds 8 3 1 (1098612/1000000) (1098613/1000000) = true := by
    norm_num [checkPositiveLogBounds,binaryLogLowerRat,binaryLogUpperRat,
      oddLogPrefixRat,oddLogRemainderRat,Finset.sum_range_succ]
  have h := checkPositiveLogBounds_sound 8 3 1 (1098612/1000000) (1098613/1000000) hc
  norm_num at h
  linarith only [h.1]

private theorem log_lower_5 : (1609437/1000000 : Real) ≤ Real.log 5 := by
  have hc : checkPositiveLogBounds 8 5 2 (1609437/1000000) (1609438/1000000) = true := by
    norm_num [checkPositiveLogBounds,binaryLogLowerRat,binaryLogUpperRat,
      oddLogPrefixRat,oddLogRemainderRat,Finset.sum_range_succ]
  have h := checkPositiveLogBounds_sound 8 5 2 (1609437/1000000) (1609438/1000000) hc
  norm_num at h
  linarith only [h.1]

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


def primeLogFloor (p : Nat) : Real :=
  match p with
  | 2 => 693147/1000000
  | 3 => 1098612/1000000
  | 5 => 1609437/1000000
  | 7 => 1945910/1000000
  | 11 => 2397895/1000000
  | 13 => 2564949/1000000
  | 17 => 2833213/1000000
  | 19 => 2944438/1000000
  | 23 => 3135494/1000000
  | 29 => 3367295/1000000
  | 31 => 3433987/1000000
  | 37 => 3610917/1000000
  | 41 => 3713572/1000000
  | _ => 0

private theorem finiteLayers : Finset.Ico 2 7 = ({2,3,4,5,6} : Finset Nat) := by decide

private theorem selected_prime_bounds (p : Nat) (hp : p ∈ selectedPrimes) :
    0 ≤ normalizedColumnFloor p ∧ primeLogFloor p ≤ Real.log (p : Real) := by
  simp [selectedPrimes,selectedOddSet,oddHorizontalPrimes] at hp
  rcases hp with h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst p
  all_goals constructor
  all_goals first
    | (norm_num [normalizedColumnFloor,reciprocalLayers,finiteLayers] <;> done)
    | simpa [primeLogFloor] using log_lower_2
    | simpa [primeLogFloor] using log_lower_3
    | simpa [primeLogFloor] using log_lower_5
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

/-- Small rational certificates isolate the expensive denominator arithmetic
at each prime before the final aggregate. -/
private def primeMassNumerator (p : Nat) : Nat :=
  match p with
  | 2 => 645659
  | 3 => 350669
  | 5 => 154703
  | 7 => 89092
  | 11 => 41919
  | 13 => 31617
  | 17 => 20029
  | 19 => 16555
  | 23 => 11915
  | 29 => 7973
  | 31 => 7099
  | 37 => 5211
  | 41 => 4352
  | _ => 0

private def primeMassFloor (p : Nat) : Real :=
  (primeMassNumerator p : Real)/100000000

-- Kernel-computable finite natural sum, separated from real normalization.
private theorem primeMassNumerator_sum :
    (∑ p ∈ selectedPrimes, primeMassNumerator p) = 1386793 := by decide

private theorem finite_mass_floor :
    (1386/100000 : Real) ≤ ∑ p ∈ selectedPrimes, primeMassFloor p := by
  calc
    _ ≤ (1386793 : Real)/100000000 := by norm_num
    _ = _ := by
      simp only [primeMassFloor, ← Finset.sum_div, ← Nat.cast_sum,
        primeMassNumerator_sum, Nat.cast_ofNat]

private theorem primeMassFloor_le (p : Nat) (hp : p ∈ selectedPrimes) :
    primeMassFloor p ≤ normalizedColumnFloor p*primeLogFloor p := by
  simp [selectedPrimes,selectedOddSet,oddHorizontalPrimes] at hp
  rcases hp with h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst p
  all_goals norm_num [primeMassFloor,primeMassNumerator,normalizedColumnFloor,reciprocalLayers,
    finiteLayers,primeLogFloor]

theorem finite_column_scalar :
    (1386/100000 : Real) ≤
      ∑ p ∈ selectedPrimes, (normalizedColumnFloor p*Real.log (p : Real)) := by
  have h : (∑ p ∈ selectedPrimes, (normalizedColumnFloor p*primeLogFloor p)) ≤
      ∑ p ∈ selectedPrimes, (normalizedColumnFloor p*Real.log (p : Real)) := by
    apply Finset.sum_le_sum
    intro p hp
    exact mul_le_mul_of_nonneg_left (selected_prime_bounds p hp).2
      (selected_prime_bounds p hp).1
  have hs := finite_mass_floor
  have hm : (∑ p ∈ selectedPrimes, primeMassFloor p) ≤
      ∑ p ∈ selectedPrimes, (normalizedColumnFloor p*primeLogFloor p) := by
    exact Finset.sum_le_sum (fun p hp => primeMassFloor_le p hp)
  exact hs.trans (hm.trans h)

theorem normalized_extraMass_lower (D : Nat) (hD : (256 : Nat)^4 ≤ D) :
    (1386/100000 : Real) ≤
      extraMass (Tuned.R D) (Tuned.S D) (ellipsePairs D (Tuned.radius256 D)).card /
      comparisonScale (Tuned.R D) (Tuned.S D) := by
  let R := Tuned.R D
  let S := Tuned.S D
  let C := (ellipsePairs D (Tuned.radius256 D)).card
  obtain ⟨hC,hRC,hCS,hR⟩ := radius256_capacity D hD
  have hd := Tuned.dimensions_256 D hD
  have hR0 : 0 < R := by dsimp [R]; omega
  have hS0 : 0 < S := by dsimp [S]; omega
  have hscale := comparisonScale_pos R S hR0 hS0
  have hsub : selectedOddSet ⊆ oddPrimesBelow R :=
    selectedOddSet_subset R (by omega)
  have hnot : 2 ∉ selectedOddSet := by decide
  have hb := mul_le_mul_of_nonneg_right (uniform_column_floor D 2 hD (by decide))
    (Real.log_nonneg (by norm_num : (1 : Real) ≤ 2))
  have ho : (∑ p ∈ selectedOddSet, (normalizedColumnFloor p*Real.log (p : Real))) ≤
      ∑ p ∈ oddPrimesBelow R,
        (((2*extraOddCost R S C p : Nat)/comparisonScale R S)*Real.log (p : Real)) := by
    calc
      _ ≤ ∑ p ∈ selectedOddSet,
          (((2*extraOddCost R S C p : Nat)/comparisonScale R S)*Real.log (p : Real)) := by
        apply Finset.sum_le_sum
        intro p hp
        have hprime := (selectedOddSet_props p hp).1
        have hl : 0 ≤ Real.log (p : Real) := Real.log_nonneg
          (by exact_mod_cast hprime.pos)
        have h := uniform_column_floor D p hD hprime.pos
        dsimp [R,S,C]
        rw [extraOddCost,if_pos hp]
        exact mul_le_mul_of_nonneg_right h hl
      _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro p hp hpn
        simp [extraOddCost,hpn]
  have hsum := finite_column_scalar
  unfold selectedPrimes at hsum
  rw [Finset.sum_insert hnot] at hsum
  have he : extraMass R S C / comparisonScale R S =
      ((2*selectionCost (R*S) C 2 : Nat)/comparisonScale R S)*Real.log 2 +
      ∑ p ∈ oddPrimesBelow R,
        (((2*extraOddCost R S C p : Nat)/comparisonScale R S)*Real.log (p : Real)) := by
    unfold extraMass
    rw [add_div,Finset.sum_div]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro p hp
      ring
  change (1386/100000 : Real) ≤ extraMass R S C / comparisonScale R S
  rw [he]
  dsimp [R,S,C] at *
  linarith only [hb,ho,hsum]

end
end TenthDiscriminant.Phase408

#print axioms TenthDiscriminant.Phase408.normalized_selection_cost
#print axioms TenthDiscriminant.Phase408.radius256_capacity
#print axioms TenthDiscriminant.Phase408.finite_column_scalar
#print axioms TenthDiscriminant.Phase408.normalized_extraMass_lower
