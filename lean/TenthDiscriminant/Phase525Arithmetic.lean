import TenthDiscriminant.Phase483Aspect28Lower

/-! Restore both disjoint contributions of the joint divisor for R ≥ 209000000
and C ≤ 57.6 S. Reuse Phase483's splitting and corrected prime mass. -/
namespace TenthDiscriminant.Phase525
open TenthDiscriminant FirstCertificate Phase408 Phase323 Phase259 Phase331
open scoped BigOperators Classical
set_option autoImplicit false
noncomputable section

def columnFloor (p : Nat) : Real :=
  (5/288)*reciprocalLayers p-24/1000000000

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



private theorem finiteLayers : Finset.Ico 2 7 = ({2,3,4,5,6} : Finset Nat) := by decide

private theorem selected_prime_bounds (p : Nat) (hp : p ∈ selectedPrimes) :
    0 ≤ columnFloor p ∧ primeLogFloor p ≤ Real.log (p : Real) := by
  simp [selectedPrimes,selectedOddSet,oddHorizontalPrimes] at hp
  rcases hp with h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst p
  all_goals constructor
  all_goals first
    | (norm_num [columnFloor,reciprocalLayers,finiteLayers] <;> done)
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
  | 2 => 5828856
  | 3 => 3165746
  | 5 => 1396595
  | 7 => 804266
  | 11 => 378395
  | 13 => 285388
  | 17 => 180769
  | 19 => 149399
  | 23 => 107505
  | 29 => 71914
  | 31 => 64022
  | 37 => 46977
  | 41 => 39222
  | _ => 0

private def primeMassFloor (p : Nat) : Real :=
  (primeMassNumerator p : Real)/1000000000

-- Kernel-computable finite natural sum, separated from real normalization.
private theorem primeMassNumerator_sum :
    (∑ p ∈ selectedPrimes, primeMassNumerator p) = 12519054 := by decide

private theorem finite_mass_floor :
    (12519/1000000 : Real) ≤ ∑ p ∈ selectedPrimes, primeMassFloor p := by
  calc
    _ ≤ (12519054 : Real)/1000000000 := by norm_num
    _ = _ := by
      simp only [primeMassFloor, ← Finset.sum_div, ← Nat.cast_sum,
        primeMassNumerator_sum, Nat.cast_ofNat]

private theorem primeMassFloor_le (p : Nat) (hp : p ∈ selectedPrimes) :
    primeMassFloor p ≤ columnFloor p*primeLogFloor p := by
  simp [selectedPrimes,selectedOddSet,oddHorizontalPrimes] at hp
  rcases hp with h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst p
  all_goals norm_num [primeMassFloor,primeMassNumerator,columnFloor,reciprocalLayers,
    finiteLayers,primeLogFloor]

theorem finite_column_scalar :
    (12519/1000000 : Real) ≤
      ∑ p ∈ selectedPrimes, (columnFloor p*Real.log (p : Real)) := by
  have h : (∑ p ∈ selectedPrimes, (columnFloor p*primeLogFloor p)) ≤
      ∑ p ∈ selectedPrimes, (columnFloor p*Real.log (p : Real)) := by
    apply Finset.sum_le_sum
    intro p hp
    exact mul_le_mul_of_nonneg_left (selected_prime_bounds p hp).2
      (selected_prime_bounds p hp).1
  have hs := finite_mass_floor
  have hm : (∑ p ∈ selectedPrimes, primeMassFloor p) ≤
      ∑ p ∈ selectedPrimes, (columnFloor p*primeLogFloor p) := by
    exact Finset.sum_le_sum (fun p hp => primeMassFloor_le p hp)
  exact hs.trans (hm.trans h)



theorem uniform_column_floor (R S C p : Nat)
    (hR : 209000000 ≤ R) (hS0 : 0 < S) (hC : 0 < C)
    (hCS : 5*C ≤ 288*S) (hp : 0 < p) :
    columnFloor p ≤
      (2*selectionCost (R*S) C p : Nat)/comparisonScale R S := by
  have hR0 : 0 < R := by omega
  have hCr : (0 : Real) < C := by exact_mod_cast hC
  have hRr : (0 : Real) < R := by exact_mod_cast hR0
  have hratio : (5/288 : Real) ≤ (S : Real)/C := by
    apply (le_div_iff₀ hCr).2
    have hh : 5*(C : Real) ≤ 288*(S : Real) := by exact_mod_cast hCS
    linarith
  have hdebt : (5 : Real)/R ≤ 24/1000000000 := by
    apply (div_le_iff₀ hRr).2
    have hh : (209000000 : Real) ≤ R := by exact_mod_cast hR
    linarith
  have hnonneg : 0 ≤ reciprocalLayers p := by
    unfold reciprocalLayers
    positivity
  have hm := mul_le_mul_of_nonneg_right hratio hnonneg
  have hcost := normalized_selection_cost R S C p hR0 hS0 hC hp
  unfold columnFloor
  linarith only [hm,hdebt,hcost]



theorem normalized_extraMass_lower (R S C : Nat)
    (hR : 209000000 ≤ R) (hS0 : 0 < S) (hC : 0 < C)
    (hCS : 5*C ≤ 288*S) :
    (12519/1000000 : Real) ≤ extraMass R S C/comparisonScale R S := by
  have hR0 : 0 < R := by omega
  have hscale := comparisonScale_pos R S hR0 hS0
  have hsub : selectedOddSet ⊆ oddPrimesBelow R :=
    selectedOddSet_subset R (by omega)
  have hnot : 2 ∉ selectedOddSet := by decide
  have hb := mul_le_mul_of_nonneg_right (uniform_column_floor R S C 2 hR hS0 hC hCS (by decide))
    (Real.log_nonneg (by norm_num : (1 : Real) ≤ 2))
  have ho : (∑ p ∈ selectedOddSet, (columnFloor p*Real.log (p : Real))) ≤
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
        have h := uniform_column_floor R S C p hR hS0 hC hCS hprime.pos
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
  change (12519/1000000 : Real) ≤ extraMass R S C / comparisonScale R S
  rw [he]
  linarith only [hb,ho,hsum]




def horizontalCoeff (p : Nat) : Real :=
  1/((28000004/1000000 : Real)*(p : Real)^2)-2/209000000

def horizontalNum (p : Nat) : Nat :=
  match p with
  | 2 => 6188804
  | 3 => 4359560
  | 5 => 2299179
  | 7 => 1418282
  | 11 => 707738
  | 13 => 542018
  | 17 => 350098
  | 19 => 291269
  | 23 => 211656
  | 29 => 142964
  | 31 => 127586
  | 37 => 94166
  | 41 => 78862
  | _ => 0


private theorem horizontal_num_sum :
    (∑ p ∈ selectedPrimes,horizontalNum p) = 16812182 := by decide +kernel

private theorem horizontal_log_lower (p : Nat) (hp : p ∈ selectedPrimes) :
    primeLogFloor p ≤ Real.log (p : Real) := by
  simp [selectedPrimes,selectedOddSet,oddHorizontalPrimes] at hp
  rcases hp with h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst p
  all_goals first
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

private theorem horizontal_point_constants (p : Nat) (hp : p ∈ selectedPrimes) :
    0 < p ∧ 0 ≤ horizontalCoeff p ∧ 0 ≤ primeLogFloor p ∧
      (horizontalNum p : Real)/1000000000 ≤ horizontalCoeff p*primeLogFloor p := by
  simp [selectedPrimes,selectedOddSet,oddHorizontalPrimes] at hp
  rcases hp with h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst p <;>
    norm_num [horizontalCoeff,primeLogFloor,horizontalNum]


theorem horizontal_coeff_le_source (R S p : Nat) (hR : 0 < R) (hS : 0 < S)
    (hRbig : 209000000 ≤ R)
    (hK : (R : Real) ≤ (28000004/1000000 : Real)*S) (hp : 0 < p) :
    horizontalCoeff p ≤ ((2*R*floorMass (p*p) S : Nat) : Real)/comparisonScale R S := by
  let F := floorMass (p*p) S
  let K : Real := 28000004/1000000
  have hr : (0 : Real) < R := by exact_mod_cast hR
  have hs : (0 : Real) < S := by exact_mod_cast hS
  have hpR : (0 : Real) < p := by exact_mod_cast hp
  have hk : 0 < K := by dsimp [K]; norm_num
  have hr0 : (209000000 : Real) ≤ R := by exact_mod_cast hRbig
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
  have hdebt : (2 : Real)/(R : Real) ≤ 2/209000000 := by
    apply (div_le_div_iff₀ hr (by norm_num)).2
    linarith only [hr0]
  change 1/(K*(p : Real)^2)-2/209000000 ≤
      ((2*R*F : Nat) : Real)/comparisonScale R S
  linarith only [hnorm,hrec,hdebt]


theorem normalized_horizontal_lower (R S : Nat) (hR : 0 < R) (hS : 0 < S)
    (hRbig : 209000000 ≤ R)
    (hK : (R : Real) ≤ (28000004/1000000 : Real)*S) :
    (16812/1000000 : Real) ≤ Phase483.horizontalMass R S/comparisonScale R S := by
  have hsum : (∑ p ∈ selectedPrimes,(horizontalNum p : Real)/1000000000) ≤
      ∑ p ∈ selectedPrimes,
        (((2*R*floorMass (p*p) S : Nat) : Real)/comparisonScale R S)*
          Real.log (p : Real) := by
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨hp0,hnonneg,hlog0,hnum⟩ := horizontal_point_constants p hp
    have hcoef := horizontal_coeff_le_source R S p hR hS hRbig hK hp0
    have hlog := horizontal_log_lower p hp
    exact hnum.trans (mul_le_mul hcoef hlog hlog0 (hnonneg.trans hcoef))
  rw [← Finset.sum_div,← Nat.cast_sum,horizontal_num_sum] at hsum
  unfold Phase483.horizontalMass
  rw [Finset.sum_div]
  have he : (∑ p ∈ selectedPrimes,
      (((2*R*floorMass (p*p) S : Nat) : Real)*Real.log (p : Real))/comparisonScale R S) =
      ∑ p ∈ selectedPrimes,
        (((2*R*floorMass (p*p) S : Nat) : Real)/comparisonScale R S)*Real.log (p : Real) := by
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [he]
  linarith only [hsum]




theorem original_source_lower (D rho R S : Nat)
    [Fact ((D : Int)%4=3)] (hsq : Squarefree D)
    (hc : NumberField.classNumber (QuadraticField (((D : Int)+1)/4))=1)
    (hD : 0 < D) (hRcut : (R : Int) < ((D : Int)+1)/4)
    (hRbig : 209000000 ≤ R) (hSbig : 7470000 ≤ S)
    (h28 : 28*S ≤ R) (hK : (R : Real) ≤ (28000004/1000000 : Real)*S)
    (hlog : 2 ≤ Real.log R)
    (hC : 0 < (ellipsePairs D rho).card)
    (hcap : R*S ≤ (ellipsePairs D rho).card*S)
    (hCS : 5*(ellipsePairs D rho).card ≤ 288*S)
    (hdet : 0 < (integerRectangularTraceGram (ellipsePairs D rho) D S R S).det) :
    (999997/1000000 : Real)*Real.log R-
      (329107/100000+(134281/3000000)*(28000004/1000000))+
      9189/100000+22793/100000+Real.log 2/4+
      16812/1000000+12519/1000000+8370/1000000 ≤
      Real.log ((integerRectangularTraceGram (ellipsePairs D rho) D S R S).det : Real)/
        comparisonScale R S := by
  have hR : 0 < R := by omega
  have hS : 0 < S := by omega
  have hs : (0 : Real) ≤ S := Nat.cast_nonneg _
  have hRS : R ≤ 10000*S := by
    have hh : (R : Real) ≤ 10000*(S : Real) := by linarith only [hK,hs]
    exact_mod_cast hh
  have hsource := joint_selection_log_of_pos D rho R S hsq hc hD hRcut hC hcap hdet
  rw [Phase483.joint_log_split R S (by omega)] at hsource
  have hcorr := Phase483.gain_corrected R S (by omega) (by omega) (by omega) h28 hRS
  have hmass :
      (binaryNullGramExponent R S : Real)*Real.log 2+
        Phase452.correctedMass R S+8370/1000000 * comparisonScale R S+Phase483.horizontalMass R S+
        extraMass R S (ellipsePairs D rho).card ≤
        Real.log ((integerRectangularTraceGram (ellipsePairs D rho) D S R S).det : Real) := by
    linarith only [hsource,hcorr]
  have hscale := comparisonScale_pos R S hR hS
  have hscaled := div_le_div_of_nonneg_right hmass hscale.le
  simp only [add_div, mul_div_cancel_right₀ _ hscale.ne'] at hscaled
  have hraw := Phase460.rawPrimeMassLower_precise R S (28000004/1000000)
    (by omega) (by omega) (by norm_num) hK hlog
  have h35 := Phase483.recovered35_normalized_gain R S (by omega) h28 hK
  have hres := Phase483.normalized_ramp_residual R S (by omega) h28 hK
  have hbin := normalized_binary_quarter R S hR hS
  have hh := normalized_horizontal_lower R S hR hS hRbig hK
  have hcol := normalized_extraMass_lower R S _ hRbig hS hC hCS
  unfold Phase452.correctedMass at hscaled
  simp only [add_div] at hscaled
  linarith only [hscaled,hraw,h35,hres,hbin,hh,hcol]


end
end TenthDiscriminant.Phase525
