import TenthDiscriminant.Phase491AlignedSieve
import TenthDiscriminant.Phase460AspectArithmetic
import TenthDiscriminant.Phase456Domain200

/-! Phase483: normalize all existing horizontal and column layers at
aspect 28. No new prime factor. Explicit source guards, no field claim. -/
namespace TenthDiscriminant.Phase483
open TenthDiscriminant FirstCertificate Phase408 Phase323 Phase259 Phase331
open scoped BigOperators Classical
set_option autoImplicit false
noncomputable section

def columnFloor (p : Nat) : Real :=
  (2/115)*reciprocalLayers p-15/1000000000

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
  | 2 => 5838995
  | 3 => 3171257
  | 5 => 1399034
  | 7 => 805678
  | 11 => 379071
  | 13 => 285904
  | 17 => 181106
  | 19 => 149682
  | 23 => 107717
  | 29 => 72067
  | 31 => 64163
  | 37 => 47089
  | 41 => 39321
  | _ => 0

private def primeMassFloor (p : Nat) : Real :=
  (primeMassNumerator p : Real)/1000000000

-- Kernel-computable finite natural sum, separated from real normalization.
private theorem primeMassNumerator_sum :
    (∑ p ∈ selectedPrimes, primeMassNumerator p) = 12541084 := by decide

private theorem finite_mass_floor :
    (1254/100000 : Real) ≤ ∑ p ∈ selectedPrimes, primeMassFloor p := by
  calc
    _ ≤ (12541084 : Real)/1000000000 := by norm_num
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
    (1254/100000 : Real) ≤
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
    (hR : 353740864 ≤ R) (hS0 : 0 < S) (hC : 0 < C)
    (hCS : 2*C ≤ 115*S) (hp : 0 < p) :
    columnFloor p ≤
      (2*selectionCost (R*S) C p : Nat)/comparisonScale R S := by
  have hR0 : 0 < R := by omega
  have hCr : (0 : Real) < C := by exact_mod_cast hC
  have hRr : (0 : Real) < R := by exact_mod_cast hR0
  have hratio : (2/115 : Real) ≤ (S : Real)/C := by
    apply (le_div_iff₀ hCr).2
    have hh : 2*(C : Real) ≤ 115*(S : Real) := by exact_mod_cast hCS
    linarith
  have hdebt : (5 : Real)/R ≤ 15/1000000000 := by
    apply (div_le_iff₀ hRr).2
    have hh : (353740864 : Real) ≤ R := by exact_mod_cast hR
    linarith
  have hnonneg : 0 ≤ reciprocalLayers p := by
    unfold reciprocalLayers
    positivity
  have hm := mul_le_mul_of_nonneg_right hratio hnonneg
  have hcost := normalized_selection_cost R S C p hR0 hS0 hC hp
  unfold columnFloor
  linarith only [hm,hdebt,hcost]



theorem normalized_extraMass_lower (R S C : Nat)
    (hR : 353740864 ≤ R) (hS0 : 0 < S) (hC : 0 < C)
    (hCS : 2*C ≤ 115*S) :
    (1254/100000 : Real) ≤ extraMass R S C/comparisonScale R S := by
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
  change (1254/100000 : Real) ≤ extraMass R S C / comparisonScale R S
  rw [he]
  linarith only [hb,ho,hsum]



/-- Horizontal row mass, already present in the joint prime product. -/
def horizontalMass (R S : Nat) : Real :=
  ∑ p ∈ selectedPrimes,
    (2*R*floorMass (p*p) S : Nat)*Real.log (p : Real)

/-- Exact decomposition of the ONE source divisor; no repeated prime
valuation, no change of derivative convention or sampled ellipse. -/
theorem joint_log_split (R S : Nat) (hR : 42 ≤ R) :
    (jointBinaryGramExponent R S : Real)*Real.log 2+jointOddMass R S =
      (binaryNullGramExponent R S : Real)*Real.log 2+
        exactOddPrimeMass R S+horizontalMass R S := by
  have hb : jointBinaryGramExponent R S =
      binaryNullGramExponent R S+2*R*floorMass 4 S := by
    simpa only [floorMass] using jointBinaryGramExponent_eq_old_add R S
  have ho := jointOddMass_eq_enhanced_plus_ten R S hR
  rw [Phase262.enhancedOddMass_eq_old_plus R S (by omega)] at ho
  have hm : horizontalMass R S =
      (2*R*floorMass 4 S : Nat)*Real.log 2+
      (2*R*floorMass 9 S : Nat)*Real.log 3+
      (2*R*floorMass 25 S : Nat)*Real.log 5+
      ∑ p ∈ oddHorizontalPrimes,
        (2*R*floorMass (p*p) S : Nat)*Real.log (p : Real) := by
    unfold horizontalMass selectedPrimes selectedOddSet
    rw [Finset.sum_insert (by decide : 2 ∉ insert 3 (insert 5 oddHorizontalPrimes)),
        Finset.sum_insert (by decide : 3 ∉ insert 5 oddHorizontalPrimes),
        Finset.sum_insert (by decide : 5 ∉ oddHorizontalPrimes)]
    norm_num only [Nat.reduceMul,Nat.cast_ofNat]
    ring
  rw [hb,ho,hm]
  push_cast
  ring


def horizontalCoeff (p : Nat) : Real :=
  1/((28000004/1000000 : Real)*(p : Real)^2)-2/353740864

def horizontalNum (p : Nat) : Nat :=
  match p with
  | 2 => 6188793
  | 3 => 4359550
  | 5 => 2299172
  | 7 => 1418276
  | 11 => 707733
  | 13 => 542014
  | 17 => 350095
  | 19 => 291267
  | 23 => 211654
  | 29 => 142964
  | 31 => 127586
  | 37 => 94167
  | 41 => 78863
  | _ => 0


private theorem horizontal_num_sum :
    (∑ p ∈ selectedPrimes,horizontalNum p) = 16812134 := by decide +kernel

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
    (hRbig : 353740864 ≤ R)
    (hK : (R : Real) ≤ (28000004/1000000 : Real)*S) (hp : 0 < p) :
    horizontalCoeff p ≤ ((2*R*floorMass (p*p) S : Nat) : Real)/comparisonScale R S := by
  let F := floorMass (p*p) S
  let K : Real := 28000004/1000000
  have hr : (0 : Real) < R := by exact_mod_cast hR
  have hs : (0 : Real) < S := by exact_mod_cast hS
  have hpR : (0 : Real) < p := by exact_mod_cast hp
  have hk : 0 < K := by dsimp [K]; norm_num
  have hr0 : (353740864 : Real) ≤ R := by exact_mod_cast hRbig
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
  have hdebt : (2 : Real)/(R : Real) ≤ 2/353740864 := by
    apply (div_le_div_iff₀ hr (by norm_num)).2
    linarith only [hr0]
  change 1/(K*(p : Real)^2)-2/353740864 ≤
      ((2*R*F : Nat) : Real)/comparisonScale R S
  linarith only [hnorm,hrec,hdebt]


theorem normalized_horizontal_lower (R S : Nat) (hR : 0 < R) (hS : 0 < S)
    (hRbig : 353740864 ≤ R)
    (hK : (R : Real) ≤ (28000004/1000000 : Real)*S) :
    (1681/100000 : Real) ≤ horizontalMass R S/comparisonScale R S := by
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
  unfold horizontalMass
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



/-- The selected aspect-28 coefficient uses the generic Phase460
residual, not the old aspect-25 numerical theorem. -/
def residualCoeff (p : Nat) : Real :=
  (1-1/1000000 : Real)/(28000004/1000000)-(p : Real)/2352-
    1/(p : Real)+(28/3-1/2000000 : Real)/(p : Real)^2

theorem residual_point_lower (R S p : Nat) (hS : 1000000 ≤ S)
    (h25 : 28*S ≤ R) (hK : (R : Real) ≤ (28000004/1000000 : Real)*S)
    (hp : 0 < p) (hpk : p ≤ 28) :
    residualCoeff p ≤
      2*((valuationWeight R S p : Real)-uniformValuationLower R S p)/
        comparisonScale R S := by
  have h := Phase460.residual_point_lower R S p 28 (28000004/1000000)
    hS (by decide) (by norm_num) h25 hK hp hpk
  unfold residualCoeff
  norm_num at h ⊢
  exact h

def residualLogFloor (p : Nat) : Real :=
  match p with
  | 7 => 1945910/1000000
  | 11 => 2397895/1000000
  | 13 => 2564949/1000000
  | 17 => 2833213/1000000
  | 19 => 2944438/1000000
  | 23 => 3135494/1000000
  | _ => 0

def residualNum (p : Nat) : Nat :=
  match p with
  | 7 => 156367668
  | 11 => 41395497
  | 13 => 21778414
  | 17 => 5547696
  | 19 => 2527924
  | 23 => 314878
  | _ => 0

private theorem residual_point_constants (p : Nat) (hp : p ∈ Phase452.rampPrimes) :
    0 < p ∧ p ≤ 28 ∧ 0 ≤ residualCoeff p ∧ 0 ≤ residualLogFloor p ∧
      (residualNum p : Real)/1000000000 ≤ residualCoeff p*residualLogFloor p := by
  simp [Phase452.rampPrimes] at hp
  rcases hp with h|h|h|h|h|h <;> subst p <;>
    norm_num [residualCoeff,residualLogFloor,residualNum]

private theorem residual_log_lower (p : Nat) (hp : p ∈ Phase452.rampPrimes) :
    residualLogFloor p ≤ Real.log (p : Real) := by
  simp [Phase452.rampPrimes] at hp
  rcases hp with h|h|h|h|h|h <;> subst p
  all_goals first
    | simpa [residualLogFloor] using log_lower_7
    | simpa [residualLogFloor] using log_lower_11
    | simpa [residualLogFloor] using log_lower_13
    | simpa [residualLogFloor] using log_lower_17
    | simpa [residualLogFloor] using log_lower_19
    | simpa [residualLogFloor] using log_lower_23

theorem residualNum_sum : (∑ p ∈ Phase452.rampPrimes,residualNum p) = 227932077 := by decide +kernel

/-- Only the amount missing from the old proxy is credited. -/
theorem normalized_ramp_residual (R S : Nat) (hS : 1000000 ≤ S)
    (h25 : 28*S ≤ R) (hK : (R : Real) ≤ (28000004/1000000 : Real)*S) :
    (22793/100000 : Real) ≤ 2*Phase452.rampResidual R S/comparisonScale R S := by
  have hpoint (p : Nat) (hp : p ∈ Phase452.rampPrimes) :
      (residualNum p : Real)/1000000000 ≤
        (2*((valuationWeight R S p : Real)-uniformValuationLower R S p)/
          comparisonScale R S)*Real.log p := by
    obtain ⟨hp0,hp25,hc,hl,hn⟩ := residual_point_constants p hp
    have h := residual_point_lower R S p hS h25 hK hp0 hp25
    exact hn.trans (mul_le_mul h (residual_log_lower p hp) hl (hc.trans h))
  have hs := Finset.sum_le_sum (fun p hp => hpoint p hp)
  rw [← Finset.sum_div,← Nat.cast_sum,residualNum_sum] at hs
  have he : (∑ p ∈ Phase452.rampPrimes,
      (2*((valuationWeight R S p : Real)-uniformValuationLower R S p)/
        comparisonScale R S)*Real.log p) = 2*Phase452.rampResidual R S/comparisonScale R S := by
    unfold Phase452.rampResidual
    rw [Finset.mul_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [he] at hs
  linarith only [hs]



theorem recovered35_normalized_gain (R S : Nat) (hS : 1000000 ≤ S)
    (h25 : 28*S ≤ R) (hK : (R : Real) ≤ (28000004/1000000 : Real)*S) :
    (9189/100000 : Real) ≤ 2*small35Mass R S/comparisonScale R S := by
  have h3 := Phase460.normalized_weight_lower R S 3 28 (28000004/1000000) hS (by decide) (by norm_num) h25 hK (by decide) (by decide)
  have h5 := Phase460.normalized_weight_lower R S 5 28 (28000004/1000000) hS (by decide) (by norm_num) h25 hK (by decide) (by decide)
  have hm3 := mul_le_mul h3 log_lower_3 (by norm_num) (by positivity)
  have hm5 := mul_le_mul h5 log_lower_5 (by norm_num) (by positivity)
  have he : 2*small35Mass R S/comparisonScale R S =
      (2*(valuationWeight R S 3 : Real)/comparisonScale R S)*Real.log 3+
      (2*(valuationWeight R S 5 : Real)/comparisonScale R S)*Real.log 5 := by
    unfold small35Mass
    ring
  rw [he]
  norm_num at hm3 hm5
  linarith only [hm3,hm5]



/- Arithmetic source comparison on any valid aspect-28 chart.
The new radius and universal interpolation are deliberately NOT assumed
proved here; their actual count and positivity guards remain explicit. -/
open Phase452 in
theorem gain_corrected (R S : Nat) (hR : 2 ≤ R) (hS : 1 ≤ S)
    (hSize : 10000 ≤ S) (ha28 : 28*S ≤ R) (hRS : R ≤ 10000*S) : correctedMass R S + 8370/1000000 * comparisonScale R S ≤ exactOddPrimeMass R S := by
  have ha : 0 ≤ (S : Real)-1/2 := by
    have h : (1 : Real) ≤ S := by exact_mod_cast hS
    linarith
  have hb := mul_le_mul_of_nonneg_left certified_prime_log_constants.2.1
    (mul_nonneg ha (triangularMass_nonneg R))
  have he := mul_le_mul_of_nonneg_left certified_prime_log_constants.2.2.2
    (mul_nonneg ha (Nat.cast_nonneg R))
  have hc := mul_le_mul_of_nonneg_left certified_prime_log_constants.2.2.1 (squareMass_nonneg R)
  have hcert : certifiedSmallOddLower R S ≤ uniformSmallOddLower R S 7 10000 := by
    unfold certifiedSmallOddLower uniformSmallOddLower
    linarith only [hb,he,hc]
  have hret := uniform_plus_residual_le_retained R S hS
  have h35 := small35_add_retained_le_production R S
  have hsmall : certifiedSmallOddLower R S+rampResidual R S+small35Mass R S ≤
      smallOddValuationMass R S 10000 := by linarith only [hcert,hret,h35]
  have hf := factorialSmallMass_le_certified R hR
  have hf' := mul_le_mul_of_nonneg_left hf ha
  have hg := Phase491.budget_gain_491 R S hSize ha28 hRS
  change 2 * (smallOddValuationMass R S 10000 +
    enderTailLower R S 10000 FirstEnderInterval.tailBudget) +
    8370/1000000 * (R : Real)^2 * S ≤ exactOddPrimeMass R S at hg
  unfold enderTailLower at hg
  have hraw : rawPrimeMassLower R S FirstEnderInterval.tailBudget =
      2*(certifiedSmallOddLower R S+((S : Real)-1/2)*
        (factorialLower R-certifiedFactorialUpper R-triangularMass R*FirstEnderInterval.tailBudget)-
          squareMass R*FirstEnderInterval.tailBudget/2) := by
    unfold rawPrimeMassLower certifiedSmallOddLower certifiedFactorialUpper
    ring
  unfold correctedMass comparisonScale
  rw [hraw]
  linarith only [hf',hg,hsmall]

theorem original_source_lower (D rho R S : Nat)
    [Fact ((D : Int)%4=3)] (hsq : Squarefree D)
    (hc : NumberField.classNumber (QuadraticField (((D : Int)+1)/4))=1)
    (hD : 0 < D) (hRcut : (R : Int) < ((D : Int)+1)/4)
    (hRbig : 353740864 ≤ R) (hSbig : 10000000 ≤ S)
    (h28 : 28*S ≤ R) (hK : (R : Real) ≤ (28000004/1000000 : Real)*S)
    (hlog : 2 ≤ Real.log R)
    (hC : 0 < (ellipsePairs D rho).card)
    (hcap : R*S ≤ (ellipsePairs D rho).card*S)
    (hCS : 2*(ellipsePairs D rho).card ≤ 115*S)
    (hdet : 0 < (integerRectangularTraceGram (ellipsePairs D rho) D S R S).det) :
    (9999999/10000000 : Real)*Real.log R-
      (329102/100000+(134281/3000000)*(28000004/1000000))+
      9189/100000+22793/100000+Real.log 2/4+
      1681/100000+1254/100000+8370/1000000 ≤
      Real.log ((integerRectangularTraceGram (ellipsePairs D rho) D S R S).det : Real)/
        comparisonScale R S := by
  have hR : 0 < R := by omega
  have hS : 0 < S := by omega
  have hs : (0 : Real) ≤ S := Nat.cast_nonneg _
  have hRS : R ≤ 10000*S := by
    have hh : (R : Real) ≤ 10000*(S : Real) := by linarith only [hK,hs]
    exact_mod_cast hh
  have hsource := joint_selection_log_of_pos D rho R S hsq hc hD hRcut hC hcap hdet
  rw [joint_log_split R S (by omega)] at hsource
  have hcorr := gain_corrected R S (by omega) (by omega) (by omega) h28 hRS
  have hmass :
      (binaryNullGramExponent R S : Real)*Real.log 2+
        Phase452.correctedMass R S+8370/1000000 * comparisonScale R S+horizontalMass R S+
        extraMass R S (ellipsePairs D rho).card ≤
        Real.log ((integerRectangularTraceGram (ellipsePairs D rho) D S R S).det : Real) := by
    linarith only [hsource,hcorr]
  have hscale := comparisonScale_pos R S hR hS
  have hscaled := div_le_div_of_nonneg_right hmass hscale.le
  simp only [add_div, mul_div_cancel_right₀ _ hscale.ne'] at hscaled
  have hraw := Phase460.rawPrimeMassLower_large R S (28000004/1000000)
    (by omega) (by omega) (by norm_num) hK hlog
  have h35 := recovered35_normalized_gain R S (by omega) h28 hK
  have hres := normalized_ramp_residual R S (by omega) h28 hK
  have hbin := normalized_binary_quarter R S hR hS
  have hh := normalized_horizontal_lower R S hR hS hRbig hK
  have hcol := normalized_extraMass_lower R S _ hRbig hS hC hCS
  unfold Phase452.correctedMass at hscaled
  simp only [add_div] at hscaled
  linarith only [hscaled,hraw,h35,hres,hbin,hh,hcol]

/-- Coarsened endpoint scalar separation for the selected 195 chart.
This is NOT a source-domain lemma. All source envelopes must be proved
at the same R,S,rho before the field theorem can be obtained. -/
theorem scalar_collision_195 (u x : Real) (hu : 210919/10000 ≤ u)
    (hupper : x ≤ (89/112 : Real)*u-10471/10000-2438/100000)
    (hlower : (999997/1000000 : Real)*u-5933/1000+
      9189/100000+22793/100000+693147/4000000+
      1681/100000+1243/100000+8075/1000000 ≤ x) : False := by
  linarith only [hu,hupper,hlower]

theorem scalar_collision_38000 (u x : Real) (hu : 210906/10000 ≤ u)
    (hupper : x ≤ (89/112 : Real)*u-104722/100000-2438/100000)
    (hlower : (999997/1000000 : Real)*u-5933/1000+
      9189/100000+22793/100000+693147/4000000+
      1681/100000+1243/100000+8075/1000000 ≤ x) : False := by
  linarith only [hu,hupper,hlower]

theorem scalar_collision_37800 (u x : Real) (hu : 210801/10000 ≤ u)
    (hupper : x ≤ (89/112 : Real)*u-104722/100000-2438/100000)
    (hlower : (999997/1000000 : Real)*u-593066/100000+
      9189/100000+22793/100000+693147/4000000+
      1681/100000+1243/100000+8075/1000000 ≤ x) : False := by
  linarith only [hu,hupper,hlower]

theorem scalar_collision_37770 (u x : Real) (hu : 210785/10000 ≤ u)
    (hupper : x ≤ (89/112 : Real)*u-104722/100000-2438/100000)
    (hlower : (999997/1000000 : Real)*u-593066/100000+
      9189/100000+22793/100000+693147/4000000+
      1681/100000+1243/100000+8230/1000000 ≤ x) : False := by
  linarith only [hu,hupper,hlower]

theorem scalar_collision_37744 (u x : Real) (hu : 210771/10000 ≤ u)
    (hupper : x ≤ (89/112 : Real)*u-104748/100000-2438/100000)
    (hlower : (999997/1000000 : Real)*u-593066/100000+
      9189/100000+22793/100000+693147/4000000+
      1681/100000+1243/100000+8230/1000000 ≤ x) : False := by
  linarith only [hu,hupper,hlower]

theorem scalar_collision_37730 (u x : Real) (hu : 210764/10000 ≤ u)
    (hupper : x ≤ (89/112 : Real)*u-104748/100000-2438/100000)
    (hlower : (999997/1000000 : Real)*u-593066/100000+
      9189/100000+22793/100000+693147/4000000+
      1681/100000+1243/100000+8370/1000000 ≤ x) : False := by
  linarith only [hu,hupper,hlower]

theorem scalar_collision_37710 (u x : Real) (hu : 210753/10000 ≤ u)
    (hupper : x ≤ (89/112 : Real)*u-104748/100000-2438/100000)
    (hlower : (9999999/10000000 : Real)*u-593061/100000+
      9189/100000+22793/100000+693147/4000000+
      1681/100000+1254/100000+8370/1000000 ≤ x) : False := by
  linarith only [hu,hupper,hlower]

theorem scalar_collision_37692 (u x : Real) (hu : 210744/10000 ≤ u)
    (hupper : x ≤ (89/112 : Real)*u-104748/100000-2459/100000)
    (hlower : (9999999/10000000 : Real)*u-593061/100000+
      9189/100000+22793/100000+693147/4000000+
      1681/100000+1254/100000+8370/1000000 ≤ x) : False := by
  linarith only [hu,hupper,hlower]

theorem scalar_collision_194 (u x : Real) (hu : 210714/10000 ≤ u)
    (hupper : x ≤ (89/112 : Real)*u-104742/100000-2524/100000)
    (hlower : (9999999/10000000 : Real)*u-593061/100000+
      9189/100000+22793/100000+693147/4000000+
      1681/100000+1254/100000+8370/1000000 ≤ x) : False := by
  linarith only [hu,hupper,hlower]

theorem scalar_collision_37628 (u x : Real) (hu : 210710/10000 ≤ u)
    (hupper : x ≤ (89/112 : Real)*u-104742/100000-2530/100000)
    (hlower : (9999999/10000000 : Real)*u-593061/100000+
      9189/100000+22793/100000+693147/4000000+
      1681/100000+1254/100000+8370/1000000 ≤ x) : False := by
  linarith only [hu,hupper,hlower]

theorem scalar_collision_37620 (u x : Real) (hu : 210705/10000 ≤ u)
    (hupper : x ≤ (89/112 : Real)*u-104742/100000-2540/100000)
    (hlower : (9999999/10000000 : Real)*u-593061/100000+
      9189/100000+22793/100000+693147/4000000+
      1681/100000+1254/100000+8370/1000000 ≤ x) : False := by
  linarith only [hu,hupper,hlower]

theorem scalar_collision_37616 (u x : Real) (hu : 210703/10000 ≤ u)
    (hupper : x ≤ (89/112 : Real)*u-104741/100000-25449/1000000)
    (hlower : (9999999/10000000 : Real)*u-593061/100000+
      9189/100000+22793/100000+693147/4000000+
      1681/100000+1254/100000+8370/1000000 ≤ x) : False := by
  linarith only [hu,hupper,hlower]

end
end TenthDiscriminant.Phase483

#print axioms TenthDiscriminant.Phase483.joint_log_split
#print axioms TenthDiscriminant.Phase483.normalized_horizontal_lower
#print axioms TenthDiscriminant.Phase483.normalized_extraMass_lower
#print axioms TenthDiscriminant.Phase483.normalized_ramp_residual
#print axioms TenthDiscriminant.Phase483.original_source_lower
#print axioms TenthDiscriminant.Phase483.scalar_collision_195
#audit_namespace TenthDiscriminant.Phase483
