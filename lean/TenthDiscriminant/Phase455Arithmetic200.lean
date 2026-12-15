import TenthDiscriminant.Phase452RetainedResidual

/-! Phase455: generalize only the numerical hypotheses of the checked
Phase448/452 arithmetic envelopes. Reuse the exact original residual
and correctedMass bridge, never add a second valuation weight. -/
namespace TenthDiscriminant.Phase455
open TenthDiscriminant FirstCertificate Phase408 Phase323 Phase259 Phase331
open scoped BigOperators Classical
set_option autoImplicit false
noncomputable section

theorem normalized_weight_lower_455 (R S p : Nat) (hS : 1000000 ≤ S)
    (h25 : 25*S ≤ R) (hK : (R : Real) ≤ (25000002/1000000 : Real)*S)
    (hp : 0 < p) (hp25 : p ≤ 25) :
    (1-1/1000000 : Real)/(25000002/1000000)-
      (p : Real)/1875 ≤ 2*(valuationWeight R S p : Real)/comparisonScale R S := by
  have hs : (0 : Real) < S := by exact_mod_cast (show 0 < S by omega)
  have hr : (0 : Real) < R := by exact_mod_cast (show 0 < R by omega)
  have hs0 : (1000000 : Real) ≤ S := by exact_mod_cast hS
  have h25R : (25 : Real)*S ≤ R := by exact_mod_cast h25
  have h := (Nat.mul_le_mul_right S hp25).trans h25
  have hv := Phase448.valuationWeight_full_ramp R S p hp h
  have h2 : 2*(valuationWeight R S p : Real) =
      (R : Real)*S*((S : Real)-1)-
      (p : Real)*S*((S : Real)-1)*((S : Real)+1)/3 := by
    nlinarith only [hv]
  have he : 2*(valuationWeight R S p : Real)/comparisonScale R S =
      ((S : Real)-1)/R-(p : Real)*((S : Real)^2-1)/(3*(R : Real)^2) := by
    rw [h2]
    unfold comparisonScale
    field_simp [hr.ne',hs.ne'] <;> ring
  have hlo : (1 : Real)/(25000002/1000000 : Real) ≤ (S : Real)/R := by
    apply (div_le_div_iff₀ (by norm_num : (0 : Real)<25000002/1000000) hr).2
    simpa only [one_mul,mul_comm (S : Real) (25000002/1000000 : Real)] using hK
  have hhi : (S : Real)/R ≤ 1/25 := (div_le_iff₀ hr).2 (by linarith)
  have hpred : (1-1/1000000 : Real)*S ≤ (S : Real)-1 := by linarith
  have hfirst : (1-1/1000000 : Real)/(25000002/1000000) ≤ ((S : Real)-1)/R := by
    calc
      _ = (1-1/1000000 : Real)*(1/(25000002/1000000)) := by ring
      _ ≤ (1-1/1000000 : Real)*((S : Real)/R) :=
        mul_le_mul_of_nonneg_left hlo (by norm_num)
      _ = ((1-1/1000000 : Real)*S)/R := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hpred hr.le
  have hsq := pow_le_pow_left₀ (show 0 ≤ (S : Real)/R by positivity) hhi 2
  have hsecond : (p : Real)*((S : Real)^2-1)/(3*(R : Real)^2) ≤ (p : Real)/1875 := by
    calc
      _ ≤ (p : Real)*(S : Real)^2/(3*(R : Real)^2) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)) (by positivity)
      _ = ((p : Real)/3)*((S : Real)/R)^2 := by field_simp [hr.ne'] <;> ring
      _ ≤ ((p : Real)/3)*(1/25 : Real)^2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = _ := by ring
  rw [he]
  linarith only [hfirst,hsecond]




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



theorem recovered35_normalized_gain_455 (R S : Nat) (hS : 1000000 ≤ S)
    (h25 : 25*S ≤ R) (hK : (R : Real) ≤ (25000002/1000000 : Real)*S) :
    (10227/100000 : Real) ≤ 2*small35Mass R S/comparisonScale R S := by
  have h3 := normalized_weight_lower_455 R S 3 hS h25 hK (by decide) (by decide)
  have h5 := normalized_weight_lower_455 R S 5 hS h25 hK (by decide) (by decide)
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


theorem rawPrimeMassLower_aspect_ratio_455 (R S : Nat) (K : Real)
    (hR : 400000000 ≤ R) (hS : 500000 ≤ S) (_hK : 0 ≤ K)
    (hRS : (R : Real) ≤ K*S) (hlog : 2 ≤ Real.log R) :
    (999997/1000000 : Real)*Real.log R-(32923/10000+(56/1250)*K) ≤
      rawPrimeMassLower R S FirstEnderInterval.tailBudget/comparisonScale R S := by
  have hr : (400000000 : Real) ≤ R := by exact_mod_cast hR
  have hs : (500000 : Real) ≤ S := by exact_mod_cast hS
  have hr0 : (0 : Real) ≤ R := Nat.cast_nonneg _
  have hs0 : (0 : Real) ≤ S := Nat.cast_nonneg _
  have ha : (999999/1000000 : Real)*S ≤ (S : Real)-1/2 := by linarith
  have hahi : (S : Real)-1/2 ≤ S := by linarith
  have ha0 : 0 ≤ (S : Real)-1/2 := by linarith
  have hf := factorialLower_uniform R (by omega) hlog
  have hbase : 0 ≤ (R : Real)^2/2*
      ((999999/1000000 : Real)^2*Real.log R-1500004/1000000) := by
    apply mul_nonneg (by positivity)
    linarith
  have hfa := mul_le_mul_of_nonneg_left hf (show 0 ≤ 2*((S : Real)-1/2) by linarith)
  have hscale := mul_le_mul_of_nonneg_right ha hbase
  have hmain : comparisonScale R S*
      ((999997/1000000 : Real)*Real.log R-150001/100000) ≤
      2*((S : Real)-1/2)*factorialLower R := by
    have hsl := mul_nonneg (show 0 ≤ Real.log R by linarith)
      (show 0 ≤ (R : Real)^2*S by positivity)
    unfold comparisonScale
    nlinarith only [hfa, hscale, hsl]
  have hv0 := triangularMass_nonneg R
  have hv : triangularMass R ≤ (R : Real)^2/2 := by
    unfold triangularMass
    nlinarith
  have hw : squareMass R ≤ (R : Real)^3/3 := by
    unfold squareMass
    nlinarith [sq_nonneg ((R : Real)-1)]
  obtain ⟨hk0, hk, he0, he, hc0, hc⟩ := fixed_constants_coarse
  have hvprod := mul_le_mul hahi hv hv0 hs0
  have hloss := mul_le_mul hvprod hk hk0 (by positivity : 0 ≤ (S : Real)*((R : Real)^2/2))
  have hlinear := mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ 2*((S : Real)-1/2)*R)
  have hlin : 2*((S : Real)-1/2)*R*errorConstantUpper ≤
      comparisonScale R S/10000 := by
    have hsr := mul_nonneg hs0 hr0
    have hh := mul_le_mul_of_nonneg_left hahi (by positivity : (0 : Real) ≤ 19800*R)
    have hrr := mul_le_mul_of_nonneg_left (show (19800 : Real) ≤ (R : Real)/10000 by linarith) hsr
    unfold comparisonScale
    nlinarith only [hlinear, hh, hrr]
  have hwprod := mul_le_mul hw hc hc0 (by positivity : (0 : Real) ≤ (R : Real)^3/3)
  have hdim := mul_le_mul_of_nonneg_right hRS (sq_nonneg (R : Real))
  have hquad : squareMass R*(squareConstantUpper+FirstEnderInterval.tailBudget) ≤
      comparisonScale R S*((56/1250)*K) := by
    unfold comparisonScale
    nlinarith only [hwprod, hdim]
  apply (le_div_iff₀ (comparisonScale_pos R S (by omega) (by omega))).2
  unfold rawPrimeMassLower
  unfold comparisonScale at hmain hlin hquad ⊢
  nlinarith only [hmain, hloss, hlin, hquad,
    mul_nonneg (sq_nonneg (R : Real)) hs0]




def residualCoeff (p : Nat) : Real :=
  (1-1/1000000 : Real)/(25000002/1000000)-(p : Real)/1875 -
    1/(p : Real)+(25/3-1/2000000 : Real)/(p : Real)^2

theorem residual_point_lower (R S p : Nat) (hS : 1000000 ≤ S)
    (h25 : 25*S ≤ R) (hK : (R : Real) ≤ (25000002/1000000 : Real)*S)
    (hp : 0 < p) (hp25 : p ≤ 25) :
    residualCoeff p ≤
      2*((valuationWeight R S p : Real)-uniformValuationLower R S p)/comparisonScale R S := by
  have h := sub_le_sub (normalized_weight_lower_455 R S p hS h25 hK hp hp25)
    (Phase452.uniform_proxy_upper R S p hS h25 hp)
  have he : 2*((valuationWeight R S p : Real)-uniformValuationLower R S p)/
      comparisonScale R S =
      2*(valuationWeight R S p : Real)/comparisonScale R S-
        2*uniformValuationLower R S p/comparisonScale R S := by
    rw [mul_sub,sub_div]
  rw [he]
  unfold residualCoeff
  linarith only [h]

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
  | 7 => 123521497
  | 11 => 29001865
  | 13 => 13987201
  | 17 => 2676883
  | 19 => 939478
  | 23 => 25151
  | _ => 0

private theorem residual_point_constants (p : Nat) (hp : p ∈ Phase452.rampPrimes) :
    0 < p ∧ p ≤ 25 ∧ 0 ≤ residualCoeff p ∧ 0 ≤ residualLogFloor p ∧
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

theorem residualNum_sum : (∑ p ∈ Phase452.rampPrimes,residualNum p) = 170152075 := by decide +kernel

/-- Only the amount missing from the old proxy is credited. -/
theorem normalized_ramp_residual (R S : Nat) (hS : 1000000 ≤ S)
    (h25 : 25*S ≤ R) (hK : (R : Real) ≤ (25000002/1000000 : Real)*S) :
    (17014/100000 : Real) ≤ 2*Phase452.rampResidual R S/comparisonScale R S := by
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



end
end TenthDiscriminant.Phase455

#print axioms TenthDiscriminant.Phase455.recovered35_normalized_gain_455
#print axioms TenthDiscriminant.Phase455.rawPrimeMassLower_aspect_ratio_455
#print axioms TenthDiscriminant.Phase455.normalized_ramp_residual
#audit_namespace TenthDiscriminant.Phase455
