import TenthDiscriminant.Phase451Field246Candidate

/-! Phase452: replace selected retained prime proxies by their exact
valuation ramp, retaining only the residual relative to the old proxy.
No additional determinant divisor, no new discriminant-domain claim. -/
namespace TenthDiscriminant.Phase452
open TenthDiscriminant FirstCertificate Phase408 Phase323 Phase259 Phase331
open scoped BigOperators Classical
set_option autoImplicit false
noncomputable section

theorem normalized_weight_lower_452 (R S p : Nat) (hS : 1000000 ≤ S)
    (h25 : 25*S ≤ R) (hK : (R : Real) ≤ (25000001/1000000 : Real)*S)
    (hp : 0 < p) (hp25 : p ≤ 25) :
    (1-1/1000000 : Real)/(25000001/1000000)-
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
  have hlo : (1 : Real)/(25000001/1000000 : Real) ≤ (S : Real)/R := by
    apply (div_le_div_iff₀ (by norm_num : (0 : Real)<25000001/1000000) hr).2
    simpa only [one_mul,mul_comm (S : Real) (25000001/1000000 : Real)] using hK
  have hhi : (S : Real)/R ≤ 1/25 := (div_le_iff₀ hr).2 (by linarith)
  have hpred : (1-1/1000000 : Real)*S ≤ (S : Real)-1 := by linarith
  have hfirst : (1-1/1000000 : Real)/(25000001/1000000) ≤ ((S : Real)-1)/R := by
    calc
      _ = (1-1/1000000 : Real)*(1/(25000001/1000000)) := by ring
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



theorem uniform_proxy_upper (R S p : Nat) (hS : 1000000 ≤ S)
    (h25 : 25*S ≤ R) (hp : 0 < p) :
    2*uniformValuationLower R S p/comparisonScale R S ≤
      1/(p : Real)-(25/3-1/2000000 : Real)/(p : Real)^2 := by
  have hs : (0 : Real) < S := by exact_mod_cast (show 0 < S by omega)
  have hr : (0 : Real) < R := by exact_mod_cast (show 0 < R by omega)
  have hpR : (0 : Real) < p := by exact_mod_cast hp
  have hs0 : (1000000 : Real) ≤ S := by exact_mod_cast hS
  have h25R : (25 : Real)*S ≤ R := by exact_mod_cast h25
  have he : 2*uniformValuationLower R S p/comparisonScale R S =
      (1-1/(2*(S : Real)))*((1-1/(R : Real))/(p : Real)-2/(R : Real)) -
        (((R : Real)-1)*(2*(R : Real)-1)/(6*(R : Real)*S))/(p : Real)^2 := by
    unfold uniformValuationLower comparisonScale triangularMass squareMass
    field_simp [hr.ne',hs.ne',hpR.ne'] <;> ring
  have hSinv : (1 : Real)/(2*(S : Real)) ≤ 1/2000000 := by
    apply (div_le_iff₀ (by positivity : 0 < 2*(S : Real))).2
    linarith only [hs0]
  have hA0 : 0 ≤ 1-1/(2*(S : Real)) := by linarith
  have hA1 : 1-1/(2*(S : Real)) ≤ 1 := by
    exact sub_le_self _ (by positivity)
  have hB : (1-1/(R : Real))/(p : Real)-2/(R : Real) ≤ 1/(p : Real) := by
    have hh := div_le_div_of_nonneg_right
      (sub_le_self (1 : Real) (show 0 ≤ 1/(R : Real) by positivity)) hpR.le
    linarith only [hh,show 0 ≤ (2 : Real)/(R : Real) by positivity]
  have hf : (1-1/(2*(S : Real)))*((1-1/(R : Real))/(p : Real)-2/(R : Real)) ≤
      1/(p : Real) := by
    calc
      _ ≤ (1-1/(2*(S : Real)))*(1/(p : Real)) := mul_le_mul_of_nonneg_left hB hA0
      _ ≤ 1*(1/(p : Real)) := mul_le_mul_of_nonneg_right hA1 (by positivity)
      _ = _ := one_mul _
  have hratio : (25/3 : Real) ≤ (R : Real)/(3*(S : Real)) := by
    apply (le_div_iff₀ (by positivity : 0 < 3*(S : Real))).2
    linarith only [h25R]
  have hq : (25/3-1/2000000 : Real) ≤
      ((R : Real)-1)*(2*(R : Real)-1)/(6*(R : Real)*S) := by
    have hident : ((R : Real)-1)*(2*(R : Real)-1)/(6*(R : Real)*S) =
        (R : Real)/(3*(S : Real))-1/(2*(S : Real))+1/(6*(R : Real)*S) := by
      field_simp [hr.ne',hs.ne'] <;> ring
    rw [hident]
    linarith only [hratio,hSinv,show 0 ≤ (1 : Real)/(6*(R : Real)*S) by positivity]
  rw [he]
  have hq' := div_le_div_of_nonneg_right hq (sq_nonneg (p : Real))
  linarith only [hf,hq']

def rampPrimes : Finset Nat := {7,11,13,17,19,23}

def residualCoeff (p : Nat) : Real :=
  (1-1/1000000 : Real)/(25000001/1000000)-(p : Real)/1875 -
    1/(p : Real)+(25/3-1/2000000 : Real)/(p : Real)^2

def rampResidual (R S : Nat) : Real :=
  ∑ p ∈ rampPrimes, ((valuationWeight R S p : Real)-uniformValuationLower R S p)*Real.log p

theorem residual_point_lower (R S p : Nat) (hS : 1000000 ≤ S)
    (h25 : 25*S ≤ R) (hK : (R : Real) ≤ (25000001/1000000 : Real)*S)
    (hp : 0 < p) (hp25 : p ≤ 25) :
    residualCoeff p ≤
      2*((valuationWeight R S p : Real)-uniformValuationLower R S p)/comparisonScale R S := by
  have h := sub_le_sub (normalized_weight_lower_452 R S p hS h25 hK hp hp25)
    (uniform_proxy_upper R S p hS h25 hp)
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
  | 7 => 123521500
  | 11 => 29001868
  | 13 => 13987205
  | 17 => 2676887
  | 19 => 939483
  | 23 => 25156
  | _ => 0

private theorem residual_point_constants (p : Nat) (hp : p ∈ rampPrimes) :
    0 < p ∧ p ≤ 25 ∧ 0 ≤ residualCoeff p ∧ 0 ≤ residualLogFloor p ∧
      (residualNum p : Real)/1000000000 ≤ residualCoeff p*residualLogFloor p := by
  simp [rampPrimes] at hp
  rcases hp with h|h|h|h|h|h <;> subst p <;>
    norm_num [residualCoeff,residualLogFloor,residualNum]

private theorem residual_log_lower (p : Nat) (hp : p ∈ rampPrimes) :
    residualLogFloor p ≤ Real.log (p : Real) := by
  simp [rampPrimes] at hp
  rcases hp with h|h|h|h|h|h <;> subst p
  all_goals first
    | simpa [residualLogFloor] using log_lower_7
    | simpa [residualLogFloor] using log_lower_11
    | simpa [residualLogFloor] using log_lower_13
    | simpa [residualLogFloor] using log_lower_17
    | simpa [residualLogFloor] using log_lower_19
    | simpa [residualLogFloor] using log_lower_23

theorem residualNum_sum : (∑ p ∈ rampPrimes,residualNum p) = 170152099 := by decide +kernel

/-- Only the amount missing from the old proxy is credited. -/
theorem normalized_ramp_residual (R S : Nat) (hS : 1000000 ≤ S)
    (h25 : 25*S ≤ R) (hK : (R : Real) ≤ (25000001/1000000 : Real)*S) :
    (17014/100000 : Real) ≤ 2*rampResidual R S/comparisonScale R S := by
  have hpoint (p : Nat) (hp : p ∈ rampPrimes) :
      (residualNum p : Real)/1000000000 ≤
        (2*((valuationWeight R S p : Real)-uniformValuationLower R S p)/
          comparisonScale R S)*Real.log p := by
    obtain ⟨hp0,hp25,hc,hl,hn⟩ := residual_point_constants p hp
    have h := residual_point_lower R S p hS h25 hK hp0 hp25
    exact hn.trans (mul_le_mul h (residual_log_lower p hp) hl (hc.trans h))
  have hs := Finset.sum_le_sum (fun p hp => hpoint p hp)
  rw [← Finset.sum_div,← Nat.cast_sum,residualNum_sum] at hs
  have he : (∑ p ∈ rampPrimes,
      (2*((valuationWeight R S p : Real)-uniformValuationLower R S p)/
        comparisonScale R S)*Real.log p) = 2*rampResidual R S/comparisonScale R S := by
    unfold rampResidual
    rw [Finset.mul_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [he] at hs
  linarith only [hs]

/-- Recover the residual on a subset of the EXISTING retained primes. -/
theorem uniform_plus_residual_le_retained (R S : Nat) (hS : 1 ≤ S) :
    uniformSmallOddLower R S 7 10000+rampResidual R S ≤ retainedSevenMass R S := by
  have hsub : rampPrimes ⊆ retainedSmallPrimes 7 10000 := by
    intro p hp
    simp [rampPrimes] at hp
    simp only [retainedSmallPrimes,productionSmallPrimes,Finset.mem_filter,Finset.mem_range]
    rcases hp with h|h|h|h|h|h <;> subst p <;>
      exact ⟨⟨by decide,by decide⟩,by decide⟩
  have hcorr : rampResidual R S ≤
      ∑ p ∈ retainedSmallPrimes 7 10000,
        ((valuationWeight R S p : Real)-uniformValuationLower R S p)*Real.log p := by
    unfold rampResidual
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro p hp _
    have hprime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    exact mul_nonneg (sub_nonneg.mpr (uniformValuationLower_le R S p hS hprime.pos))
      (Real.log_nonneg (by exact_mod_cast hprime.one_le))
  have hsum : uniformSmallOddLower R S 7 10000 =
      ∑ p ∈ retainedSmallPrimes 7 10000, uniformValuationLower R S p*Real.log p := by
    unfold uniformSmallOddLower primeLogLinearConstant primeLogSquareConstant primeLogErrorConstant
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_div,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    unfold uniformValuationLower
    ring
  calc
    _ ≤ uniformSmallOddLower R S 7 10000+
        ∑ p ∈ retainedSmallPrimes 7 10000,
          ((valuationWeight R S p : Real)-uniformValuationLower R S p)*Real.log p :=
      add_le_add_left hcorr _
    _ = _ := by
      rw [hsum,← Finset.sum_add_distrib]
      unfold retainedSevenMass
      apply Finset.sum_congr rfl
      intro p _
      ring

/-- Correct the raw lower, not the clipped small-prime mass. This avoids
adding a positive residual twice if the old proxy happens to be negative. -/
def correctedMass (R S : Nat) : Real :=
  rawPrimeMassLower R S FirstEnderInterval.tailBudget+2*small35Mass R S+2*rampResidual R S

theorem correctedMass_le_exactOdd (R S : Nat) (hR : 2 ≤ R) (hS : 1 ≤ S)
    (hRS : R ≤ 10000*S) : correctedMass R S ≤ exactOddPrimeMass R S := by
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
  have ht := FirstEnderInterval.tail_le_budget
  have hf' := mul_le_mul_of_nonneg_left hf ha
  have ht' := mul_le_mul_of_nonneg_left ht (mul_nonneg ha (triangularMass_nonneg R))
  have ht'' := mul_le_mul_of_nonneg_left ht (squareMass_nonneg R)
  have htail : ((S : Real)-1/2)*
      (factorialLower R-certifiedFactorialUpper R-triangularMass R*FirstEnderInterval.tailBudget)-
        squareMass R*FirstEnderInterval.tailBudget/2 ≤
      enderTailLower R S 10000 (enderTailIntegral 10000) := by
    unfold enderTailLower
    nlinarith only [hf',ht',ht'']
  have hclip := le_max_left (enderTailLower R S 10000 (enderTailIntegral 10000)) (0 : Real)
  have hraw : rawPrimeMassLower R S FirstEnderInterval.tailBudget =
      2*(certifiedSmallOddLower R S+((S : Real)-1/2)*
        (factorialLower R-certifiedFactorialUpper R-triangularMass R*FirstEnderInterval.tailBudget)-
          squareMass R*FirstEnderInterval.tailBudget/2) := by
    unfold rawPrimeMassLower certifiedSmallOddLower certifiedFactorialUpper
    ring
  have hprod : correctedMass R S ≤ enderPrimeMassLower R S 10000 (enderTailIntegral 10000) := by
    unfold correctedMass enderPrimeMassLower
    rw [hraw]
    linarith only [hsmall,htail,hclip]
  exact hprod.trans (enderPrimeMassLower_le_exact_production R S 10000 hR hS (by decide) hRS)

theorem corrected_normalized_lower_246 (D : Nat) (hD : (246 : Nat)^4 ≤ D) :
    (999997/1000000 : Real)*Real.log D-552629/100000 ≤
      correctedMass (Tuned.R D) (Tuned.S D)/comparisonScale (Tuned.R D) (Tuned.S D) := by
  obtain ⟨hS,hR,h25,hK,hrho,hrhoS⟩ := Tuned.stronger_dimensions_246 D hD
  have hr := Tuned.normalized_lower_246 D hD
  have h35 := Phase448.recovered35_normalized_gain_448 _ _ hS h25 hK
  have hres := normalized_ramp_residual _ _ (by omega : 1000000 ≤ Tuned.S D) h25 hK
  unfold correctedMass
  simp only [add_div]
  linarith only [hr,h35,hres]

theorem original_source_corrected_lower_246
    (D : Nat)
    (hD : (246 : Nat)^4 ≤ D)
    [Fact ((D : Int)%4=3)] (hsq : Squarefree D)
    (hc : NumberField.classNumber
       (QuadraticField (((D : Int)+1)/4)) = 1)
    :
    (999997/1000000 : Real)*Real.log D-552629/100000 +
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
  have hd := Tuned.dimensions_246 D hD
  have hR : 0 < R := by dsimp [R]; omega
  have hS : 0 < S := by dsimp [S]; omega
  have hcap : D ≤ 5*R := by
    change D ≤ 5*(D/4)
    omega
  have hpositive := Tuned.radius256_integer_gram_pos_246 D hD
  obtain ⟨hC,hRC,hCS,hRbig⟩ := Phase450.radius256_capacity_246 D hD
  have hselect : R*S ≤ Q.card*S := Nat.mul_le_mul_right S hRC
  have hsource := joint_selection_log_of_pos D (Tuned.radius256 D) R S
    hsq hc (by omega) (Tuned.strict_inertness D) hC hselect hpositive
  have hodd := correctedMass_le_exactOdd R S (by omega) (by omega) hd.2.2.2.1
  have h35 := TenthDiscriminant.Phase262.enhancedOddMass_ge_old_plus_horizontal
    R S (by omega)
  have heq := jointOddMass_eq_enhanced_plus_ten R S (by omega)
  have hsplit : exactOddPrimeMass R S+(horizontalPrimeMass R S : Real)/500+
      Phase438.tenMass R S ≤ jointOddMass R S := by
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
      correctedMass R S +
      (horizontalPrimeMass R S : Real)/500 +
      Phase438.tenMass R S +
      extraMass R S Q.card ≤
        Real.log ((integerRectangularTraceGram Q D S R S).det : Real) := by
    nlinarith only [hsource,hodd,hsplit]
  have hp := comparisonScale_pos R S hR hS
  have hscaled := div_le_div_of_nonneg_right hmass hp.le
  simp only [add_div] at hscaled
  have hbase := corrected_normalized_lower_246 D hD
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
  have hK := (Tuned.stronger_dimensions_246 D hD).2.2.2.1
  have hten := Phase450.normalized_ten_prime_lower_246 R S hR hS hRbig hK
  have hextra := Phase450.normalized_extraMass_lower_246 D hD
  dsimp [R,S,Q] at *
  linarith only [hscaled,hbase,hbin,hthree,hbinary,hten,hextra]





end
end TenthDiscriminant.Phase452

#print axioms TenthDiscriminant.Phase452.uniform_proxy_upper
#print axioms TenthDiscriminant.Phase452.normalized_ramp_residual
#print axioms TenthDiscriminant.Phase452.correctedMass_le_exactOdd
#print axioms TenthDiscriminant.Phase452.original_source_corrected_lower_246
#audit_namespace TenthDiscriminant.Phase452
