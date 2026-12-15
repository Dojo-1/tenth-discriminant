import TenthDiscriminant.Phase446Field250Candidate

/-! Phase448: recover the discarded unsaturated 3/5 valuation rows
and refine the existing raw linear error. These are local arithmetic
transports, not a 246^4 field theorem. -/
namespace TenthDiscriminant.Phase448
open TenthDiscriminant FirstCertificate
open scoped BigOperators Classical
set_option autoImplicit false
noncomputable section

def depthMass (R p t : Nat) : Nat :=
  ∑ r ∈ Finset.range R, min (r/p) t

/-- Adding a derivative depth counts exactly the rows above its
valuation threshold, including the unsaturated staircase. -/
theorem depthMass_succ (R p t : Nat) (hp : 0 < p) :
    depthMass R p (t+1) = depthMass R p t+(R-p*(t+1)) := by
  have he (r : Nat) : min (r/p) (t+1) =
      min (r/p) t+(if p*(t+1) ≤ r then 1 else 0) := by
    by_cases h : p*(t+1) ≤ r
    · have hq : t+1 ≤ r/p := (Nat.le_div_iff_mul_le hp).2
        (by simpa only [Nat.mul_comm] using h)
      have ht : t ≤ r/p := by omega
      simp only [min_eq_right hq,min_eq_right ht,if_pos h]
    · have hq : r/p ≤ t := by
        by_contra hn
        have hle : t+1 ≤ r/p := by omega
        have hh := (Nat.le_div_iff_mul_le hp).1 hle
        exact h (by simpa only [Nat.mul_comm] using hh)
      simp [min_eq_left hq,min_eq_left (show r/p ≤ t+1 by omega),h]
  have hset : (Finset.range R).filter (fun r => p*(t+1) ≤ r) =
      Finset.Ico (p*(t+1)) R := by
    ext r
    simp [and_comm]
  have hc : (∑ r ∈ Finset.range R, (if p*(t+1) ≤ r then (1 : Nat) else 0)) =
      R-p*(t+1) := by
    calc
      _ = ∑ _r ∈ (Finset.range R).filter (fun r => p*(t+1) ≤ r), (1 : Nat) := by
        rw [Finset.sum_filter]
      _ = _ := by rw [hset]; simp
  unfold depthMass
  simp_rw [he]
  rw [Finset.sum_add_distrib,hc]

private theorem twice_depth_mass (R p t : Nat) (hp : 0 < p)
    (h : p*t ≤ R) :
    2*(depthMass R p t : Real) =
      2*(R : Real)*t-(p : Real)*t*((t : Real)+1) := by
  induction t with
  | zero => simp [depthMass]
  | succ t ih =>
    have hprev : p*t ≤ R :=
      (Nat.mul_le_mul_left p (Nat.le_succ t)).trans h
    have hi := ih hprev
    rw [depthMass_succ R p t hp,Nat.cast_add,Nat.cast_sub h]
    push_cast
    nlinarith only [hi]

private theorem weight_succ (R S p : Nat) :
    valuationWeight R (S+1) p = valuationWeight R S p+depthMass R p S := by
  unfold valuationWeight depthMass
  simp_rw [Finset.sum_range_succ]
  rw [Finset.sum_add_distrib]

/-- Exact unsaturated + saturated weight, under the explicit source
guard. No new prime or divisor is introduced. -/
theorem valuationWeight_full_ramp (R S p : Nat) (hp : 0 < p)
    (h : p*S ≤ R) :
    6*(valuationWeight R S p : Real) =
      3*(R : Real)*S*((S : Real)-1)-
      (p : Real)*S*((S : Real)-1)*((S : Real)+1) := by
  induction S with
  | zero => simp [valuationWeight]
  | succ S ih =>
    have hprev : p*S ≤ R :=
      (Nat.mul_le_mul_left p (Nat.le_succ S)).trans h
    have hi := ih hprev
    have hd := twice_depth_mass R p S hp hprev
    rw [weight_succ,Nat.cast_add,Nat.cast_succ]
    nlinarith only [hi,hd]

/-- Guarded full-ramp lower, normalized by the original comparisonScale. -/
theorem normalized_weight_lower (R S p : Nat) (hS : 36000000 ≤ S)
    (h25 : 25*S ≤ R) (hK : (R : Real) ≤ (25000001/1000000 : Real)*S)
    (hp : 0 < p) (hp25 : p ≤ 25) :
    (1-1/36000000 : Real)/(25000001/1000000)-
      (p : Real)/1875 ≤ 2*(valuationWeight R S p : Real)/comparisonScale R S := by
  have hs : (0 : Real) < S := by exact_mod_cast (show 0 < S by omega)
  have hr : (0 : Real) < R := by exact_mod_cast (show 0 < R by omega)
  have hs0 : (36000000 : Real) ≤ S := by exact_mod_cast hS
  have h25R : (25 : Real)*S ≤ R := by exact_mod_cast h25
  have h := (Nat.mul_le_mul_right S hp25).trans h25
  have hv := valuationWeight_full_ramp R S p hp h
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
  have hpred : (1-1/36000000 : Real)*S ≤ (S : Real)-1 := by linarith
  have hfirst : (1-1/36000000 : Real)/(25000001/1000000) ≤ ((S : Real)-1)/R := by
    calc
      _ = (1-1/36000000 : Real)*(1/(25000001/1000000)) := by ring
      _ ≤ (1-1/36000000 : Real)*((S : Real)/R) :=
        mul_le_mul_of_nonneg_left hlo (by norm_num)
      _ = ((1-1/36000000 : Real)*S)/R := by ring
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



theorem recovered35_normalized_gain_448 (R S : Nat) (hS : 36000000 ≤ S)
    (h25 : 25*S ≤ R) (hK : (R : Real) ≤ (25000001/1000000 : Real)*S) :
    (10227/100000 : Real) ≤ 2*small35Mass R S/comparisonScale R S := by
  have h3 := normalized_weight_lower R S 3 hS h25 hK (by decide) (by decide)
  have h5 := normalized_weight_lower R S 5 hS h25 hK (by decide) (by decide)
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

theorem rawPrimeMassLower_aspect_ratio_448 (R S : Nat) (K : Real)
    (hR : 915000000 ≤ R) (hS : 500000 ≤ S) (_hK : 0 ≤ K)
    (hRS : (R : Real) ≤ K*S) (hlog : 2 ≤ Real.log R) :
    (999997/1000000 : Real)*Real.log R-(32923/10000+(56/1250)*K) ≤
      rawPrimeMassLower R S FirstEnderInterval.tailBudget/comparisonScale R S := by
  have hr : (915000000 : Real) ≤ R := by exact_mod_cast hR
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



theorem raw_add_full_ramp_le_recovered_448 (R S : Nat) (I : Real)
    (hS : 36000000 ≤ S) (h25 : 25*S ≤ R)
    (hK : (R : Real) ≤ (25000001/1000000 : Real)*S) :
    rawPrimeMassLower R S I/comparisonScale R S+(10227/100000 : Real) ≤
      recoveredPrimeMassLower R S I/comparisonScale R S := by
  have hp := comparisonScale_pos R S (by omega) (by omega)
  have hraw := div_le_div_of_nonneg_right (rawPrimeMassLower_le_certified R S I) hp.le
  have hg := recovered35_normalized_gain_448 R S hS h25 hK
  have he : recoveredPrimeMassLower R S I/comparisonScale R S =
      certifiedPrimeMassLower R S I/comparisonScale R S+
        2*small35Mass R S/comparisonScale R S := by
    unfold recoveredPrimeMassLower
    rw [add_div]
  rw [he]
  linarith only [hraw,hg]

/-- Outside the full-ramp guard the polynomial must not be used. -/
theorem unguarded_full_ramp_rejected :
    ¬ 6*(valuationWeight 1 3 5 : Real) =
      3*(1 : Real)*3*(3-1)-5*3*(3-1)*(3+1) := by
  norm_num [valuationWeight,Finset.sum_range_succ]

end
end TenthDiscriminant.Phase448

#print axioms TenthDiscriminant.Phase448.valuationWeight_full_ramp
#print axioms TenthDiscriminant.Phase448.recovered35_normalized_gain_448
#print axioms TenthDiscriminant.Phase448.rawPrimeMassLower_aspect_ratio_448
#print axioms TenthDiscriminant.Phase448.raw_add_full_ramp_le_recovered_448
#audit_namespace TenthDiscriminant.Phase448
