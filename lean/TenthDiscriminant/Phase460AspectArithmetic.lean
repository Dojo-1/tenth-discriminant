import TenthDiscriminant.Phase455Arithmetic200

/-! Phase460: parameterize the previously fixed aspect ratio.
No new divisor or field bound. Generic local arithmetic transports
are candidates until independently compiled and audited. -/
namespace TenthDiscriminant.Phase460
open TenthDiscriminant FirstCertificate Phase408 Phase323 Phase259 Phase331
open scoped BigOperators Classical
set_option autoImplicit false
noncomputable section

theorem normalized_weight_lower (R S p k : Nat) (K : Real)
    (hS : 1000000 ≤ S) (hk : 0 < k) (hK0 : 0 < K)
    (h25 : k*S ≤ R) (hK : (R : Real) ≤ K*S)
    (hp : 0 < p) (hp25 : p ≤ k) :
    (1-1/1000000 : Real)/K-
      (p : Real)/(3*(k : Real)^2) ≤ 2*(valuationWeight R S p : Real)/comparisonScale R S := by
  have hs : (0 : Real) < S := by exact_mod_cast (show 0 < S by omega)
  have hrN : 0 < R := lt_of_lt_of_le (Nat.mul_pos hk (by omega)) h25
  have hr : (0 : Real) < R := by exact_mod_cast hrN
  have hkR : (0 : Real) < k := by exact_mod_cast hk
  have hs0 : (1000000 : Real) ≤ S := by exact_mod_cast hS
  have h25R : (k : Real)*S ≤ R := by exact_mod_cast h25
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
  have hlo : (1 : Real)/K ≤ (S : Real)/R := by
    apply (div_le_div_iff₀ hK0 hr).2
    simpa only [one_mul,mul_comm (S : Real) K] using hK
  have hhi : (S : Real)/R ≤ 1/(k : Real) := by
    apply (div_le_div_iff₀ hr hkR).2
    simpa only [one_mul,mul_comm (S : Real) (k : Real)] using h25R
  have hpred : (1-1/1000000 : Real)*S ≤ (S : Real)-1 := by linarith
  have hfirst : (1-1/1000000 : Real)/K ≤ ((S : Real)-1)/R := by
    calc
      _ = (1-1/1000000 : Real)*(1/K) := by ring
      _ ≤ (1-1/1000000 : Real)*((S : Real)/R) :=
        mul_le_mul_of_nonneg_left hlo (by norm_num)
      _ = ((1-1/1000000 : Real)*S)/R := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hpred hr.le
  have hsq := pow_le_pow_left₀ (show 0 ≤ (S : Real)/R by positivity) hhi 2
  have hsecond : (p : Real)*((S : Real)^2-1)/(3*(R : Real)^2) ≤ (p : Real)/(3*(k : Real)^2) := by
    calc
      _ ≤ (p : Real)*(S : Real)^2/(3*(R : Real)^2) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)) (by positivity)
      _ = ((p : Real)/3)*((S : Real)/R)^2 := by field_simp [hr.ne'] <;> ring
      _ ≤ ((p : Real)/3)*(1/(k : Real))^2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = _ := by field_simp [hkR.ne'] <;> ring
  rw [he]
  linarith only [hfirst,hsecond]





theorem uniform_proxy_upper (R S p k : Nat) (hS : 1000000 ≤ S)
    (hk : 0 < k) (h25 : k*S ≤ R) (hp : 0 < p) :
    2*uniformValuationLower R S p/comparisonScale R S ≤
      1/(p : Real)-((k : Real)/3-1/2000000)/(p : Real)^2 := by
  have hs : (0 : Real) < S := by exact_mod_cast (show 0 < S by omega)
  have hrN : 0 < R := lt_of_lt_of_le (Nat.mul_pos hk (by omega)) h25
  have hr : (0 : Real) < R := by exact_mod_cast hrN
  have hpR : (0 : Real) < p := by exact_mod_cast hp
  have hs0 : (1000000 : Real) ≤ S := by exact_mod_cast hS
  have h25R : (k : Real)*S ≤ R := by exact_mod_cast h25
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
  have hratio : (k : Real)/3 ≤ (R : Real)/(3*(S : Real)) := by
    apply (le_div_iff₀ (by positivity : 0 < 3*(S : Real))).2
    linarith only [h25R]
  have hq : ((k : Real)/3-1/2000000) ≤
      ((R : Real)-1)*(2*(R : Real)-1)/(6*(R : Real)*S) := by
    have hident : ((R : Real)-1)*(2*(R : Real)-1)/(6*(R : Real)*S) =
        (R : Real)/(3*(S : Real))-1/(2*(S : Real))+1/(6*(R : Real)*S) := by
      field_simp [hr.ne',hs.ne'] <;> ring
    rw [hident]
    linarith only [hratio,hSinv,show 0 ≤ (1 : Real)/(6*(R : Real)*S) by positivity]
  rw [he]
  have hq' := div_le_div_of_nonneg_right hq (sq_nonneg (p : Real))
  linarith only [hf,hq']


/-- Matched exact-weight minus old-proxy residual at a variable aspect.
The proxy is subtracted before any gain is credited. -/
theorem residual_point_lower (R S p k : Nat) (K : Real)
    (hS : 1000000 ≤ S) (hk : 0 < k) (hK0 : 0 < K)
    (hlo : k*S ≤ R) (hhi : (R : Real) ≤ K*S)
    (hp : 0 < p) (hpk : p ≤ k) :
    (1-1/1000000 : Real)/K-(p : Real)/(3*(k : Real)^2)-
      1/(p : Real)+((k : Real)/3-1/2000000)/(p : Real)^2 ≤
      2*((valuationWeight R S p : Real)-uniformValuationLower R S p)/
        comparisonScale R S := by
  have h := sub_le_sub (normalized_weight_lower R S p k K hS hk hK0 hlo hhi hp hpk)
    (uniform_proxy_upper R S p k hS hk hlo hp)
  have he : 2*((valuationWeight R S p : Real)-uniformValuationLower R S p)/
      comparisonScale R S =
      2*(valuationWeight R S p : Real)/comparisonScale R S-
        2*uniformValuationLower R S p/comparisonScale R S := by
    rw [mul_sub,sub_div]
  rw [he]
  linarith only [h]

/-- Phase488 keeps six decimal places before the square term is scaled by K/3. -/
theorem rawPrimeMassLower_precise (R S : Nat) (K : Real)
    (hR : 198000000 ≤ R) (hS : 500000 ≤ S) (_hK : 0 ≤ K)
    (hRS : (R : Real) ≤ K*S) (hlog : 2 ≤ Real.log R) :
    (999997/1000000 : Real)*Real.log R-(329107/100000+(134281/3000000)*K) ≤
      rawPrimeMassLower R S FirstEnderInterval.tailBudget/comparisonScale R S := by
  have hr : (198000000 : Real) ≤ R := by exact_mod_cast hR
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
  obtain ⟨hk0, _, _, he, hc0, _⟩ := fixed_constants_coarse
  have hk : factorialConstantUpper + FirstEnderInterval.tailBudget -
      linearConstantLower ≤ 1790954/1000000 := by
    norm_num [factorialConstantUpper, FirstEnderInterval.tailBudget, linearConstantLower]
  have hc : squareConstantUpper + FirstEnderInterval.tailBudget ≤ 134281/1000000 := by
    norm_num [squareConstantUpper, FirstEnderInterval.tailBudget]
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
      comparisonScale R S*((134281/3000000)*K) := by
    unfold comparisonScale
    nlinarith only [hwprod, hdim]
  apply (le_div_iff₀ (comparisonScale_pos R S (by omega) (by omega))).2
  unfold rawPrimeMassLower
  unfold comparisonScale at hmain hlin hquad ⊢
  nlinarith only [hmain, hloss, hlin, hquad,
    mul_nonneg (sq_nonneg (R : Real)) hs0]





/-- Use the available row dimension before rounding the logarithmic coefficient. -/
theorem factorialLower_large (R : Nat) (hR : 100000000 ≤ R)
    (hlog : 2 ≤ Real.log R) :
    (R : Real)^2/2*((99999999/100000000 : Real)^2*Real.log R-1500004/1000000) ≤
      factorialLower R := by
  have hr : (100000000 : Real) ≤ R := by exact_mod_cast hR
  have hlogp := log_predecessor_lower R (by linarith)
  have hpred : (99999999/100000000 : Real)*R ≤ (R : Real)-1 := by linarith
  have hsq : ((99999999/100000000 : Real)*R)^2 ≤ ((R : Real)-1)^2 := by
    apply pow_le_pow_left₀ (by positivity) hpred
  have hp : 0 ≤ Real.log R-2/1000000 := by linarith
  have hm := mul_le_mul_of_nonneg_right hsq hp
  have hl := mul_le_mul_of_nonneg_left hlogp (sq_nonneg ((R : Real)-1))
  have hnorm : ((R : Real)-1)^2 ≤ (R : Real)^2 := by nlinarith
  unfold factorialLower
  rw [Nat.cast_sub (by omega : 1 ≤ R)]
  simp only [Nat.cast_one]
  nlinarith [sq_nonneg (R : Real)]

theorem rawPrimeMassLower_large (R S : Nat) (K : Real)
    (hR : 355000000 ≤ R) (hS : 10000000 ≤ S) (_hK : 0 ≤ K)
    (hRS : (R : Real) ≤ K*S) (hlog : 2 ≤ Real.log R) :
    (9999999/10000000 : Real)*Real.log R-(329102/100000+(134281/3000000)*K) ≤
      rawPrimeMassLower R S FirstEnderInterval.tailBudget/comparisonScale R S := by
  have hr : (355000000 : Real) ≤ R := by exact_mod_cast hR
  have hs : (10000000 : Real) ≤ S := by exact_mod_cast hS
  have hr0 : (0 : Real) ≤ R := Nat.cast_nonneg _
  have hs0 : (0 : Real) ≤ S := Nat.cast_nonneg _
  have ha : (19999999/20000000 : Real)*S ≤ (S : Real)-1/2 := by linarith
  have hahi : (S : Real)-1/2 ≤ S := by linarith
  have ha0 : 0 ≤ (S : Real)-1/2 := by linarith
  have hf := factorialLower_large R (by omega) hlog
  have hbase : 0 ≤ (R : Real)^2/2*
      ((99999999/100000000 : Real)^2*Real.log R-1500004/1000000) := by
    apply mul_nonneg (by positivity)
    linarith
  have hfa := mul_le_mul_of_nonneg_left hf (show 0 ≤ 2*((S : Real)-1/2) by linarith)
  have hscale := mul_le_mul_of_nonneg_right ha hbase
  have hmain : comparisonScale R S*
      ((9999999/10000000 : Real)*Real.log R-150001/100000) ≤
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
  obtain ⟨hk0, _, _, he, hc0, _⟩ := fixed_constants_coarse
  have hk : factorialConstantUpper + FirstEnderInterval.tailBudget -
      linearConstantLower ≤ 1790954/1000000 := by
    norm_num [factorialConstantUpper, FirstEnderInterval.tailBudget, linearConstantLower]
  have hc : squareConstantUpper + FirstEnderInterval.tailBudget ≤ 134281/1000000 := by
    norm_num [squareConstantUpper, FirstEnderInterval.tailBudget]
  have hvprod := mul_le_mul hahi hv hv0 hs0
  have hloss := mul_le_mul hvprod hk hk0 (by positivity : 0 ≤ (S : Real)*((R : Real)^2/2))
  have hlinear := mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ 2*((S : Real)-1/2)*R)
  have hlin : 2*((S : Real)-1/2)*R*errorConstantUpper ≤
      comparisonScale R S*(56/1000000) := by
    have hsr := mul_nonneg hs0 hr0
    have hh := mul_le_mul_of_nonneg_left hahi (by positivity : (0 : Real) ≤ 19800*R)
    have hrr := mul_le_mul_of_nonneg_left (show (19800 : Real) ≤ (R : Real)*(56/1000000) by linarith) hsr
    unfold comparisonScale
    nlinarith only [hlinear, hh, hrr]
  have hwprod := mul_le_mul hw hc hc0 (by positivity : (0 : Real) ≤ (R : Real)^3/3)
  have hdim := mul_le_mul_of_nonneg_right hRS (sq_nonneg (R : Real))
  have hquad : squareMass R*(squareConstantUpper+FirstEnderInterval.tailBudget) ≤
      comparisonScale R S*((134281/3000000)*K) := by
    unfold comparisonScale
    nlinarith only [hwprod, hdim]
  apply (le_div_iff₀ (comparisonScale_pos R S (by omega) (by omega))).2
  unfold rawPrimeMassLower
  unfold comparisonScale at hmain hlin hquad ⊢
  nlinarith only [hmain, hloss, hlin, hquad,
    mul_nonneg (sq_nonneg (R : Real)) hs0]





theorem rawPrimeMassLower_aspect_ratio_460 (R S : Nat) (K : Real)
    (hR : 198000000 ≤ R) (hS : 500000 ≤ S) (_hK : 0 ≤ K)
    (hRS : (R : Real) ≤ K*S) (hlog : 2 ≤ Real.log R) :
    (999997/1000000 : Real)*Real.log R-(32923/10000+(56/1250)*K) ≤
      rawPrimeMassLower R S FirstEnderInterval.tailBudget/comparisonScale R S := by
  linarith only [_hK, rawPrimeMassLower_precise R S K hR hS _hK hRS hlog]

end
end TenthDiscriminant.Phase460

#print axioms TenthDiscriminant.Phase460.normalized_weight_lower
#print axioms TenthDiscriminant.Phase460.uniform_proxy_upper
#print axioms TenthDiscriminant.Phase460.residual_point_lower
#print axioms TenthDiscriminant.Phase460.rawPrimeMassLower_aspect_ratio_460
#audit_namespace TenthDiscriminant.Phase460
