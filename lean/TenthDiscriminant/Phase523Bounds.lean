import TenthDiscriminant.Phase522

/- Phase 523. Recheck only the S-dependent inequalities at the reduced
   threshold. The older field proofs keep their original hypotheses. -/
set_option maxHeartbeats 4000000

namespace TenthDiscriminant.Phase484
noncomputable section
open scoped Classical ComplexConjugate BigOperators
open FirstCertificate Phase435 Phase436 Phase443

theorem original_derivative_square_le_523 (rho S r j : Nat) (hrho : 0 < rho)
    (hS : 7470000 ≤ S) (_hrhoS : rho ≤ S)
    (hj : j < S) (hjr : j ≤ r) :
    ((r.descFactorial j : Real)/(rho : Real)^j)^2 ≤ Phase434.derivativeFactor rho S r := by
  unfold Phase434.derivativeFactor
  split_ifs with hlong
  · exact pow_le_pow_left₀ (by positivity)
      (Phase434.falling_ratio_monotone rho r (S-1) j hrho (by omega) (by omega)) 2
  · have h := radial_derivative_term_le rho r 0 S j hrho hjr hj
    rw [Phase434.factorial_term_identity rho r 0 j hrho hjr] at h
    have hp : (0 : Real) < rho := by exact_mod_cast hrho
    exact (mul_le_mul_left (pow_pos hp (2*(r+0)))).1 h

theorem derivative_square_le_515_523 (rho S r j : Nat) (hrho : 0 < rho)
    (hS : 7470000 ≤ S) (_hrhoS : rho ≤ S)
    (hj : j < S) (hjr : j ≤ r) :
    ((r.descFactorial j : Real)/(rho : Real)^j)^2 ≤ cappedFactor rho S r := by
  unfold cappedFactor
  split_ifs with h
  · rw [two_mul, Real.exp_add, ← sq]
    exact pow_le_pow_left₀ (by positivity) (falling_exp rho r j hrho hjr) 2
  · exact original_derivative_square_le_523 rho S r j hrho hS _hrhoS hj hjr

theorem actual_jet_square_523 (rho S r s j : Nat) (hrho : 1000 ≤ rho)
    (hS : 7470000 ≤ S) (hrhoS : rho ≤ S) (hs : s < S) (hj : j < S)
    (z : Complex) (hz : ‖z‖ ≤ rho) :
    ‖RadialJetMajorant.jet (rho^2/2 : Nat) r s j z‖^2 ≤
      rowSquareBound rho S r s := by
  have hp : 0 < rho := by omega
  have hb : 0 ≤ radialBase S r^(2*s) := pow_nonneg (radialBase_pos S r).le _
  by_cases hjr : j ≤ r
  · have h := banded_ordinary_jet rho S r s j hrho (by omega) hs hj hjr z hz
    have hsq : ‖RadialJetMajorant.jet (rho^2/2 : Nat) r s j z‖^2 ≤
        radialBase S r^(2*s)*((r.descFactorial j : Real)^2*
          (rho : Real)^(2*(r+s-j))) := by
      have hx := pow_le_pow_left₀ (norm_nonneg _) h 2
      convert hx using 1
      simp only [mul_pow,← pow_mul,Nat.mul_comm s 2,Nat.mul_comm (r+s-j) 2]
      ring
    apply hsq.trans
    unfold rowSquareBound
    apply mul_le_mul_of_nonneg_left _ hb
    rw [Phase434.factorial_term_identity rho r s j hp hjr]
    exact mul_le_mul_of_nonneg_left (derivative_square_le_515_523 rho S r j hp hS hrhoS hj hjr)
      (by positivity)
  · rw [RadialJetMajorant.high_jet_zero _ r s j (by omega) z]
    simpa using (rowSquareBound_pos rho S r s hp (by omega)).le

theorem actual_diagonal_515_523 (Q : Finset (Int × Int)) (D R S rho : Nat)
    (hrho : 1000 ≤ rho) (hS : 7470000 ≤ S) (hrhoS : rho ≤ S)
    (hbound : ∀ q ∈ Q, ‖pairEval D q‖ ≤ rho) (i : Fin (R*S)) :
    ((RadialOperator.gram Q D S R S (rho^2/2 : Nat)).map (Int.castRingHom Real)) i i ≤
      2*(Q.card : Real)*S*rowSquareBound rho S (i.val/S) (i.val%S) := by
  let B := rowSquareBound rho S (i.val/S) (i.val%S)
  rw [RadialDetBound.actual_diagonal]
  calc
    _ ≤ 2*∑ j ∈ Finset.range S, ∑ q ∈ Q, B := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro j hj
      apply Finset.sum_le_sum
      intro q hq
      exact actual_jet_square_523 rho S (i.val/S) (i.val%S) j hrho hS hrhoS
        (Nat.mod_lt _ (by omega)) (Finset.mem_range.mp hj) (pairEval D q) (hbound q hq)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      dsimp only [B]
      ring

end
end TenthDiscriminant.Phase484

namespace TenthDiscriminant.Phase500
noncomputable section
open scoped Classical ComplexConjugate BigOperators
open FirstCertificate Phase435 Phase436 Phase443 Phase484 Phase499

open Phase408 Phase323 Phase259 Phase331 in
private theorem log_two_upper : Real.log 2 ≤ (693148/1000000 : Real) := by
  have hc : checkPositiveLogBounds 8 2 1 (693147/1000000) (693148/1000000) = true := by
    norm_num [checkPositiveLogBounds,binaryLogLowerRat,binaryLogUpperRat,
      oddLogPrefixRat,oddLogRemainderRat,Finset.sum_range_succ]
  have h := checkPositiveLogBounds_sound 8 2 1 (693147/1000000) (693148/1000000) hc
  norm_num at h
  linarith only [h.2]

open Phase408 Phase323 Phase259 Phase331 in
private theorem log_thirteen_lower : (2564949/1000000 : Real) ≤ Real.log 13 := by
  have hc : checkPositiveLogBounds 8 13 3 (2564949/1000000) (2564950/1000000) = true := by
    norm_num [checkPositiveLogBounds,binaryLogLowerRat,binaryLogUpperRat,
      oddLogPrefixRat,oddLogRemainderRat,Finset.sum_range_succ]
  have h := checkPositiveLogBounds_sound 8 13 3 (2564949/1000000) (2564950/1000000) hc
  norm_num at h
  linarith only [h.1]

theorem gain_lower_515_523 (R S : ℕ) (hS : 7470000 ≤ S) (hR : 28*S ≤ R)
    (hK : (R : ℝ) ≤ (28000004/1000000 : ℝ)*S) :
    (63843/1000000 : ℝ)*comparisonScale R S ≤
      ∑ i : Fin (R*S), credit S (i.val/S) (i.val%S) := by
  rw [exact_credit R S (by omega) hR]
  have hs : (7470000:ℝ) ≤ S := by exact_mod_cast hS
  have hp : (0:ℝ) < S := by linarith
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg R) hK 2
  have hl : (25026561/1000000:ℝ) ≤ 13*Real.log 13 - 12*Real.log 2 := by
    linarith only [log_thirteen_lower, log_two_upper]
  have h1 := mul_le_mul_of_nonneg_left hsq (show 0 ≤ (63843/1000000:ℝ)*S by positivity)
  have h2 := mul_le_mul_of_nonneg_left hl
    (show 0 ≤ 2*(S:ℝ)^2*((S:ℝ)-1) from mul_nonneg (by positivity) (by linarith))
  have h3 := mul_le_mul_of_nonneg_left hs (sq_nonneg (S:ℝ))
  unfold comparisonScale
  linarith only [h1,h2,h3,sq_nonneg (S:ℝ)]

end
end TenthDiscriminant.Phase500

namespace TenthDiscriminant.Phase508
noncomputable section
open scoped Classical ComplexConjugate BigOperators
open FirstCertificate Phase435 Phase436 Phase484 Phase499 Phase500

theorem cast_floor_uniform_508_523 (S q : Nat) (hq : 0 < q) (hS : 7470000 ≤ S) :
    ((1/(q : Real))-1/7470000)*(S : Real) ≤ ((S/q : Nat) : Real) := by
  have hqR : (0 : Real) < q := by exact_mod_cast hq
  have hS0 : (7470000 : Real) ≤ S := by exact_mod_cast hS
  have hn : S ≤ q*(S/q)+q := by
    have hdiv := Nat.mod_add_div S q
    have hmod := Nat.mod_lt S hq
    omega
  have hc : (S : Real) ≤ (q : Real)*((S/q : Nat) : Real)+q := by exact_mod_cast hn
  have hd : (S : Real)/(q : Real) ≤ ((S/q : Nat) : Real)+1 := by
    apply (div_le_iff₀ hqR).2
    nlinarith only [hc]
  have he : ((1/(q : Real))-1/7470000)*(S : Real) =
      (S : Real)/(q : Real)-(S : Real)/7470000 := by ring
  rw [he]
  linarith only [hd,hS0]


theorem combined_penalty_515_523 (rho R S : Nat) (hS : 7470000 ≤ S)
    (hR : 28*S ≤ R) (hK : (R : Real) ≤ (28000004/1000000 : Real)*S)
    (hrho : 64*rho ≤ 17*S) :
    (2434/100000 : Real) ≤
      (((S : Real)-1)*(∑ r ∈ Finset.range R,radialLoss S r) +
       factLinear S*(∑ r ∈ Finset.range R,invActive rho S r) +
       factQuadratic S*(∑ r ∈ Finset.range R,invSqActive rho S r))/(R : Real)^2 := by
  have hsN : 0 < S := by omega
  have hrN : 0 < R := by omega
  have hs : (0 : Real) < S := by exact_mod_cast hsN
  have hr : (0 : Real) < R := by exact_mod_cast hrN
  have hs0 : (7470000 : Real) ≤ S := by exact_mod_cast hS
  let A : Real := 1-1/7470000
  let B : Real := 1-2/7470000
  let C : Real := 2-3/7470000
  let E : Real := 1-64/7470000
  let M0 : Real := 1007750212450037/1000000000000
  let M1 : Real := 3090757291619/1000000000000
  let M2 : Real := 749561898619/1000000000000
  let c0 : Real := A*(1/64-1/7470000)*M0
  let c1 : Real := A*B*E*M1
  let c2 : Real := A*B*C*E*M2/6
  have ha : A*(S : Real) ≤ (S : Real)-1 := by dsimp [A]; linarith
  have hb : B*(S : Real) ≤ (S : Real)-2 := by dsimp [B]; linarith
  have hc : C*(S : Real) ≤ 2*(S : Real)-3 := by dsimp [C]; linarith
  have h64 := cast_floor_uniform_508_523 S 64 (by decide) hS
  have hrad : ((S/64 : Nat) : Real)*M0 ≤
      ∑ r ∈ Finset.range R,radialLoss S r :=
    radial_sum_lower_462 R S hsN hR
  have hfirst := inv_sum_lower_508 rho R S hsN hR hrho
  have hsecond := invSq_sum_lower_508 rho R S hsN hR hrho
  have hradsum : (1/64-1/7470000 : Real)*S*M0 ≤
      ∑ r ∈ Finset.range R,radialLoss S r := by
    apply (mul_le_mul_of_nonneg_right h64 (by dsimp [M0]; norm_num)).trans
    exact hrad
  have h64a : E ≤ ((S/64 : Nat) : Real)*(64/(S : Real)) := by
    have hm := mul_le_mul_of_nonneg_right h64
      (by positivity : 0 ≤ 64/(S : Real))
    change ((1/64-1/7470000 : Real)*(S : Real))*(64/(S : Real)) ≤
      ((S/64 : Nat) : Real)*(64/(S : Real)) at hm
    have he : ((1/64-1/7470000 : Real)*(S : Real))*(64/(S : Real))=E := by
      dsimp [E]
      field_simp [hs.ne'] <;> ring
    rw [he] at hm
    exact hm
  have hfirstsum : E*M1 ≤ ∑ r ∈ Finset.range R,invActive rho S r :=
    (mul_le_mul_of_nonneg_right h64a (by dsimp [M1]; norm_num)).trans hfirst
  have h64b : E/(S : Real) ≤ ((S/64 : Nat) : Real)*(64/(S : Real)^2) := by
    have hm := div_le_div_of_nonneg_right h64a hs.le
    have he : ((S/64 : Nat) : Real)*(64/(S : Real))/(S : Real) =
        ((S/64 : Nat) : Real)*(64/(S : Real)^2) := by
      field_simp [hs.ne'] <;> ring <;> simp
    rw [he] at hm
    exact hm
  have hsecondsum : E/(S : Real)*M2 ≤ ∑ r ∈ Finset.range R,invSqActive rho S r :=
    (mul_le_mul_of_nonneg_right h64b (by dsimp [M2]; norm_num)).trans hsecond
  have h0 : c0*(S : Real)^2 ≤ ((S : Real)-1)*
      (∑ r ∈ Finset.range R,radialLoss S r) := by
    have hm := mul_le_mul ha hradsum
      (mul_nonneg (mul_nonneg (by norm_num : (0 : Real) ≤ 1/64-1/7470000)
        hs.le) (by dsimp [M0]; norm_num))
      (by linarith : 0 ≤ (S : Real)-1)
    convert hm using 1 <;> dsimp [c0] <;> ring
  have hlin : A*S*(B*S) ≤ factLinear S := by
    unfold factLinear
    exact mul_le_mul ha hb (by dsimp [B]; positivity) (by linarith)
  have h1 : c1*(S : Real)^2 ≤ factLinear S*
      (∑ r ∈ Finset.range R,invActive rho S r) := by
    have hm := mul_le_mul hlin hfirstsum
      (by dsimp [E,M1]; positivity)
      (by unfold factLinear; apply mul_nonneg <;> linarith)
    convert hm using 1 <;> dsimp [c1] <;> ring
  have hquad : (A*S*(B*S))*(C*S)/6 ≤ factQuadratic S := by
    unfold factQuadratic
    exact div_le_div_of_nonneg_right
      (mul_le_mul hlin hc (by dsimp [C]; positivity)
        (by unfold factLinear; apply mul_nonneg <;> linarith)) (by norm_num)
  have h2 : c2*(S : Real)^2 ≤ factQuadratic S*
      (∑ r ∈ Finset.range R,invSqActive rho S r) := by
    have hqnonneg : 0 ≤ factQuadratic S := by
      unfold factQuadratic factLinear
      exact div_nonneg
        (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
        (by norm_num)
    have hm := mul_le_mul hquad hsecondsum
      (by dsimp [E,M2]; positivity) hqnonneg
    calc
      _ = (A*S*(B*S))*(C*S)/6*(E/(S : Real)*M2) := by
        dsimp [c2]
        field_simp [hs.ne'] <;> ring <;> simp
      _ ≤ _ := hm
  have hR2 : (R : Real)^2 ≤ (28000004/1000000 : Real)^2*(S : Real)^2 := by
    have hh := pow_le_pow_left₀ hr.le hK 2
    simpa only [mul_pow] using hh
  have hcoef : (2434/100000 : Real)*(28000004/1000000)^2 ≤ c0+c1+c2 := by
    norm_num [c0,c1,c2,A,B,C,E,M0,M1,M2]
  have hmul := mul_le_mul_of_nonneg_right hcoef (sq_nonneg (S : Real))
  have hmulR := mul_le_mul_of_nonneg_left hR2
    (by norm_num : (0 : Real) ≤ 2434/100000)
  apply (le_div_iff₀ (sq_pos_of_pos hr)).2
  calc
    (2434/100000 : Real)*(R : Real)^2 ≤
        (2434/100000 : Real)*((28000004/1000000 : Real)^2*(S : Real)^2) := hmulR
    _ = ((2434/100000 : Real)*(28000004/1000000 : Real)^2)*(S : Real)^2 := by ring
    _ ≤ (c0+c1+c2)*(S : Real)^2 := hmul
    _ = c0*(S : Real)^2+c1*(S : Real)^2+c2*(S : Real)^2 := by ring
    _ ≤ _ := add_le_add (add_le_add h0 h1) h2

end
end TenthDiscriminant.Phase508

namespace TenthDiscriminant.Phase515
noncomputable section
open scoped Classical ComplexConjugate BigOperators
open TenthDiscriminant FirstCertificate Phase408 Phase323 Phase259 Phase331

theorem original_source_lower_523 (D rho R S : Nat)
    [Fact ((D : Int)%4=3)] (hsq : Squarefree D)
    (hc : NumberField.classNumber (QuadraticField (((D : Int)+1)/4))=1)
    (hD : 0 < D) (hRcut : (R : Int) < ((D : Int)+1)/4)
    (hRbig : 218000000 ≤ R) (hSbig : 7785000 ≤ S)
    (h28 : 28*S ≤ R) (hK : (R : Real) ≤ (28000004/1000000 : Real)*S)
    (hlog : 2 ≤ Real.log R)
    (hC : 0 < (ellipsePairs D rho).card)
    (hcap : R*S ≤ (ellipsePairs D rho).card*S)
    (hCS : 2*(ellipsePairs D rho).card ≤ 116*S)
    (hdet : 0 < (integerRectangularTraceGram (ellipsePairs D rho) D S R S).det) :
    (999997/1000000 : Real)*Real.log R-
      (329107/100000+(134281/3000000)*(28000004/1000000))+
      9189/100000+22793/100000+Real.log 2/4+
      1681/100000+1239/100000+8370/1000000 ≤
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
end TenthDiscriminant.Phase515

namespace TenthDiscriminant.Phase515
noncomputable section
open scoped Classical ComplexConjugate BigOperators
open Polynomial

theorem relative_square_523 (rho S b r s : ℕ) (hp : 0 < rho)
    (hS : 7470000 ≤ S) (hs : 3*rho ≤ S) (hr : S-1+s ≤ r) :
    (envelope rho S b r s)^2 ≤
      Phase484.rowSquareBound rho S r s * ((2*sharpFactor b/(2*Phase484.radialBase S r))^(2*s) * (75*(S:ℝ))^2) := by
  have hb := Phase484.radialBase_pos S r
  have hc : 0 ≤ sharpFactor b := by
    unfold sharpFactor Phase498.sectionConstant
    positivity
  have hd := Phase484.derivative_square_le_515_523 rho S r (S-1) hp hS (by omega) (by omega) (by omega)
  have hw : sharpFactor b ^ (2*s) ≤
      (Phase484.radialBase S r * (2*sharpFactor b/(2*Phase484.radialBase S r)))^(2*s) := by
    apply pow_le_pow_left₀ hc
    apply le_of_eq
    field_simp
    <;> ring
  have he : envelope rho S b r s ^ 2 =
      sharpFactor b ^ (2*s) * ((r.descFactorial (S-1) : ℝ)^2 *
        (rho : ℝ)^(2*(r+s-(S-1)))) * (75*(S:ℝ))^2 := by
    have e : r-(S-1)-s+2*s = r+s-(S-1) := by omega
    unfold envelope
    rw [e]
    simp only [mul_pow, ← pow_mul, Nat.mul_comm s 2, Nat.mul_comm (r+s-(S-1)) 2]
    ring
  rw [he, Phase434.factorial_term_identity rho r s (S-1) hp (by omega)]
  calc
    _ ≤ (Phase484.radialBase S r * (2*sharpFactor b/(2*Phase484.radialBase S r)))^(2*s) *
        ((rho:ℝ)^(2*(r+s)) * Phase484.cappedFactor rho S r) * (75*(S:ℝ))^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact mul_le_mul hw (mul_le_mul_of_nonneg_left hd (by positivity))
        (by positivity) (le_trans (by positivity) hw)
    _ = _ := by
      unfold Phase484.rowSquareBound
      rw [mul_pow (Phase484.radialBase S r)]
      ring

theorem compare_sections_523 (R S rho : ℕ) (Q : Finset (ℤ × ℤ))
    (hS : 7470000 ≤ S) (hrho : 1000 ≤ rho)
    (hs : 3*rho ≤ S) (hcard : 2*(R-1)+(S-1) < Q.card) :
      ∑ i : Fin (R*S), Real.log (2*(Q.card : ℝ)*S*
        (if enabled S (i.val/S) (i.val%S) then (envelope rho S (pick S (i.val%S) (bandNo S (i.val/S) (i.val%S))) (i.val/S) (i.val%S))^2
         else Phase484.rowSquareBound rho S (i.val/S) (i.val%S))) ≤
      ∑ i : Fin (R*S), Real.log (2*(Q.card : ℝ)*S*
        Phase484.rowSquareBound rho S (i.val/S) (i.val%S) *
        (if enabled S (i.val/S) (i.val%S)
         then (2*sharpFactor (pick S (i.val%S) (bandNo S (i.val/S) (i.val%S)))/(2*Phase484.radialBase S (i.val/S)))^(2*(i.val%S)) * (75*(S:ℝ))^2
         else 1)) := by
  apply Finset.sum_le_sum
  intro i _
  by_cases h : enabled S (i.val/S) (i.val%S)
  · rw [if_pos h, if_pos h, mul_assoc (2*(Q.card : ℝ)*S)]
    have hv := valid_band _ _ _ (by omega) h
    have hc : 0 < Q.card := by omega
    have hb : 0 < bandNo S (i.val/S) (i.val%S) := h.1
    have hf : 0 < (i.val/S).descFactorial (S-1) := by
      exact Nat.pos_of_ne_zero (mt Nat.descFactorial_eq_zero_iff_lt.mp (by omega))
    have hp : 0 < rho := by omega
    apply Real.log_le_log
    · have hm := lt_of_lt_of_le hb (scales S _ rho _ (Nat.mod_lt i.val (by omega : 0 < S)) hs).1
      unfold envelope sharpFactor Phase498.sectionConstant
      positivity
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact relative_square_523 rho S _ _ _ hp hS hs (by omega)
  · rw [if_neg h, if_neg h, mul_one]

end
end TenthDiscriminant.Phase515

namespace TenthDiscriminant.Phase515
noncomputable section
open scoped Classical ComplexConjugate BigOperators
open Phase408 FirstCertificate Phase435 Phase436 Phase484 Phase499 Phase500 Phase498 Finset

theorem slice_lower_523 (S b : ℕ) (hS : 7470000 ≤ S) (hb : 0 < b) :
    sliceValue b * (S:ℝ)^2 ≤ ∑ s ∈ range S, 2*rate S s b*s := by
  have hs : (7470000:ℝ) ≤ S := by exact_mod_cast hS
  have lower (k : ℕ) (a : ℝ) (ha : 0 ≤ a) (hk : a*S ≤ (k:ℝ)-1) :
      (a*S)^2 ≤ 2*(∑ i ∈ range k, (i:ℝ)) := by
    rw [sum_linear_real]
    nlinarith only [mul_le_mul (show a*S ≤ (k:ℝ) by linarith) hk (by positivity) (Nat.cast_nonneg k)]
  have he (s : ℕ) : 2*rate S s b*s = (entryGain b+radialGain b:ℝ)*(2*s) +
      ∑ j ∈ range (2*b), if s < b*S/(b+j+1) then stepGain (b+j+1)*(2*s) else 0 := by
    unfold rate
    rw [mul_add, add_mul, mul_sum, sum_mul]
    congr 1
    · ring
    · apply sum_congr rfl
      intro j _
      split <;> ring
  simp_rw [he]
  unfold sliceValue
  rw [add_mul, sum_mul, sum_add_distrib, ← mul_sum, ← mul_sum, sum_comm]
  apply add_le_add
  · rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (lower S _ (by norm_num) (by linarith)) (by unfold entryGain radialGain; positivity)
  apply sum_le_sum
  intro j hj
  let k := b+j+1
  have hj' := mem_range.mp hj
  have hk : 0 < k := by unfold k; omega
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hk3 : (k:ℝ) ≤ 3*b := by exact_mod_cast (show k ≤ 3*b by unfold k; omega)
  have hdiv : b*S/k ≤ S := by
    have h := Nat.div_mul_le_self (b*S) k
    have h' := Nat.mul_le_mul_right S (show b ≤ k by unfold k; omega)
    rw [mul_comm k S] at h'
    exact (Nat.le_of_mul_le_mul_right (h.trans h') hk)
  have hfloor : b*S ≤ (b*S/k+1)*k := by
    exact ((Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self _)).le
  have hf : (b:ℝ)*S ≤ (((b*S/k:ℕ):ℝ)+1)*k := by exact_mod_cast hfloor
  have ha : 0 ≤ (b:ℝ)/k-1/1000000 := sub_nonneg.mpr ((le_div_iff₀ hk').mpr (by linarith))
  have hl : ((b:ℝ)/k-1/1000000)*S ≤ ((b*S/k:ℕ):ℝ)-1 := by
    rw [sub_mul, div_mul_eq_mul_div, sub_le_iff_le_add, div_le_iff₀ hk']
    nlinarith only [hf, mul_le_mul_of_nonneg_left hs hk'.le, hk']
  have hp : 0 ≤ stepGain k := by unfold stepGain; positivity
  change stepGain k * ((b:ℝ)/k-1/1000000)^2 * (S:ℝ)^2 ≤
    ∑ s ∈ range S, if s < b*S/k then stepGain k*(2*s) else 0
  rw [mul_assoc, ← mul_pow]
  refine (mul_le_mul_of_nonneg_left (lower _ _ ha hl) hp).trans ?_
  rw [mul_sum, mul_sum]
  rw [← sum_subset (range_mono hdiv)
    (show ∀ i ∈ range S, i ∉ range (b*S/k) →
      (if i < b*S/k then stepGain k*(2*(i:ℝ)) else 0) = 0 by
      intro i _ hn
      exact if_neg (by simpa using hn))]
  apply sum_le_sum
  intro i hi
  rw [if_pos (mem_range.mp hi)]


theorem bonus_lower_523 (R S : ℕ) (hS : 7470000 ≤ S) (hR : 28*S ≤ R)
    (hK : (R:ℝ) ≤ (28000004/1000000:ℝ)*S) :
    (35170/1000000:ℝ)*comparisonScale R S ≤
      ∑ i : Fin (R*S), bonus S (i.val/S) (i.val%S) := by
  rw [rectangular_row_sum R S (fun r s => bonus S r s), Finset.sum_comm]
  have he : (∑ s ∈ range S, ∑ r ∈ range R, bonus S r s) =
      ∑ s ∈ range S, (2*(S:ℝ))*(∑ j ∈ range 12, 2*rate S s (j+1)*s) := by
    apply sum_congr rfl
    intro i hi
    exact bonus_slice R S i (by omega) hR (mem_range.mp hi)
  rw [he, ← mul_sum, sum_comm]
  have ht := sum_le_sum (s := range 12) (fun j _ => slice_lower_523 S (j+1) hS (by omega))
  rw [← sum_mul] at ht
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg R) hK 2
  rw [mul_pow] at hsq
  have hh : (35170/1000000:ℝ)*(R:ℝ)^2 ≤ 2*∑ j ∈ range 12, ∑ s ∈ range S, 2*rate S s (j+1)*s := by
    linarith only [hsq,ht,mul_le_mul_of_nonneg_right finite_gain (sq_nonneg (S:ℝ))]
  unfold comparisonScale
  nlinarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) S)]

theorem terminal_lower_523 (R S : ℕ) (hS : 7470000 ≤ S) (hR : 28*S ≤ R)
    (hK : (R:ℝ) ≤ (28000004/1000000:ℝ)*S) :
    (1480/1000000:ℝ)*comparisonScale R S ≤
      ∑ i : Fin (R*S), terminal S (i.val/S) (i.val%S) := by
  rw [rectangular_row_sum R S (fun r s => terminal S r s), sum_comm]
  refine le_trans ?_ (sum_le_sum (fun i hi => terminal_slice R S i hR (mem_range.mp hi)))
  have he (n : ℕ) : (∑ i ∈ range n, (35/10:ℝ)*(2*(i:ℝ))*((S:ℝ)-i)) =
      (35/10:ℝ)*((S:ℝ)*n*(n-1)-(n:ℝ)*(n-1)*(2*n-1)/3) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih]
      push_cast
      ring
  rw [he]
  have hs : (7470000:ℝ) ≤ S := by exact_mod_cast hS
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg R) hK 2
  have h2 : (7470000:ℝ)^2 ≤ (S:ℝ)^2 := pow_le_pow_left₀ (by norm_num) hs 2
  unfold comparisonScale
  nlinarith only [mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg (α := ℝ) S),
    mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) S),Nat.cast_nonneg (α := ℝ) S]

theorem normalized_of_corrected_sum_523 (Q : Finset (Int × Int)) (R S rho : Nat) (n : Real)
    (hS : 7470000 ≤ S) (hR : 28*S ≤ R)
    (hK : (R : Real) ≤ (28000004/1000000 : Real)*S)
    (hrho : 1000 ≤ rho) (hrhoS : 64*rho ≤ 17*S) (hrhoR : rho < R)
    (hcard : 2*(R-1)+(S-1) < Q.card) (hnpos : 0 < n)
    (hn : (Q.card : Real) ≤ n)
    (X : ℝ) (hu : X ≤
      ∑ i : Fin (R*S), Real.log (2*(Q.card : ℝ)*S*
        Phase484.rowSquareBound rho S (i.val/S) (i.val%S) *
        (if enabled S (i.val/S) (i.val%S)
         then (2*sharpFactor (pick S (i.val%S) (bandNo S (i.val/S) (i.val%S)))/(2*Phase484.radialBase S (i.val/S)))^(2*(i.val%S)) * (75*(S:ℝ))^2
         else 1))) :
    X/
      comparisonScale R S ≤ enderUpperB R S S rho n/comparisonScale R S-124820/1000000 := by
  have hSn : 0 < S := by omega
  have hRn : 0 < R := by omega
  have hs : (0 : Real) < S := by exact_mod_cast hSn
  have hr : (0 : Real) < R := by exact_mod_cast hRn
  have hscale := comparisonScale_pos R S hRn hSn
  have hc : 0 < Q.card := by omega
  -- Squaring the jet bound adds twice log (75 S) to an active row.
  -- Charging it to every row gives a simpler uniform upper estimate.
  have hfee : 2*Real.log (75*(S:ℝ)) ≤ (S:ℝ)/5000 := by
    have hmin : (7470000:ℝ) ≤ S := by exact_mod_cast hS
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 75*(S:ℝ)/2^20 by positivity)
    rw [Real.log_div (by positivity) (by positivity),Real.log_pow] at h
    push_cast at h
    linarith only [h,hmin,log_two_sharp.2]
  -- After normalization the entire charge costs at most 13 millionths.
  have hcost : (∑ _i : Fin (R*S), (S:ℝ)/5000) ≤ (13/1000000:ℝ)*comparisonScale R S := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]
    have h28 : 28*(S:ℝ) ≤ R := by exact_mod_cast hR
    unfold comparisonScale
    nlinarith only [mul_le_mul_of_nonneg_right h28 (show 0 ≤ (R:ℝ)*S by positivity),
      show 0 ≤ (R:ℝ)^2*S by positivity]
  have hcomp : X ≤
      (∑ i : Fin (R*S), Real.log (2*n*S*rowSquareBound rho S (i.val/S) (i.val%S))) +
      (∑ _i : Fin (R*S), (S:ℝ)/5000) -
      ∑ i : Fin (R*S), (credit S (i.val/S) (i.val%S) + bonus S (i.val/S) (i.val%S) + terminal S (i.val/S) (i.val%S)) := by
    rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    refine hu.trans (Finset.sum_le_sum ?_)
    intro i _
    have hb := rowSquareBound_pos rho S (i.val/S) (i.val%S) (by omega) (by omega)
    have hpos : 0 < 2*(Q.card:ℝ)*S*rowSquareBound rho S (i.val/S) (i.val%S) := by
      positivity
    have hm : Real.log (2*(Q.card:ℝ)*S*rowSquareBound rho S (i.val/S) (i.val%S)) ≤
        Real.log (2*n*S*rowSquareBound rho S (i.val/S) (i.val%S)) := by
      apply Real.log_le_log hpos
      gcongr
    have hdeg : (i.val%S) < S := Nat.mod_lt i.val hSn
    have hrb := Phase484.radialBase_pos S (i.val/S)
    have hposb : 0 < 2*radialBase S (i.val/S) := by positivity
    unfold credit bonus terminal
    by_cases h : enabled S (i.val/S) (i.val%S)
    · have hp := h.1
      have hmpos := lt_of_lt_of_le hp (scales S _ 0 _ hdeg (by omega)).1
      have hx : 0 < 2*sharpFactor (pick S (i.val%S) (bandNo S (i.val/S) (i.val%S))) := by
        unfold sharpFactor Phase498.sectionConstant
        positivity
      have hfac : 0 < 75*(S:ℝ) := by positivity
      rw [if_pos h, Real.log_mul hpos.ne' (mul_ne_zero (pow_ne_zero _ (div_pos hx hposb).ne')
        (pow_ne_zero _ hfac.ne')), Real.log_mul (pow_ne_zero _ (div_pos hx hposb).ne')
        (pow_ne_zero _ hfac.ne'), Real.log_pow, Real.log_pow, Real.log_div hx.ne' hposb.ne']
      push_cast
      by_cases ht : 13 ≤ indexOfRow S (i.val/S) (i.val%S)
      · have hn : ¬ selected S (i.val/S) (i.val%S) := fun hh => by have := hh.2; omega
        have he : bandNo S (i.val/S) (i.val%S) = 12 := min_eq_left (by omega)
        simp only [if_neg hn, if_pos ht, he]
        have hl := terminal_loss S (i.val%S) hdeg
        have hz := radial_nonneg S (i.val/S)
        linarith only [hm,hfee,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) (i.val%S)),
          mul_nonneg (Nat.cast_nonneg (α := ℝ) (i.val%S)) hz]
      · have he : bandNo S (i.val/S) (i.val%S) = indexOfRow S (i.val/S) (i.val%S) := min_eq_right (by omega)
        rw [he] at hp
        have ha : selected S (i.val/S) (i.val%S) := ⟨hp,by omega⟩
        simp only [if_pos ha, if_neg ht, he]
        have hl := shift_loss S (i.val%S) (indexOfRow S (i.val/S) (i.val%S)) hdeg hp ha.2
        have hz := radial_gain S (i.val/S) (i.val%S) hdeg
        linarith only [hm,hfee,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) (i.val%S)),
          mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (α := ℝ) (i.val%S))]
    · have hz : indexOfRow S (i.val/S) (i.val%S) = 0 := by unfold enabled bandNo at h; omega
      have hn : ¬ selected S (i.val/S) (i.val%S) := fun hh => by have := hh.1; omega
      have ht : ¬ 13 ≤ indexOfRow S (i.val/S) (i.val%S) := by omega
      simp only [if_neg h, if_neg hn, if_neg ht, mul_one, add_zero, add_zero, sub_zero]
      exact hm.trans (le_add_of_nonneg_right (by positivity))
  rw [rectangular_row_sum R S (fun r s => Real.log (2*n*S*rowSquareBound rho S r s))] at hcomp
  simp only [Finset.sum_add_distrib] at hcomp
  have tail := terminal_lower_523 R S hS hR hK
  have extra := bonus_lower_523 R S hS hR hK
  have gain := gain_lower_515_523 R S hS hR hK
  have hrow :
    (∑ r ∈ Finset.range R, ∑ s ∈ Finset.range S,
      Real.log (2*n*S*rowSquareBound rho S r s)) ≤
      (∑ r ∈ Finset.range R, ∑ s ∈ Finset.range S,
      (SharpRadialDetBound.rowLog S rho n r s - (2*s : Nat)*Phase484.radialLoss S r -
        factLinear S*invActive rho S r-factQuadratic S*invSqActive rho S r)) := by
    apply Finset.sum_le_sum
    intro r _
    apply Finset.sum_le_sum
    intro s _
    exact Phase508.factorial_row rho S r s n (by omega) (by omega) hnpos hrho
  have hinner (r : Nat) :
    (∑ s ∈ Finset.range S, (2*s : Nat)*Phase484.radialLoss S r) =
      (S : Real)*((S : Real)-1)*Phase484.radialLoss S r := by
    push_cast
    rw [← Finset.sum_mul,← Finset.mul_sum,sum_linear_real]
    ring
  have hsum :
      (∑ r ∈ Finset.range R, ∑ s ∈ Finset.range S,
        (SharpRadialDetBound.rowLog S rho n r s - (2*s : Nat)*Phase484.radialLoss S r -
          factLinear S*invActive rho S r-factQuadratic S*invSqActive rho S r)) =
      (∑ r ∈ Finset.range R, ∑ s ∈ Finset.range S,SharpRadialDetBound.rowLog S rho n r s) -
      (S : Real)*(((S : Real)-1)*(∑ r ∈ Finset.range R,Phase484.radialLoss S r) +
       factLinear S*(∑ r ∈ Finset.range R,invActive rho S r) +
       factQuadratic S*(∑ r ∈ Finset.range R,invSqActive rho S r)) := by
    simp only [Finset.sum_sub_distrib,hinner,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    have e0 : (∑ r ∈ Finset.range R, (S : Real)*((S : Real)-1)*Phase484.radialLoss S r) =
        (S : Real)*((S : Real)-1)*(∑ r ∈ Finset.range R,Phase484.radialLoss S r) := by
      rw [Finset.mul_sum]
    have e1 : (∑ r ∈ Finset.range R, (S : Real)*(factLinear S*invActive rho S r)) =
        (S : Real)*factLinear S*(∑ r ∈ Finset.range R,invActive rho S r) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      ring
    have e2 : (∑ r ∈ Finset.range R, (S : Real)*(factQuadratic S*invSqActive rho S r)) =
        (S : Real)*factQuadratic S*(∑ r ∈ Finset.range R,invSqActive rho S r) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      ring
    rw [e0,e1,e2]
    ring
  rw [hsum] at hrow
  have hbase := SharpRadialDetBound.baseline_sum R S rho n (by omega) hrhoR
  have hpen := Phase508.combined_penalty_515_523 rho R S hS hR hK hrhoS
  have hp := (le_div_iff₀ (sq_pos_of_pos hr)).1 hpen
  have hscaled := mul_le_mul_of_nonneg_left hp hs.le
  have hpen' : (2434/100000 : Real)*comparisonScale R S ≤
      (S : Real)*(((S : Real)-1)*(∑ r ∈ Finset.range R,Phase484.radialLoss S r) +
       factLinear S*(∑ r ∈ Finset.range R,invActive rho S r) +
       factQuadratic S*(∑ r ∈ Finset.range R,invSqActive rho S r)) := by
    unfold comparisonScale
    nlinarith only [hscaled]
  have hlog : X ≤
      enderUpperB R S S rho n-(124820/1000000 : Real)*comparisonScale R S := by
    unfold comparisonScale at hpen' gain extra tail hcost ⊢
    linarith only [hcomp,hcost,extra,tail,gain,hrow,hbase,hpen']
  have hh := div_le_div_of_nonneg_right hlog hscale.le
  rw [sub_div,mul_div_assoc,div_self hscale.ne',mul_one] at hh
  exact hh

end
end TenthDiscriminant.Phase515

namespace TenthDiscriminant.Phase521
noncomputable section
open scoped Classical ComplexConjugate BigOperators
open Matrix Finset Phase515 Polynomial

theorem scale_floor_523 (S s rho b : ℕ) (hS : 7470000 ≤ S) (hs : s < S)
    (hr : 64*rho ≤ 17*S) (hb : 3 ≤ b) :
    7*rho ≤ pick S s b * auxSize S s + 1 := by
  have ht : 0 < auxSize S s := by unfold auxSize; omega
  have hu : auxSize S s ≤ S := by unfold auxSize; omega
  have hl : S ≤ 3 * auxSize S s + 2 := by unfold auxSize; omega
  have hmul := Nat.mul_le_mul_right S hb
  have rem := Nat.mod_lt (b*S) ht
  have he := Nat.mod_add_div (b*S) (auxSize S s)
  rw [mul_comm (auxSize S s)] at he
  unfold pick
  rcases le_total (3*b) (b*S / auxSize S s) with h|h
  · rw [min_eq_left h]
    have := Nat.mul_le_mul_right (auxSize S s) (show 9 ≤ 3*b by omega)
    omega
  · rw [min_eq_right h]
    omega

/-- The Phase 515 transformed polynomial, evaluated with the same frozen conjugate. -/
theorem graded_jet_523 (S r s rho k j : ℕ) (hS : 7470000 ≤ S) (hs : s < S)
    (hr : 64*rho ≤ 17*S) (hbig : 1000 ≤ rho) (high : 8*S ≤ r)
    (hj : j < S) (z : ℂ) (hz : ‖z‖ ≤ (rho : ℝ)) :
    let b := pick S s (bandNo S r s)
    ‖((derivative^[j]) (Phase514.row (Phase514.coeff b s rho) (S-1) r s (conj z))).eval z‖ /
      7^(k-(S-1-j)) ≤ envelope rho S b r s / 7^k := by
  let B := bandNo S r s
  let b := pick S s B
  let a := auxSize S s
  let h := S-1-j
  have hB : 3 ≤ B := by
    unfold B bandNo Phase499.indexOfRow
    exact le_min (by decide) ((Nat.le_div_iff_mul_le (by omega : 0 < 2*S)).mpr (by omega))
  have hU : B ≤ 12 := min_le_left _ _
  have v := valid_band S r s (by omega) (show enabled S r s from ⟨by change 0 < B; omega,hU⟩)
  obtain ⟨hb,hu,hd,_,hf⟩ := scales S s rho B hs (by omega)
  change B ≤ b at hb
  change b ≤ 3*B at hu
  change b*a ≤ B*S at hf
  change S-1+s+2*(B*S) ≤ r at v
  have hdsc := shifted_descent b a (S-1) r s rho S hs (by omega) hbig
    (by omega) hd (by omega) z hz h (by unfold h; omega)
  rw [show S-1-h = j by unfold h; omega] at hdsc
  have floor' : 7*rho ≤ b*a+1 := scale_floor_523 S s rho B hS hs hr hB
  have pow : (7*‖z‖)^h ≤ (((b*a+1).ascFactorial h : ℕ) : ℝ) := by
    have hc : 7*‖z‖ ≤ ((b*a+1 : ℕ) : ℝ) :=
      (mul_le_mul_of_nonneg_left hz (by norm_num : (0:ℝ) ≤ 7)).trans (by exact_mod_cast floor')
    exact (pow_le_pow_left₀ (by positivity) hc h).trans (by
      exact_mod_cast (Phase498.power_le_rising (b*a) h))
  have hp : (0:ℝ) < (((b*a+1).ascFactorial h : ℕ) : ℝ) := by
    exact_mod_cast Nat.ascFactorial_pos (b*a) h
  have en : 0 ≤ envelope rho S b r s := by
    unfold envelope sharpFactor Phase498.sectionConstant
    positivity
  have ratio : envelope rho S b r s * ‖z‖^h / (((b*a+1).ascFactorial h : ℕ) : ℝ)
      ≤ envelope rho S b r s / 7^h := by
    apply (div_le_div_iff₀ hp (by positivity)).mpr
    rw [mul_pow] at pow
    apply le_trans _ (mul_le_mul_of_nonneg_left pow en)
    exact le_of_eq (by ring)
  have base := hdsc.trans ratio
  apply (div_le_div_of_nonneg_right base (by positivity : (0:ℝ) ≤ 7^(k-h))).trans
  rw [show envelope rho S b r s / 7^h / 7^(k-h) =
    envelope rho S b r s / (7^h * 7^(k-h)) by ring]
  rw [← pow_add]
  exact div_le_div_of_nonneg_left en (by positivity)
    (pow_le_pow_right₀ (by norm_num) (show k ≤ h + (k-h) by omega))

/-- Compare the exponent saved on high rows to the cost of the real columns. -/
theorem budget_523 (S k N M : ℕ) (hs : 7470000 ≤ S) (hk : k = S/6)
    (rowsHigh : 20*S^2 ≤ N) (points : M ≤ 58*S) :
    17*S^3 + 10*M*k*(k+1) ≤ 10*N*k := by
  have a : 6*k ≤ S := by omega
  have b : S ≤ 6*k+5 := by omega
  have e : 103*S + 580*(k+1) ≤ 200*S := by omega
  have g : 102 * S ≤ 103 * (6*k) := by omega
  have l := Nat.mul_le_mul_right (S^2) g
  have u := Nat.mul_le_mul_right (S*k) e
  have v := Nat.mul_le_mul_right k rowsHigh
  have w := Nat.mul_le_mul_right (k*(k+1)) points
  nlinarith only [l,u,v,w]

end
end TenthDiscriminant.Phase521

namespace TenthDiscriminant.Phase522
noncomputable section
open scoped Classical ComplexConjugate BigOperators
open Matrix Finset Phase515 Phase521 Polynomial
open Phase499 (jet)

private theorem eval_mono499 (r s j : Nat) (z : Complex) :
    ((derivative^[j]) (X^r*C (conj z)^s)).eval z = derivativeRow r s j z := by
  rw [← map_pow,mul_comm,iterate_derivative_C_mul,iterate_derivative_X_pow_eq_C_mul]
  simp only [eval_mul,eval_C,eval_pow,eval_X]
  by_cases hj : j ≤ r
  · simp [derivativeRow,hj]
    push_cast
    ring
  · have hz : (r.descFactorial j : Complex)=0 := by
      rw [Nat.descFactorial_of_lt (by omega)]
      norm_num
    simp [derivativeRow,hj,hz]


theorem assembly_with_budget (R S rho : ℕ) (Q : Finset (ℤ × ℤ)) (D : ℕ) (hD : 0 < D)
    (hR : 28*S ≤ R) (hS : 7470000 ≤ S) (hrho : 1000 ≤ rho)
    (hrat : 64*rho ≤ 17*S) (hcard : 2*(R-1)+(S-1) < Q.card)
    (hbound : ∀ q ∈ Q, ‖pairEval D q‖ ≤ rho) (k : ℕ) (hk : k ≤ S)
    (gain : ℝ) (hb : gain*S^3 + Q.card*(k:ℝ)*((k:ℝ)+1) ≤ (((R-8*S)*S:ℕ):ℝ)* (k:ℝ)) :
    Real.log ((integerRectangularTraceGram Q D S R S).det : ℝ) +
      gain*S^3*Real.log 49 ≤
      ∑ i : Fin (R*S), Real.log (2*(Q.card : ℝ)*S*
        (if enabled S (i.val/S) (i.val%S) then (envelope rho S (pick S (i.val%S) (bandNo S (i.val/S) (i.val%S))) (i.val/S) (i.val%S))^2
         else Phase484.rowSquareBound rho S (i.val/S) (i.val%S))) := by
  let active := fun i : Fin (R*S) => enabled S (i.val/S) (i.val%S)
  have hv (i : Fin (R*S)) (h : active i) := valid_band S _ _ (by omega) h
  have valid (i : Fin (R*S)) (h : active i) : S-1+i.val%S ≤ i.val/S := by
    have := hv i h
    omega
  have hs : 3*rho ≤ S := by omega
  let P := Q.image (pairEval D)
  let A := mixed R S rho active
  let H := A * rectangularTraceGram P S R S * A.transpose
  have hc : P.card = Q.card := Finset.card_image_of_injective _
    (show Function.Injective (pairEval D) from latticePoint_injective D hD)
  have hP : ∀ z ∈ P, ‖z‖ ≤ (rho : ℝ) := by
    intro z hz
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz
    exact hbound q hq
  have ha : A.det = 1 := mixed_det R S rho active valid
  have hu : IsUnit A := (Matrix.isUnit_iff_isUnit_det _).mpr (ha.symm ▸ isUnit_one)
  have hp : H.PosDef := by
    have hg := rectangularTraceGram_posDef_of_point_count P S R S (by omega) (by omega)
      le_rfl (hc.symm ▸ hcard)
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hg.mul_mul_conjTranspose_same (Matrix.vecMul_injective_iff_isUnit.mpr hu)
  have hd (i : Fin (R*S)) : 0 < H i i := real_posDef_diagonal_pos _ H hp i
  have he : H.det = ((integerRectangularTraceGram Q D S R S).det : ℝ) := by
    dsimp only [H,P]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, ha, one_mul, mul_one,
      ← integerRectangularTraceGram_cast Q D S R S hD]
    exact ((Int.castRingHom ℝ).map_det _).symm
  let B := fun i : Fin (R*S) => 2*(Q.card : ℝ)*S*
    (if active i then (envelope rho S (pick S (i.val%S) (bandNo S (i.val/S) (i.val%S))) (i.val/S) (i.val%S))^2
     else Phase484.rowSquareBound rho S (i.val/S) (i.val%S))
  have old (i : Fin (R*S)) : H i i ≤ B i := by
    unfold B
    by_cases hi : active i
    · rw [if_pos hi]
      have h := active_diagonal R S rho active valid P hP (by omega) hs i hi
        _ hi.1 hi.2 rfl hrho (hv i hi)
      rw [hc] at h
      exact h
    · rw [if_neg hi]
      exact (inactive_diagonal R S rho active Q D hD i hi).trans_le
        (Phase484.actual_diagonal_515_523 Q D R S rho hrho hS (by omega) hbound i)
  let w := fun c : (Fin S × P) × Bool => weight S k c.1.1
  let g := fun i : Fin (R*S) => if 8*S ≤ i.val/S then k else 0
  have scaled (i : Fin (R*S)) :
      (∑ c, (features P A i c / 7^w c)^2) ≤ B i / 49^g i := by
    unfold w g
    rw [scaled_square]
    by_cases high : 8*S ≤ i.val/S
    · have hi : active i := by
        unfold active enabled bandNo Phase499.indexOfRow
        exact ⟨lt_min (by decide) (Nat.div_pos (by have := Nat.mod_lt i.val (by omega : 0 < S); omega) (by omega)), min_le_left _ _⟩
      unfold B
      rw [if_pos high, if_pos hi]
      let E := envelope rho S (pick S (i.val%S) (bandNo S (i.val/S) (i.val%S))) (i.val/S) (i.val%S)
      calc
        _ ≤ 2 * ∑ _c : Fin S × P, (E / 7^k)^2 := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply sum_le_sum
          intro c _
          apply pow_le_pow_left₀ (by positivity)
          have h := graded_jet_523 S (i.val/S) (i.val%S) rho k c.1 hS
            (Nat.mod_lt i.val (by omega)) hrat hrho high c.1.isLt c.2 (hP _ c.2.property)
          dsimp only at h
          rw [← Phase514.jet_action R S (S-1)
            (Phase514.coeff (pick S (i.val%S) (bandNo S (i.val/S) (i.val%S))) (i.val%S) rho)
            active valid i hi (conj (c.2 : ℂ)) (c.2 : ℂ) c.1] at h
          simpa only [A,jet,mixed,if_pos hi,eval_mono499,weight,E] using h
        _ = _ := by
          have sq7 : ((7:ℝ)^k)^2 = 49^k := by
            rw [← pow_mul,Nat.mul_comm k 2,pow_mul]
            norm_num
          simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,
            nsmul_eq_mul,Nat.cast_mul,hc,div_pow,sq7,E]
          ring
    · rw [if_neg high,pow_zero,div_one]
      refine le_trans ?_ (old i)
      unfold H
      rw [Phase499.diagonal]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply sum_le_sum
      intro c _
      exact pow_le_pow_left₀ (by positivity)
        (div_le_self (norm_nonneg _) (one_le_pow₀ (by norm_num))) _
  have bound := graded_bound (features P A) w (fun i => B i / 49^g i) scaled
  rw [factor] at bound
  change H.det ≤ _ at bound
  have hl := Real.log_le_log hp.det_pos bound
  have pos (i) := (hd i).trans_le (old i)
  have pn (i) : 0 < B i / 49^g i := div_pos (pos i) (by positivity)
  rw [he, Real.log_mul (by positivity) (prod_pos (fun i _ => pn i)).ne',Real.log_pow,
    Real.log_prod _ _ (fun i _ => (pn i).ne')] at hl
  have ld (i) : Real.log (B i / 49^g i) = Real.log (B i) - (g i:ℝ)*Real.log 49 := by
    rw [Real.log_div (pos i).ne' (by positivity),Real.log_pow]
  simp_rw [ld] at hl
  rw [sum_sub_distrib,← sum_mul,← Nat.cast_sum] at hl
  unfold g w at hl
  rw [cost P k hk,hc,savings R S k hR] at hl
  have hh := mul_le_mul_of_nonneg_right hb (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 49))
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] at hl hh
  change _ ≤ ∑ i, Real.log (B i)
  linarith only [hl,hh]

theorem assembly_523 (R S rho : ℕ) (Q : Finset (ℤ × ℤ)) (D : ℕ) (hD : 0 < D)
    (hR : 28*S ≤ R) (hS : 7470000 ≤ S) (hrho : 1000 ≤ rho)
    (hrat : 64*rho ≤ 17*S) (hcard : 2*(R-1)+(S-1) < Q.card)
    (hbound : ∀ q ∈ Q, ‖pairEval D q‖ ≤ rho) (count : Q.card ≤ 58*S) :
    Real.log ((integerRectangularTraceGram Q D S R S).det : ℝ) +
      (17/10:ℝ)*S^3*Real.log 49 ≤
      ∑ i : Fin (R*S), Real.log (2*(Q.card : ℝ)*S*
        (if enabled S (i.val/S) (i.val%S) then (envelope rho S (pick S (i.val%S) (bandNo S (i.val/S) (i.val%S))) (i.val/S) (i.val%S))^2
         else Phase484.rowSquareBound rho S (i.val/S) (i.val%S))) := by
  let k := S/6
  apply assembly_with_budget R S rho Q D hD hR hS hrho hrat hcard hbound k (by unfold k; omega) (17/10)
  have hn : 20*S^2 ≤ (R-8*S)*S := by
    nlinarith only [Nat.mul_le_mul_right S (show 20*S ≤ R-8*S by omega)]
  have hb : (17:ℝ)*S^3 + 10*Q.card*k*((k:ℝ)+1) ≤ 10*(((R-8*S)*S:ℕ):ℝ)* (k:ℝ) := by
    exact_mod_cast budget_523 S k _ _ hS rfl hn count
  linarith only [hb]

end
end TenthDiscriminant.Phase522
