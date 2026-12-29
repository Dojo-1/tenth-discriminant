import TenthDiscriminant.Phase502Geometry

namespace TenthDiscriminant.Phase508
open FirstCertificate Phase435 Phase436 Phase484 Phase499 Phase500
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
section
open Phase443

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
theorem finite_reciprocal_sum_508 :
    (∑ i ∈ Finset.Ico 81 1792, 1000000000000/(i+1)) = 3090757291619 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
theorem finite_square_reciprocal_sum_508 :
    (∑ i ∈ Finset.Ico 81 1792, 64*1000000000000/(i+1)^2) = 749561898619 := by
  decide +kernel

theorem factorial_block_geometry_508 (rho S i k : Nat) (hS : 0 < S)
    (hrho : 64*rho ≤ 17*S) (hi : 81 ≤ i) (hk : k < S/64) :
    rho+S ≤ bandStart 64 S i+k ∧
      (0 : Real) < ((bandStart 64 S i+k : Nat) : Real) ∧
      (64 : Real)*(bandStart 64 S i+k : Nat) < (i+1 : Nat)*(S : Real) := by
  obtain ⟨hl,hu⟩ := block_index_bounds 64 S i k (by decide) hk
  have hm := Nat.mul_le_mul_right S hi
  have ha : rho+S ≤ bandStart 64 S i+k := by omega
  exact ⟨ha,by exact_mod_cast (show 0 < bandStart 64 S i+k by omega),
    by exact_mod_cast hu⟩

theorem inv_sum_lower_508 (rho R S : Nat) (hS : 0 < S)
    (hR : 28*S ≤ R) (hrho : 64*rho ≤ 17*S) :
    ((S/64 : Nat) : Real)*(64/(S : Real))*
      (3090757291619/1000000000000 : Real) ≤
      ∑ r ∈ Finset.range R,invActive rho S r := by
  have hsR : (0 : Real) < S := by exact_mod_cast hS
  have hs := block_sum_lower_aspect 28 64 S R 81 1792 (by decide) hS (by decide) hR
    (invActive rho S)
    (fun i => (64/(S : Real))*(((1000000000000/(i+1) : Nat) : Real)/1000000000000))
    (fun r _ => invActive_nonneg rho S r) (by
      intro i hi k hk
      obtain ⟨ha,hp,hu⟩ := factorial_block_geometry_508 rho S i k hS hrho
        (Finset.mem_Ico.mp hi).1 (Finset.mem_range.mp hk)
      have hd : (0 : Real) < ((i+1 : Nat) : Real) := by positivity
      have hround := scaled_floor_le 1000000000000 1 (i+1) (by decide) (by omega)
      norm_num only [Nat.mul_one,Nat.cast_one] at hround
      have hh := mul_le_mul_of_nonneg_left hround
        (show 0 ≤ 64/(S : Real) by positivity)
      unfold invActive
      rw [if_pos ha]
      apply hh.trans
      calc
        _ = 64/((S : Real)*((i+1 : Nat) : Real)) := by
          field_simp [hsR.ne',hd.ne'] <;> ring
        _ ≤ _ := by
          apply (div_le_div_iff₀ (mul_pos hsR hd) hp).2
          nlinarith only [hu])
  rw [← Finset.mul_sum,← Finset.sum_div,← Nat.cast_sum,finite_reciprocal_sum_508] at hs
  convert hs using 1 <;> ring

theorem invSq_sum_lower_508 (rho R S : Nat) (hS : 0 < S)
    (hR : 28*S ≤ R) (hrho : 64*rho ≤ 17*S) :
    ((S/64 : Nat) : Real)*(64/(S : Real)^2)*
      (749561898619/1000000000000 : Real) ≤
      ∑ r ∈ Finset.range R,invSqActive rho S r := by
  have hsR : (0 : Real) < S := by exact_mod_cast hS
  have hs := block_sum_lower_aspect 28 64 S R 81 1792 (by decide) hS (by decide) hR
    (invSqActive rho S)
    (fun i => (64/(S : Real)^2)*
      (((64*1000000000000/(i+1)^2 : Nat) : Real)/1000000000000))
    (fun r _ => invSqActive_nonneg rho S r) (by
      intro i hi k hk
      obtain ⟨ha,hp,hu⟩ := factorial_block_geometry_508 rho S i k hS hrho
        (Finset.mem_Ico.mp hi).1 (Finset.mem_range.mp hk)
      have hd : (0 : Real) < ((i+1 : Nat) : Real) := by positivity
      have hround := scaled_floor_le 1000000000000 64 ((i+1)^2) (by decide) (by positivity)
      have hh := mul_le_mul_of_nonneg_left hround
        (show 0 ≤ 64/(S : Real)^2 by positivity)
      unfold invSqActive
      rw [if_pos ha]
      have hh' : (64/(S : Real)^2)*
          (((64*1000000000000/(i+1)^2 : Nat) : Real)/1000000000000) ≤
          (64/(S : Real)^2)*(64/(((i+1 : Nat) : Real)^2)) := by
        simpa only [Nat.cast_ofNat,Nat.cast_pow,Nat.mul_comm] using hh
      apply hh'.trans
      have hsq := pow_le_pow_left₀ (by positivity :
        0 ≤ (64 : Real)*(bandStart 64 S i+k : Nat))
        hu.le 2
      calc
        _ = 4096/((S : Real)^2*((i+1 : Nat) : Real)^2) := by
          field_simp [hsR.ne',hd.ne'] <;> ring
        _ ≤ _ := by
          apply (div_le_div_iff₀ (mul_pos (sq_pos_of_pos hsR) (sq_pos_of_pos hd))
            (sq_pos_of_pos hp)).2
          nlinarith only [hsq])
  rw [← Finset.mul_sum,← Finset.sum_div,← Nat.cast_sum,finite_square_reciprocal_sum_508] at hs
  convert hs using 1 <;> ring



theorem cast_floor_uniform_508 (S q : Nat) (hq : 0 < q) (hS : 7800000 ≤ S) :
    ((1/(q : Real))-1/7800000)*(S : Real) ≤ ((S/q : Nat) : Real) := by
  have hqR : (0 : Real) < q := by exact_mod_cast hq
  have hS0 : (7800000 : Real) ≤ S := by exact_mod_cast hS
  have hn : S ≤ q*(S/q)+q := by
    have hdiv := Nat.mod_add_div S q
    have hmod := Nat.mod_lt S hq
    omega
  have hc : (S : Real) ≤ (q : Real)*((S/q : Nat) : Real)+q := by exact_mod_cast hn
  have hd : (S : Real)/(q : Real) ≤ ((S/q : Nat) : Real)+1 := by
    apply (div_le_iff₀ hqR).2
    nlinarith only [hc]
  have he : ((1/(q : Real))-1/7800000)*(S : Real) =
      (S : Real)/(q : Real)-(S : Real)/7800000 := by ring
  rw [he]
  linarith only [hd,hS0]



end

theorem combined_penalty_515 (rho R S : Nat) (hS : 7800000 ≤ S)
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
  have hs0 : (7800000 : Real) ≤ S := by exact_mod_cast hS
  let A : Real := 1-1/7800000
  let B : Real := 1-2/7800000
  let C : Real := 2-3/7800000
  let E : Real := 1-64/7800000
  let M0 : Real := 1007750212450037/1000000000000
  let M1 : Real := 3090757291619/1000000000000
  let M2 : Real := 749561898619/1000000000000
  let c0 : Real := A*(1/64-1/7800000)*M0
  let c1 : Real := A*B*E*M1
  let c2 : Real := A*B*C*E*M2/6
  have ha : A*(S : Real) ≤ (S : Real)-1 := by dsimp [A]; linarith
  have hb : B*(S : Real) ≤ (S : Real)-2 := by dsimp [B]; linarith
  have hc : C*(S : Real) ≤ 2*(S : Real)-3 := by dsimp [C]; linarith
  have h64 := cast_floor_uniform_508 S 64 (by decide) hS
  have hrad : ((S/64 : Nat) : Real)*M0 ≤
      ∑ r ∈ Finset.range R,radialLoss S r :=
    radial_sum_lower_462 R S hsN hR
  have hfirst := inv_sum_lower_508 rho R S hsN hR hrho
  have hsecond := invSq_sum_lower_508 rho R S hsN hR hrho
  have hradsum : (1/64-1/7800000 : Real)*S*M0 ≤
      ∑ r ∈ Finset.range R,radialLoss S r := by
    apply (mul_le_mul_of_nonneg_right h64 (by dsimp [M0]; norm_num)).trans
    exact hrad
  have h64a : E ≤ ((S/64 : Nat) : Real)*(64/(S : Real)) := by
    have hm := mul_le_mul_of_nonneg_right h64
      (by positivity : 0 ≤ 64/(S : Real))
    change ((1/64-1/7800000 : Real)*(S : Real))*(64/(S : Real)) ≤
      ((S/64 : Nat) : Real)*(64/(S : Real)) at hm
    have he : ((1/64-1/7800000 : Real)*(S : Real))*(64/(S : Real))=E := by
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
      (mul_nonneg (mul_nonneg (by norm_num : (0 : Real) ≤ 1/64-1/7800000)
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





theorem combined_penalty_514 (rho R S : Nat) (hS : 7900000 ≤ S)
    (hR : 28*S ≤ R) (hK : (R : Real) ≤ (28000004/1000000 : Real)*S)
    (hrho : 64*rho ≤ 17*S) :
    (2434/100000 : Real) ≤
      (((S : Real)-1)*(∑ r ∈ Finset.range R,radialLoss S r) +
       factLinear S*(∑ r ∈ Finset.range R,invActive rho S r) +
       factQuadratic S*(∑ r ∈ Finset.range R,invSqActive rho S r))/(R : Real)^2 := by
  exact combined_penalty_515 rho R S (by omega) hR hK hrho

theorem combined_penalty_513 (rho R S : Nat) (hS : 8300000 ≤ S)
    (hR : 28*S ≤ R) (hK : (R : Real) ≤ (28000004/1000000 : Real)*S)
    (hrho : 64*rho ≤ 17*S) :
    (2434/100000 : Real) ≤
      (((S : Real)-1)*(∑ r ∈ Finset.range R,radialLoss S r) +
       factLinear S*(∑ r ∈ Finset.range R,invActive rho S r) +
       factQuadratic S*(∑ r ∈ Finset.range R,invSqActive rho S r))/(R : Real)^2 := by
  exact combined_penalty_515 rho R S (by omega) hR hK hrho

theorem combined_penalty_512 (rho R S : Nat) (hS : 8500000 ≤ S)
    (hR : 28*S ≤ R) (hK : (R : Real) ≤ (28000004/1000000 : Real)*S)
    (hrho : 64*rho ≤ 17*S) :
    (2434/100000 : Real) ≤
      (((S : Real)-1)*(∑ r ∈ Finset.range R,radialLoss S r) +
       factLinear S*(∑ r ∈ Finset.range R,invActive rho S r) +
       factQuadratic S*(∑ r ∈ Finset.range R,invSqActive rho S r))/(R : Real)^2 := by
  exact combined_penalty_515 rho R S (by omega) hR hK hrho

theorem combined_penalty_511 (rho R S : Nat) (hS : 8750000 ≤ S)
    (hR : 28*S ≤ R) (hK : (R : Real) ≤ (28000004/1000000 : Real)*S)
    (hrho : 64*rho ≤ 17*S) :
    (2434/100000 : Real) ≤
      (((S : Real)-1)*(∑ r ∈ Finset.range R,radialLoss S r) +
       factLinear S*(∑ r ∈ Finset.range R,invActive rho S r) +
       factQuadratic S*(∑ r ∈ Finset.range R,invSqActive rho S r))/(R : Real)^2 := by
  exact combined_penalty_515 rho R S (by omega) hR hK hrho

theorem combined_penalty_510 (rho R S : Nat) (hS : 8900000 ≤ S)
    (hR : 28*S ≤ R) (hK : (R : Real) ≤ (28000004/1000000 : Real)*S)
    (hrho : 64*rho ≤ 17*S) :
    (2434/100000 : Real) ≤
      (((S : Real)-1)*(∑ r ∈ Finset.range R,radialLoss S r) +
       factLinear S*(∑ r ∈ Finset.range R,invActive rho S r) +
       factQuadratic S*(∑ r ∈ Finset.range R,invSqActive rho S r))/(R : Real)^2 := by
  exact combined_penalty_515 rho R S (by omega) hR hK hrho

theorem combined_penalty (rho R S : Nat) (hS : 9000000 ≤ S)
    (hR : 28*S ≤ R) (hK : (R : Real) ≤ (28000004/1000000 : Real)*S)
    (hrho : 64*rho ≤ 17*S) :
    (2434/100000 : Real) ≤
      (((S : Real)-1)*(∑ r ∈ Finset.range R,radialLoss S r) +
       factLinear S*(∑ r ∈ Finset.range R,invActive rho S r) +
       factQuadratic S*(∑ r ∈ Finset.range R,invSqActive rho S r))/(R : Real)^2 := by
  exact combined_penalty_515 rho R S (by omega) hR hK hrho

theorem factorial_row (rho S r s : Nat) (n : Real)
    (hrho : 0 < rho) (hS : 3 ≤ S) (hn : 0 < n)
    (hp1000 : 1000 ≤ rho) :
    Real.log (2*n*S*rowSquareBound rho S r s) ≤
      SharpRadialDetBound.rowLog S rho n r s -
      (2*s : Nat)*radialLoss S r -
      factLinear S*invActive rho S r - factQuadratic S*invSqActive rho S r := by
  have hr : (0 : Real) < rho := by exact_mod_cast hrho
  have hs : (0 : Real) < S := by exact_mod_cast (show 0 < S by omega)
  have hb := radialBase_pos S r
  have hf := cappedFactor_pos rho S r hrho (by omega)
  have hd := Phase436.derivative_log_le rho S r hrho hS
  have hB := rowSquareBound_pos rho S r s hrho (by omega)
  rw [Real.log_mul (show (2*n*(S : Real)) ≠ 0 by positivity) hB.ne']
  unfold rowSquareBound SharpRadialDetBound.rowLog radialLoss
  have hp := pow_ne_zero (2*(r+s)) hr.ne'
  rw [Real.log_mul (pow_ne_zero (2*s) hb.ne') (mul_ne_zero hp hf.ne'),
    Real.log_mul hp hf.ne',Real.log_pow,Real.log_pow]
  by_cases h : shortBand rho S r
  · have hnot : ¬ rho + S ≤ r := by unfold shortBand at h; omega
    have hg : (2 : ℝ)/(5/4) ≤ (r : ℝ)/rho := by
      apply (le_div_iff₀ hr).mpr
      have hh : 8*(rho : ℝ) ≤ 5*r := by exact_mod_cast (show 8*rho ≤ 5*r from h.2.2)
      linarith only [hh]
    have hl : (44/100 : ℝ) ≤ Real.log ((r : ℝ)/rho) := by
      have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 2/(5/4)) hg
      rw [Real.log_div (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (5/4 : ℝ) ≠ 0)] at hh
      linarith only [hh, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5/4),
        TenthDiscriminant.log_two_rational_control.1]
    have hm : (r : ℝ)+1 ≤ S := by exact_mod_cast (show r+1 ≤ S from h.2.1)
    have hprod := mul_le_mul_of_nonneg_left hl
      (show 0 ≤ (S : ℝ)-1-r by linarith)
    have hu := potential_upper rho r hp1000 (by unfold shortBand at h; omega)
    have hc : 8*(rho : ℝ) ≤ 5*r := by exact_mod_cast (show 8*rho ≤ 5*r from h.2.2)
    have hrp : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by unfold shortBand at h; omega)
    simp only [cappedFactor, invActive, invSqActive, if_neg hnot, Real.log_exp, if_pos h,
      max_eq_right (show 0 ≤ Real.log ((r : ℝ)/rho) by linarith)]
    push_cast [Nat.cast_sub (show 1 ≤ S by omega)]
    linarith only [hprod, hu, hc, hrp, hm]
  · simp only [cappedFactor, if_neg h]
    linarith only [hd]

theorem normalized_gram_upper (Q : Finset (Int × Int)) (D R S rho : Nat) (n : Real)
    (hD : 0 < D) (hS : 9000000 ≤ S) (hR : 28*S ≤ R)
    (hK : (R : Real) ≤ (28000004/1000000 : Real)*S)
    (hrho : 1000 ≤ rho) (hrhoS : 64*rho ≤ 17*S) (hrhoR : rho < R)
    (hcard : 2*(R-1)+(S-1) < Q.card) (hnpos : 0 < n)
    (hn : (Q.card : Real) ≤ n) (hbound : ∀ q ∈ Q, ‖pairEval D q‖ ≤ rho) :
    Real.log ((integerRectangularTraceGram Q D S R S).det : Real)/
      comparisonScale R S ≤ enderUpperB R S S rho n/comparisonScale R S-88183/1000000 := by
  have hSn : 0 < S := by omega
  have hRn : 0 < R := by omega
  have hs : (0 : Real) < S := by exact_mod_cast hSn
  have hr : (0 : Real) < R := by exact_mod_cast hRn
  have hscale := comparisonScale_pos R S hRn hSn
  have hu := corrected_sum R S rho Q D hD (by omega) hS hrho (by omega) hcard hbound
  have hc : 0 < Q.card := by omega
  have hcomp : Real.log ((integerRectangularTraceGram Q D S R S).det : Real) ≤
      (∑ i : Fin (R*S), Real.log (2*n*S*rowSquareBound rho S (i.val/S) (i.val%S))) -
      ∑ i : Fin (R*S), credit S (i.val/S) (i.val%S) := by
    rw [← Finset.sum_sub_distrib]
    refine hu.trans (Finset.sum_le_sum ?_)
    intro i _
    have hb := rowSquareBound_pos rho S (i.val/S) (i.val%S) (by omega) (by omega)
    have hpos : 0 < 2*(Q.card:ℝ)*S*rowSquareBound rho S (i.val/S) (i.val%S) := by
      positivity
    have hm : Real.log (2*(Q.card:ℝ)*S*rowSquareBound rho S (i.val/S) (i.val%S)) ≤
        Real.log (2*n*S*rowSquareBound rho S (i.val/S) (i.val%S)) := by
      apply Real.log_le_log hpos
      gcongr
    unfold credit
    by_cases h : selected S (i.val/S) (i.val%S)
    · have hp : 0 < indexOfRow S (i.val/S) (i.val%S) := h.1
      have hx : 0 < 2*Phase498.sectionConstant (indexOfRow S (i.val/S) (i.val%S)) := by
        unfold Phase498.sectionConstant
        positivity
      rw [if_pos h, if_pos h, Real.log_mul hpos.ne' (pow_ne_zero _ hx.ne'), Real.log_pow]
      unfold loss
      push_cast
      linarith only [hm]
    · rw [if_neg h, if_neg h, mul_one, sub_zero]
      exact hm
  rw [rectangular_row_sum R S (fun r s => Real.log (2*n*S*rowSquareBound rho S r s))] at hcomp
  have gain := gain_lower R S hS hR hK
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
    exact factorial_row rho S r s n (by omega) (by omega) hnpos hrho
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
  have hpen := combined_penalty rho R S hS hR hK hrhoS
  have hp := (le_div_iff₀ (sq_pos_of_pos hr)).1 hpen
  have hscaled := mul_le_mul_of_nonneg_left hp hs.le
  have hpen' : (2434/100000 : Real)*comparisonScale R S ≤
      (S : Real)*(((S : Real)-1)*(∑ r ∈ Finset.range R,Phase484.radialLoss S r) +
       factLinear S*(∑ r ∈ Finset.range R,invActive rho S r) +
       factQuadratic S*(∑ r ∈ Finset.range R,invSqActive rho S r)) := by
    unfold comparisonScale
    nlinarith only [hscaled]
  have hlog : Real.log ((integerRectangularTraceGram Q D S R S).det : Real) ≤
      enderUpperB R S S rho n-(88183/1000000 : Real)*comparisonScale R S := by
    unfold comparisonScale at hpen' gain ⊢
    linarith only [hcomp,gain,hrow,hbase,hpen']
  have hh := div_le_div_of_nonneg_right hlog hscale.le
  rw [sub_div,mul_div_assoc,div_self hscale.ne',mul_one] at hh
  exact hh

end
end TenthDiscriminant.Phase508
