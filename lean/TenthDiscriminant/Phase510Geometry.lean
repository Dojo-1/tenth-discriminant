import TenthDiscriminant.Phase510Gram
import TenthDiscriminant.Phase508Geometry
namespace TenthDiscriminant.Phase510
open Phase408 FirstCertificate Phase435 Phase436 Phase484 Phase499 Phase500 Phase498
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

theorem shift_loss (b : ℕ) (hb : 0 < b) :
    loss b + 287/1000 ≤ -Real.log (2*reduced b) := by
  have hc : checkPositiveLogBounds 8 (4/3) 0 (287/1000) (288/1000) = true := by
    norm_num [checkPositiveLogBounds,binaryLogLowerRat,binaryLogUpperRat,
      oddLogPrefixRat,oddLogRemainderRat,Finset.sum_range_succ]
  have h := checkPositiveLogBounds_sound 8 (4/3) 0 (287/1000) (288/1000) hc
  norm_num at h
  have hp : 0 < sectionConstant b := by unfold sectionConstant; positivity
  unfold loss
  rw [show 2*reduced b = 2*sectionConstant b / (4/3) by unfold reduced; ring,
    Real.log_div (by positivity) (by norm_num)]
  linarith

def bonus (S r s : ℕ) : ℝ :=
  if selected S r s then ((574/1000:ℝ)*s) else 0

theorem bonus_prefix (S s k : ℕ) (hS : 0 < S) (hk : k ≤ 12) :
    (∑ r ∈ Finset.range (cut S s k), bonus S r s) =
      (2*(S:ℝ))*((574/1000:ℝ)*s)*(k:ℝ) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, mul_zero]
    apply Finset.sum_eq_zero
    intro r hr
    have h := Finset.mem_range.mp hr
    simp [cut] at h
    have hi : indexOfRow S r s = 0 := Nat.div_eq_of_lt (by omega)
    simp [bonus, selected, hi]
  | succ k ih =>
    have he : cut S s (k+1) = cut S s k + 2*S := by unfold cut; ring
    rw [he, Finset.sum_range_add, ih (by omega)]
    have hc : (∑ t ∈ Finset.range (2*S), bonus S (cut S s k+t) s) =
        ∑ _t ∈ Finset.range (2*S), ((574/1000:ℝ)*s) := by
      apply Finset.sum_congr rfl
      intro t ht
      have hi : indexOfRow S (cut S s k+t) s = k+1 := by
        unfold indexOfRow cut
        rw [Nat.add_assoc (S-1+s), Nat.add_sub_cancel_left,
          Nat.mul_add_div (by omega : 0 < 2*S), Nat.div_eq_of_lt (Finset.mem_range.mp ht),
          Nat.add_zero]
      have hsel : selected S (cut S s k+t) s := by
        unfold selected
        rw [hi]
        omega
      rw [bonus, if_pos hsel]
    rw [hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring

theorem bonus_slice (R S s : ℕ) (hS : 0 < S) (hR : 28*S ≤ R) (hs : s < S) :
    (∑ r ∈ Finset.range R, bonus S r s) =
      (2*(S:ℝ))*((574/1000:ℝ)*s)*12 := by
  have hc : cut S s 12 ≤ R := by unfold cut; omega
  have hz : (∑ t ∈ Finset.range (R-cut S s 12), bonus S (cut S s 12+t) s) = 0 := by
    apply Finset.sum_eq_zero
    intro t _
    have hi : 13 ≤ indexOfRow S (cut S s 12+t) s := by
      unfold indexOfRow cut
      apply (Nat.le_div_iff_mul_le (by omega : 0 < 2*S)).mpr
      omega
    have hn : ¬ selected S (cut S s 12+t) s := fun h => by have := h.2; omega
    exact if_neg hn
  have he := Finset.sum_range_add (fun r => bonus S r s) (cut S s 12) (R-cut S s 12)
  rw [Nat.add_sub_of_le hc, hz, add_zero, bonus_prefix S s 12 hS le_rfl] at he
  norm_num at he ⊢
  exact he


theorem bonus_lower (R S : ℕ) (hS : 8900000 ≤ S) (hR : 28*S ≤ R)
    (hK : (R:ℝ) ≤ (28000004/1000000:ℝ)*S) :
    (8780/1000000:ℝ)*comparisonScale R S ≤
      ∑ i : Fin (R*S), bonus S (i.val/S) (i.val%S) := by
  rw [rectangular_row_sum R S (fun r s => bonus S r s), Finset.sum_comm]
  have he : (∑ s ∈ Finset.range S, ∑ r ∈ Finset.range R, bonus S r s) =
      ∑ s ∈ Finset.range S, (2*(S:ℝ))*((574/1000:ℝ)*s)*12 := by
    apply Finset.sum_congr rfl
    intro i hi
    exact bonus_slice R S i (by omega) hR (Finset.mem_range.mp hi)
  rw [he, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum, sum_linear_real]
  have hs : (8900000:ℝ) ≤ S := by exact_mod_cast hS
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg R) hK 2
  have hh : (8780/1000000:ℝ)*(R:ℝ)^2 ≤ 12*(574/1000)*(S:ℝ)*(S-1) := by
    nlinarith only [hsq, mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) S),Nat.cast_nonneg (α := ℝ) S]
  unfold comparisonScale
  nlinarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) S)]

theorem normalized_gram_upper (Q : Finset (Int × Int)) (D R S rho : Nat) (n : Real)
    (hD : 0 < D) (hS : 8900000 ≤ S) (hR : 28*S ≤ R)
    (hK : (R : Real) ≤ (28000004/1000000 : Real)*S)
    (hrho : 1000 ≤ rho) (hrhoS : 64*rho ≤ 17*S) (hrhoR : rho < R)
    (hcard : 2*(R-1)+(S-1) < Q.card) (hnpos : 0 < n)
    (hn : (Q.card : Real) ≤ n) (hbound : ∀ q ∈ Q, ‖pairEval D q‖ ≤ rho) :
    Real.log ((integerRectangularTraceGram Q D S R S).det : Real)/
      comparisonScale R S ≤ enderUpperB R S S rho n/comparisonScale R S-96963/1000000 := by
  have hSn : 0 < S := by omega
  have hRn : 0 < R := by omega
  have hs : (0 : Real) < S := by exact_mod_cast hSn
  have hr : (0 : Real) < R := by exact_mod_cast hRn
  have hscale := comparisonScale_pos R S hRn hSn
  have hu := Phase510.corrected_sum R S rho Q D hD (by omega) hS hrho (by omega) hcard hbound
  have hc : 0 < Q.card := by omega
  have hcomp : Real.log ((integerRectangularTraceGram Q D S R S).det : Real) ≤
      (∑ i : Fin (R*S), Real.log (2*n*S*rowSquareBound rho S (i.val/S) (i.val%S))) -
      ∑ i : Fin (R*S), (credit S (i.val/S) (i.val%S) + bonus S (i.val/S) (i.val%S)) := by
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
    unfold credit bonus
    by_cases h : selected S (i.val/S) (i.val%S)
    · have hp : 0 < indexOfRow S (i.val/S) (i.val%S) := h.1
      have hx : 0 < 2*reduced (indexOfRow S (i.val/S) (i.val%S)) := by
        unfold reduced Phase498.sectionConstant
        positivity
      simp only [if_pos h]
      rw [Real.log_mul hpos.ne' (pow_ne_zero _ hx.ne'), Real.log_pow]
      push_cast
      have hloss := shift_loss (indexOfRow S (i.val/S) (i.val%S)) hp
      linarith only [hm,mul_le_mul_of_nonneg_left hloss (Nat.cast_nonneg (α := ℝ) (i.val%S))]
    · simp only [if_neg h, mul_one, add_zero, sub_zero]
      exact hm
  rw [rectangular_row_sum R S (fun r s => Real.log (2*n*S*rowSquareBound rho S r s))] at hcomp
  rw [Finset.sum_add_distrib] at hcomp
  have extra := bonus_lower R S hS hR hK
  have gain := gain_lower_510 R S hS hR hK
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
  have hpen := Phase508.combined_penalty_510 rho R S hS hR hK hrhoS
  have hp := (le_div_iff₀ (sq_pos_of_pos hr)).1 hpen
  have hscaled := mul_le_mul_of_nonneg_left hp hs.le
  have hpen' : (2434/100000 : Real)*comparisonScale R S ≤
      (S : Real)*(((S : Real)-1)*(∑ r ∈ Finset.range R,Phase484.radialLoss S r) +
       factLinear S*(∑ r ∈ Finset.range R,invActive rho S r) +
       factQuadratic S*(∑ r ∈ Finset.range R,invSqActive rho S r)) := by
    unfold comparisonScale
    nlinarith only [hscaled]
  have hlog : Real.log ((integerRectangularTraceGram Q D S R S).det : Real) ≤
      enderUpperB R S S rho n-(96963/1000000 : Real)*comparisonScale R S := by
    unfold comparisonScale at hpen' gain extra ⊢
    linarith only [hcomp,extra,gain,hrow,hbase,hpen']
  have hh := div_le_div_of_nonneg_right hlog hscale.le
  rw [sub_div,mul_div_assoc,div_self hscale.ne',mul_one] at hh
  exact hh

end
end TenthDiscriminant.Phase510
