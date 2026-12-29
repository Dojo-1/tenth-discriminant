import TenthDiscriminant.Phase499Gram
import TenthDiscriminant.Phase483Aspect28Lower

/-! Exact summation of the mixed Gram improvement. Consecutive sections
cancel in logarithmic coordinates before any numerical approximation. -/
namespace TenthDiscriminant.Phase500
open FirstCertificate Phase435 Phase436 Phase443 Phase484 Phase499
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

def loss (b : ℕ) : ℝ := -Real.log (2 * Phase498.sectionConstant b)

theorem telescope (n : ℕ) :
    (∑ k ∈ Finset.range n, loss (k+1)) =
      ((n:ℝ)+1)*Real.log ((n:ℝ)+1) - n*Real.log 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    unfold loss Phase498.sectionConstant
    push_cast
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_div (by positivity)
      (by positivity), Real.log_pow, Real.log_div (by positivity) (by positivity)]
    push_cast
    ring

def credit (S r s : ℕ) : ℝ :=
  if selected S r s then 2*(s:ℝ)*loss (indexOfRow S r s) else 0

def cut (S s k : ℕ) := S-1+s+2*S*(k+1)

theorem prefix_sum (S s k : ℕ) (hS : 0 < S) (hk : k ≤ 12) :
    (∑ r ∈ Finset.range (cut S s k), credit S r s) =
      (2*(S:ℝ))*(2*(s:ℝ))*(∑ j ∈ Finset.range k, loss (j+1)) := by
  induction k with
  | zero =>
    rw [Finset.sum_range_zero, mul_zero]
    apply Finset.sum_eq_zero
    intro r hr
    have h := Finset.mem_range.mp hr
    simp [cut] at h
    have hi : indexOfRow S r s = 0 := Nat.div_eq_of_lt (by omega)
    simp [credit, selected, hi]
  | succ k ih =>
    have he : cut S s (k+1) = cut S s k + 2*S := by unfold cut; ring
    rw [he, Finset.sum_range_add, ih (by omega), Finset.sum_range_succ]
    have hc : (∑ t ∈ Finset.range (2*S), credit S (cut S s k+t) s) =
        ∑ _t ∈ Finset.range (2*S), 2*(s:ℝ)*loss (k+1) := by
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
      rw [credit, if_pos hsel, hi]
    rw [hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring

theorem full_slice (R S s : ℕ) (hS : 0 < S) (hR : 28*S ≤ R) (hs : s < S) :
    (∑ r ∈ Finset.range R, credit S r s) =
      (2*(S:ℝ))*(2*(s:ℝ))*(13*Real.log 13 - 12*Real.log 2) := by
  have hc : cut S s 12 ≤ R := by unfold cut; omega
  have hz : (∑ t ∈ Finset.range (R-cut S s 12), credit S (cut S s 12+t) s) = 0 := by
    apply Finset.sum_eq_zero
    intro t _
    have hi : 13 ≤ indexOfRow S (cut S s 12+t) s := by
      unfold indexOfRow cut
      apply (Nat.le_div_iff_mul_le (by omega : 0 < 2*S)).mpr
      omega
    have hn : ¬ selected S (cut S s 12+t) s := fun h => by have := h.2; omega
    exact if_neg hn
  have he := Finset.sum_range_add (fun r => credit S r s) (cut S s 12) (R-cut S s 12)
  rw [Nat.add_sub_of_le hc, hz, add_zero, prefix_sum S s 12 hS le_rfl, telescope] at he
  norm_num at he ⊢
  exact he

theorem exact_credit (R S : ℕ) (hS : 0 < S) (hR : 28*S ≤ R) :
    (∑ i : Fin (R*S), credit S (i.val/S) (i.val%S)) =
      2*(S:ℝ)^2*((S:ℝ)-1)*(13*Real.log 13 - 12*Real.log 2) := by
  rw [rectangular_row_sum R S (fun r s => credit S r s), Finset.sum_comm]
  calc
    _ = ∑ s ∈ Finset.range S,
        (2*(S:ℝ))*(2*(s:ℝ))*(13*Real.log 13 - 12*Real.log 2) := by
      apply Finset.sum_congr rfl
      intro s hs
      exact full_slice R S s hS hR (Finset.mem_range.mp hs)
    _ = _ := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum, sum_linear_real]
      ring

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

theorem gain_lower_515 (R S : ℕ) (hS : 7800000 ≤ S) (hR : 28*S ≤ R)
    (hK : (R : ℝ) ≤ (28000004/1000000 : ℝ)*S) :
    (63843/1000000 : ℝ)*comparisonScale R S ≤
      ∑ i : Fin (R*S), credit S (i.val/S) (i.val%S) := by
  rw [exact_credit R S (by omega) hR]
  have hs : (7800000:ℝ) ≤ S := by exact_mod_cast hS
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

theorem gain_lower_514 (R S : ℕ) (hS : 7900000 ≤ S) (hR : 28*S ≤ R)
    (hK : (R : ℝ) ≤ (28000004/1000000 : ℝ)*S) :
    (63843/1000000 : ℝ)*comparisonScale R S ≤
      ∑ i : Fin (R*S), credit S (i.val/S) (i.val%S) := by
  exact gain_lower_515 R S (by omega) hR hK

theorem gain_lower_513 (R S : ℕ) (hS : 8300000 ≤ S) (hR : 28*S ≤ R)
    (hK : (R : ℝ) ≤ (28000004/1000000 : ℝ)*S) :
    (63843/1000000 : ℝ)*comparisonScale R S ≤
      ∑ i : Fin (R*S), credit S (i.val/S) (i.val%S) := by
  exact gain_lower_515 R S (by omega) hR hK

theorem gain_lower_512 (R S : ℕ) (hS : 8500000 ≤ S) (hR : 28*S ≤ R)
    (hK : (R : ℝ) ≤ (28000004/1000000 : ℝ)*S) :
    (63843/1000000 : ℝ)*comparisonScale R S ≤
      ∑ i : Fin (R*S), credit S (i.val/S) (i.val%S) := by
  exact gain_lower_515 R S (by omega) hR hK

theorem gain_lower_511 (R S : ℕ) (hS : 8750000 ≤ S) (hR : 28*S ≤ R)
    (hK : (R : ℝ) ≤ (28000004/1000000 : ℝ)*S) :
    (63843/1000000 : ℝ)*comparisonScale R S ≤
      ∑ i : Fin (R*S), credit S (i.val/S) (i.val%S) := by
  exact gain_lower_515 R S (by omega) hR hK

theorem gain_lower_510 (R S : ℕ) (hS : 8900000 ≤ S) (hR : 28*S ≤ R)
    (hK : (R : ℝ) ≤ (28000004/1000000 : ℝ)*S) :
    (63843/1000000 : ℝ)*comparisonScale R S ≤
      ∑ i : Fin (R*S), credit S (i.val/S) (i.val%S) := by
  exact gain_lower_515 R S (by omega) hR hK

theorem gain_lower (R S : ℕ) (hS : 9000000 ≤ S) (hR : 28*S ≤ R)
    (hK : (R : ℝ) ≤ (28000004/1000000 : ℝ)*S) :
    (63843/1000000 : ℝ)*comparisonScale R S ≤
      ∑ i : Fin (R*S), credit S (i.val/S) (i.val%S) := by
  exact gain_lower_515 R S (by omega) hR hK

theorem normalized_gram_upper (Q : Finset (Int × Int)) (D R S rho : Nat) (n : Real)
    (hD : 0 < D) (hS : 12000000 ≤ S) (hR : 28*S ≤ R)
    (hK : (R : Real) ≤ (28000004/1000000 : Real)*S)
    (hrho : 1000 ≤ rho) (hrhoS : 64*rho ≤ 15*S) (hrhoR : rho < R)
    (hcard : 2*(R-1)+(S-1) < Q.card) (hnpos : 0 < n)
    (hn : (Q.card : Real) ≤ n) (hbound : ∀ q ∈ Q, ‖pairEval D q‖ ≤ rho) :
    Real.log ((integerRectangularTraceGram Q D S R S).det : Real)/
      comparisonScale R S ≤ enderUpperB R S S rho n/comparisonScale R S-89292/1000000 := by
  have hSn : 0 < S := by omega
  have hRn : 0 < R := by omega
  have hs : (0 : Real) < S := by exact_mod_cast hSn
  have hr : (0 : Real) < R := by exact_mod_cast hRn
  have hscale := comparisonScale_pos R S hRn hSn
  have hu := corrected_sum R S rho Q D hD (by omega) (by omega) hrho (by omega) hcard hbound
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
  have gain := gain_lower R S (by omega) hR hK
  have hrow :
    (∑ r ∈ Finset.range R, ∑ s ∈ Finset.range S,
      Real.log (2*n*S*rowSquareBound rho S r s)) ≤
      (∑ r ∈ Finset.range R, ∑ s ∈ Finset.range S,
      (SharpRadialDetBound.rowLog S rho n r s - (2*s : Nat)*Phase484.radialLoss S r -
        factLinear S*invActive rho S r-factQuadratic S*invSqActive rho S r)) -
        (S : ℝ)*(∑ r ∈ Finset.range R, shortCredit rho S r) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro r _
    have he : (S : ℝ)*shortCredit rho S r = ∑ _s ∈ Finset.range S, shortCredit rho S r := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [he, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro s _
    exact row_log_le rho S r s n (by omega) (by omega) hnpos hrho hrhoS hS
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
  have hpen := normalized_penalty_lower rho R S hS hR hK hrhoS
  have hp := (le_div_iff₀ (sq_pos_of_pos hr)).1 hpen
  have hscaled := mul_le_mul_of_nonneg_left hp hs.le
  have hpen' : (2438/100000 : Real)*comparisonScale R S ≤
      (S : Real)*(((S : Real)-1)*(∑ r ∈ Finset.range R,Phase484.radialLoss S r) +
       factLinear S*(∑ r ∈ Finset.range R,invActive rho S r) +
       factQuadratic S*(∑ r ∈ Finset.range R,invSqActive rho S r)) := by
    unfold comparisonScale
    nlinarith only [hscaled]
  have hshort := mul_le_mul_of_nonneg_left (shortCredit_sum rho R S hS hR hK hrhoS) hs.le
  have hlog : Real.log ((integerRectangularTraceGram Q D S R S).det : Real) ≤
      enderUpperB R S S rho n-(89292/1000000 : Real)*comparisonScale R S := by
    unfold comparisonScale at hpen' gain ⊢
    linarith only [hcomp,gain,hrow,hbase,hpen',hshort]
  have hh := div_le_div_of_nonneg_right hlog hscale.le
  rw [sub_div,mul_div_assoc,div_self hscale.ne',mul_one] at hh
  exact hh

end
end TenthDiscriminant.Phase500

#print axioms TenthDiscriminant.Phase500.telescope
#print axioms TenthDiscriminant.Phase500.prefix_sum
#print axioms TenthDiscriminant.Phase500.full_slice
#print axioms TenthDiscriminant.Phase500.exact_credit
#print axioms TenthDiscriminant.Phase500.gain_lower
#print axioms TenthDiscriminant.Phase500.normalized_gram_upper
