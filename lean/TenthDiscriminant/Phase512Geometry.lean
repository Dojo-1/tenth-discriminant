import TenthDiscriminant.Phase512Gram
import TenthDiscriminant.Phase508Geometry
namespace TenthDiscriminant.Phase512
open Phase408 FirstCertificate Phase435 Phase436 Phase484 Phase499 Phase500 Phase498
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

open Phase511 (reduced)
open Finset
def stepGain (k : ℕ) : ℝ := 2/(2*(k:ℝ)+1)
def rate (S s b : ℕ) : ℝ := 279/1000 +
  ∑ j ∈ range (2*b), if s < b*S/(b+j+1) then stepGain (b+j+1) else 0

private theorem loss1 (b : ℕ) (hb : 0 < b) (hu : b ≤ 36) :
    loss b + 279/1000 ≤ -Real.log (2*reduced (1*b)) := by
  have hc : checkPositiveLogBounds 8 (1000/756) 0 (279/1000) (280/1000) = true := by
    norm_num [checkPositiveLogBounds,binaryLogLowerRat,binaryLogUpperRat,
      oddLogPrefixRat,oddLogRemainderRat,Finset.sum_range_succ]
  have h := checkPositiveLogBounds_sound 8 (1000/756) 0 (279/1000) (280/1000) hc
  norm_num at h
  have hc' : 2*reduced (1*b) ≤ 2*sectionConstant b / (1000/756) := by
    rw [one_mul]; unfold reduced; apply le_of_eq; ring
  have hp : 0 < 2*reduced (1*b) := by unfold reduced sectionConstant; positivity
  have hq : 0 < 2*sectionConstant b := by unfold sectionConstant; positivity
  have hm := Real.log_le_log hp hc'
  rw [Real.log_div hq.ne' (by norm_num)] at hm
  unfold loss
  linarith


theorem step_loss (k : ℕ) (hk : 1 ≤ k) (hu : k < 36) :
    loss k + stepGain (k+1) ≤ loss (k+1) := by
  have hc : sectionConstant (k+1) / sectionConstant k ≤ 1 - stepGain (k+1) := by
    interval_cases k <;> norm_num [sectionConstant,stepGain]
  have hp : 0 < sectionConstant k := by unfold sectionConstant; positivity
  have hq : 0 < sectionConstant (k+1) := by unfold sectionConstant; positivity
  have hm := Real.log_le_sub_one_of_pos (div_pos hq hp)
  rw [Real.log_div hq.ne' hp.ne'] at hm
  unfold loss
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hp.ne',
      Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hq.ne']
  linarith

theorem shift_loss (S s b : ℕ) (hs : s < S) (hb : 0 < b) (hu : b ≤ 12) :
    loss b + rate S s b ≤ -Real.log (2*reduced (pick S s b)) := by
  obtain ⟨hl,hh,_⟩ := scales S s 0 b hs (by omega)
  have ht (n : ℕ) (hn : b+n ≤ 36) :
      loss b + (∑ j ∈ range n, stepGain (b+j+1)) ≤ loss (b+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ← add_assoc, ← Nat.add_assoc b n 1]
      exact (add_le_add (ih (by omega)) (le_refl _)).trans
        (step_loss (b+n) (by omega) (by omega))
  have he : (∑ j ∈ range (2*b), if s < b*S/(b+j+1) then stepGain (b+j+1) else 0) ≤
      ∑ j ∈ range (pick S s b-b), stepGain (b+j+1) := by
    rw [← sum_subset (range_mono (show pick S s b-b ≤ 2*b by omega))
      (show ∀ j ∈ range (2*b), j ∉ range (pick S s b-b) →
        (if s < b*S/(b+j+1) then stepGain (b+j+1) else 0) = 0 by
        intro j hj hn
        apply if_neg
        intro h
        have hj' := mem_range.mp hj
        have hk : b+j+1 ≤ 3*b := by omega
        have ha : auxSize S s ≤ b*S/(b+j+1) := by
          have hthird : S/3 ≤ b*S/(b+j+1) := by
            apply (Nat.le_div_iff_mul_le (by omega : 0 < b+j+1)).mpr
            calc
              _ ≤ S/3*(3*b) := Nat.mul_le_mul_left _ hk
              _ = b*(S/3*3) := by ring
              _ ≤ b*S := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
          unfold auxSize
          omega
        have hp : b+j+1 ≤ pick S s b := by
          apply le_min hk
          apply (Nat.le_div_iff_mul_le (show 0 < auxSize S s by unfold auxSize; omega)).mpr
          rw [mul_comm]
          exact (Nat.le_div_iff_mul_le (by omega : 0 < b+j+1)).mp ha
        exact hn (mem_range.mpr (by omega)))]
    apply sum_le_sum
    intro j _
    split
    · exact le_rfl
    · unfold stepGain; positivity
  have htel := ht (pick S s b-b) (by omega)
  rw [Nat.add_sub_of_le hl] at htel
  have hz := loss1 (pick S s b) (by omega) (by omega)
  rw [one_mul] at hz
  unfold rate
  linarith only [htel,he,hz]

def bonus (S r s : ℕ) : ℝ :=
  if selected S r s then (2*rate S s (indexOfRow S r s)*s) else 0

theorem bonus_prefix (S s k : ℕ) (hS : 0 < S) (hk : k ≤ 12) :
    (∑ r ∈ Finset.range (cut S s k), bonus S r s) =
      (2*(S:ℝ))*(∑ j ∈ range k, 2*rate S s (j+1)*s) := by
  induction k with
  | zero =>
    simp only [sum_range_zero, mul_zero]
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
        ∑ _t ∈ Finset.range (2*S), (2*rate S s (k+1)*s) := by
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
      rw [bonus, if_pos hsel, hi]
    rw [hc, sum_range_succ, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring

theorem bonus_slice (R S s : ℕ) (hS : 0 < S) (hR : 28*S ≤ R) (hs : s < S) :
    (∑ r ∈ Finset.range R, bonus S r s) =
      (2*(S:ℝ))*(∑ j ∈ range 12, 2*rate S s (j+1)*s) := by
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
  exact he


def sliceValue (b : ℕ) : ℝ :=
  279/1000 * (999999/1000000:ℝ)^2 +
    ∑ j ∈ range (2*b), stepGain (b+j+1)*((b:ℝ)/((b+j+1:ℕ):ℝ)-1/1000000)^2

theorem slice_lower (S b : ℕ) (hS : 8500000 ≤ S) (hb : 0 < b) :
    sliceValue b * (S:ℝ)^2 ≤ ∑ s ∈ range S, 2*rate S s b*s := by
  have hs : (8500000:ℝ) ≤ S := by exact_mod_cast hS
  have lower (k : ℕ) (a : ℝ) (ha : 0 ≤ a) (hk : a*S ≤ (k:ℝ)-1) :
      (a*S)^2 ≤ 2*(∑ i ∈ range k, (i:ℝ)) := by
    rw [sum_linear_real]
    nlinarith only [mul_le_mul (show a*S ≤ (k:ℝ) by linarith) hk (by positivity) (Nat.cast_nonneg k)]
  have he (s : ℕ) : 2*rate S s b*s = (279/1000:ℝ)*(2*s) +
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
    exact mul_le_mul_of_nonneg_left (lower S _ (by norm_num) (by linarith)) (by norm_num)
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

set_option maxHeartbeats 16000000 in
theorem finite_gain :
    (18550/1000000:ℝ)*(28000004/1000000)^2 ≤ 2*∑ j ∈ range 12, sliceValue (j+1) := by
  norm_num [sliceValue, stepGain, sum_range_succ]

theorem bonus_lower (R S : ℕ) (hS : 8500000 ≤ S) (hR : 28*S ≤ R)
    (hK : (R:ℝ) ≤ (28000004/1000000:ℝ)*S) :
    (18550/1000000:ℝ)*comparisonScale R S ≤
      ∑ i : Fin (R*S), bonus S (i.val/S) (i.val%S) := by
  rw [rectangular_row_sum R S (fun r s => bonus S r s), Finset.sum_comm]
  have he : (∑ s ∈ range S, ∑ r ∈ range R, bonus S r s) =
      ∑ s ∈ range S, (2*(S:ℝ))*(∑ j ∈ range 12, 2*rate S s (j+1)*s) := by
    apply sum_congr rfl
    intro i hi
    exact bonus_slice R S i (by omega) hR (mem_range.mp hi)
  rw [he, ← mul_sum, sum_comm]
  have ht := sum_le_sum (s := range 12) (fun j _ => slice_lower S (j+1) hS (by omega))
  rw [← sum_mul] at ht
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg R) hK 2
  rw [mul_pow] at hsq
  have hh : (18550/1000000:ℝ)*(R:ℝ)^2 ≤ 2*∑ j ∈ range 12, ∑ s ∈ range S, 2*rate S s (j+1)*s := by
    linarith only [hsq,ht,mul_le_mul_of_nonneg_right finite_gain (sq_nonneg (S:ℝ))]
  unfold comparisonScale
  nlinarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) S)]

theorem normalized_gram_upper (Q : Finset (Int × Int)) (D R S rho : Nat) (n : Real)
    (hD : 0 < D) (hS : 8500000 ≤ S) (hR : 28*S ≤ R)
    (hK : (R : Real) ≤ (28000004/1000000 : Real)*S)
    (hrho : 1000 ≤ rho) (hrhoS : 64*rho ≤ 17*S) (hrhoR : rho < R)
    (hcard : 2*(R-1)+(S-1) < Q.card) (hnpos : 0 < n)
    (hn : (Q.card : Real) ≤ n) (hbound : ∀ q ∈ Q, ‖pairEval D q‖ ≤ rho) :
    Real.log ((integerRectangularTraceGram Q D S R S).det : Real)/
      comparisonScale R S ≤ enderUpperB R S S rho n/comparisonScale R S-106733/1000000 := by
  have hSn : 0 < S := by omega
  have hRn : 0 < R := by omega
  have hs : (0 : Real) < S := by exact_mod_cast hSn
  have hr : (0 : Real) < R := by exact_mod_cast hRn
  have hscale := comparisonScale_pos R S hRn hSn
  have hu := Phase512.corrected_sum R S rho Q D hD (by omega) hS hrho (by omega) hcard hbound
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
      have hdeg := Nat.mod_lt i.val hSn
      have hmpos := lt_of_lt_of_le hp (scales S _ 0 _ hdeg (by omega)).1
      have hx : 0 < 2*reduced (pick S (i.val%S) (indexOfRow S (i.val/S) (i.val%S))) := by
        unfold reduced Phase498.sectionConstant
        positivity
      simp only [if_pos h]
      rw [Real.log_mul hpos.ne' (pow_ne_zero _ hx.ne'), Real.log_pow]
      push_cast
      have hloss := shift_loss S (i.val%S) (indexOfRow S (i.val/S) (i.val%S)) hdeg hp h.2
      linarith only [hm,mul_le_mul_of_nonneg_left hloss (Nat.cast_nonneg (α := ℝ) (i.val%S))]
    · simp only [if_neg h, mul_one, add_zero, sub_zero]
      exact hm
  rw [rectangular_row_sum R S (fun r s => Real.log (2*n*S*rowSquareBound rho S r s))] at hcomp
  rw [Finset.sum_add_distrib] at hcomp
  have extra := bonus_lower R S hS hR hK
  have gain := gain_lower_512 R S hS hR hK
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
  have hpen := Phase508.combined_penalty_512 rho R S hS hR hK hrhoS
  have hp := (le_div_iff₀ (sq_pos_of_pos hr)).1 hpen
  have hscaled := mul_le_mul_of_nonneg_left hp hs.le
  have hpen' : (2434/100000 : Real)*comparisonScale R S ≤
      (S : Real)*(((S : Real)-1)*(∑ r ∈ Finset.range R,Phase484.radialLoss S r) +
       factLinear S*(∑ r ∈ Finset.range R,invActive rho S r) +
       factQuadratic S*(∑ r ∈ Finset.range R,invSqActive rho S r)) := by
    unfold comparisonScale
    nlinarith only [hscaled]
  have hlog : Real.log ((integerRectangularTraceGram Q D S R S).det : Real) ≤
      enderUpperB R S S rho n-(106733/1000000 : Real)*comparisonScale R S := by
    unfold comparisonScale at hpen' gain extra ⊢
    linarith only [hcomp,extra,gain,hrow,hbase,hpen']
  have hh := div_le_div_of_nonneg_right hlog hscale.le
  rw [sub_div,mul_div_assoc,div_self hscale.ne',mul_one] at hh
  exact hh

end
end TenthDiscriminant.Phase512
