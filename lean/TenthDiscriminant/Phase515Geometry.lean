import TenthDiscriminant.Phase515Gram
import TenthDiscriminant.Phase508Geometry
namespace TenthDiscriminant.Phase515
open Phase408 FirstCertificate Phase435 Phase436 Phase484 Phase499 Phase500 Phase498
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section


open Finset
def radialGain (b : ℕ) : ℝ := 1/(2*(b:ℝ)+5)

theorem radial_nonneg (S r : ℕ) : 0 ≤ Real.log (2*radialBase S r) := by
  apply Real.log_nonneg
  unfold radialBase
  split
  · unfold Phase442.radialBand
    have hh : (0:ℝ) ≤ 64/(Phase443.rowIndex S r:ℝ) := by positivity
    linarith
  · norm_num

theorem radial_gain (S r s : ℕ) (hs : s < S) :
    radialGain (indexOfRow S r s) ≤ Real.log (2*radialBase S r) := by
  let b := indexOfRow S r s
  have hp : 0 < 2*(b:ℝ)+4 := by positivity
  have he : 1+1/(2*(b:ℝ)+4) ≤ 2*radialBase S r := by
    unfold radialBase
    split
    · rename_i h
      have htop : r-(S-1+s) < (b+1)*(2*S) :=
        (Nat.div_lt_iff_lt_mul (by omega : 0 < 2*S)).mp (Nat.lt_succ_self b)
      have hr : r < (2*b+4)*S := by
        have haux : (b+1)*(2*S)+2*S = (2*b+4)*S := by ring
        omega
      have hidx : Phase443.rowIndex S r < 64*(2*b+4) := by
        unfold Phase443.rowIndex
        apply (Nat.div_lt_iff_lt_mul (by omega : 0 < S)).mpr
        rw [mul_assoc]
        exact Nat.mul_lt_mul_of_pos_left hr (by decide)
      have hx : (Phase443.rowIndex S r:ℝ) < 64*(2*(b:ℝ)+4) := by exact_mod_cast hidx
      have hy : (64:ℝ) ≤ Phase443.rowIndex S r := by exact_mod_cast h.1
      have hz : (0:ℝ) < Phase443.rowIndex S r := by linarith
      have hd : 1/(2*(b:ℝ)+4) ≤ 64/(Phase443.rowIndex S r:ℝ) :=
        (div_le_div_iff₀ hp hz).mpr (by linarith)
      have hu : (64:ℝ)/Phase443.rowIndex S r ≤ 1 := (div_le_iff₀ hz).mpr (by linarith)
      unfold Phase442.radialBand
      linarith
    · have h1 : 1/(2*(b:ℝ)+4) ≤ 1 := (div_le_iff₀ hp).mpr (by linarith [Nat.cast_nonneg (α := ℝ) b])
      linarith
  have hpos : 0 < 1+1/(2*(b:ℝ)+4) := by positivity
  refine le_trans ?_ (Real.log_le_log hpos he)
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hl
  have hi : (1+1/(2*(b:ℝ)+4))⁻¹ = 1 - 1/(2*(b:ℝ)+5) := by
    field_simp
    <;> ring
  rw [hi] at hl
  change 1/(2*(b:ℝ)+5) ≤ _
  linarith

/-- Gain when first entering band b, including the part lost by rounding. -/
def entryGain (b : ℕ) : ℝ := 693/1000 + 1/(4*(b:ℝ)+2)

/-- A conservative increment for moving from k-1 to k. -/
def stepGain (k : ℕ) : ℝ := 1/((k:ℝ)+26/100)

def sharpLoss (k : ℕ) : ℝ := -Real.log (2*sharpFactor k)
def rate (S s b : ℕ) : ℝ := entryGain b + radialGain b +
  ∑ j ∈ range (2*b), if s < b*S/(b+j+1) then stepGain (b+j+1) else 0

/-- A rational upper certificate for a ratio gives a logarithmic saving.
Using 128 small steps keeps the error in log q ≤ q − 1 small. -/
theorem ratio_saving (x y gain : ℝ) (hx : 0 < x) (hy : 0 < y)
    (small : gain ≤ 1) (cert : x/y ≤ (1-gain/128)^128) :
    Real.log x + gain ≤ Real.log y := by
  have positive : 0 < 1-gain/128 := by linarith
  have compare := Real.log_le_log (div_pos hx hy) cert
  rw [Real.log_div hx.ne' hy.ne', Real.log_pow] at compare
  push_cast at compare
  linarith only [compare, Real.log_le_sub_one_of_pos positive]

set_option maxHeartbeats 18000000 in
theorem first_saving (b : ℕ) (hb : 0 < b) (hu : b ≤ 12) :
    loss b + entryGain b ≤ sharpLoss b := by
  have hx : 0 < 2*sharpFactor b := by unfold sharpFactor sectionConstant; positivity
  have hy : 0 < sectionConstant b := by unfold sectionConstant; positivity
  have cert : 2*sharpFactor b / sectionConstant b ≤ (1-(1/(4*(b:ℝ)+2))/128)^128 := by
    interval_cases b <;> norm_num [sharpFactor, sectionConstant]
  have small : (1:ℝ)/(4*b+2) ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith [Nat.cast_nonneg (α := ℝ) b]
  have extra := ratio_saving _ _ _ hx hy small cert
  unfold loss entryGain sharpLoss
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hy.ne']
  linarith only [extra,log_two_sharp.1]

set_option maxHeartbeats 50000000 in
theorem step_loss (k : ℕ) (hk : 1 ≤ k) (hu : k < 36) :
    sharpLoss k + stepGain (k+1) ≤ sharpLoss (k+1) := by
  have hx : 0 < 2*sharpFactor (k+1) := by unfold sharpFactor sectionConstant; positivity
  have hy : 0 < 2*sharpFactor k := by unfold sharpFactor sectionConstant; positivity
  have cert : 2*sharpFactor (k+1) / (2*sharpFactor k) ≤ (1-stepGain (k+1)/128)^128 := by
    interval_cases k <;> norm_num [sharpFactor,sectionConstant,stepGain]
  have small : stepGain (k+1) ≤ 1 := by
    unfold stepGain
    apply (div_le_iff₀ (by positivity)).mpr
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) k]
  unfold sharpLoss
  linarith only [ratio_saving _ _ _ hx hy small cert]

theorem shift_loss (S s b : ℕ) (hs : s < S) (hb : 0 < b) (hu : b ≤ 12) :
    loss b + rate S s b ≤ -Real.log (2*sharpFactor (pick S s b)) + radialGain b := by
  obtain ⟨hl,hh,_⟩ := scales S s 0 b hs (by omega)
  have ht (n : ℕ) (hn : b+n ≤ 36) :
      sharpLoss b + (∑ j ∈ range n, stepGain (b+j+1)) ≤ sharpLoss (b+n) := by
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
  have base := first_saving b hb hu
  unfold sharpLoss at base htel
  unfold rate
  linarith only [htel,he,base]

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
  (entryGain b + radialGain b) * (999999/1000000:ℝ)^2 +
    ∑ j ∈ range (2*b), stepGain (b+j+1)*((b:ℝ)/((b+j+1:ℕ):ℝ)-1/1000000)^2

theorem slice_lower (S b : ℕ) (hS : 7800000 ≤ S) (hb : 0 < b) :
    sliceValue b * (S:ℝ)^2 ≤ ∑ s ∈ range S, 2*rate S s b*s := by
  have hs : (7800000:ℝ) ≤ S := by exact_mod_cast hS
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

set_option maxHeartbeats 16000000 in
theorem finite_gain :
    (35170/1000000:ℝ)*(28000004/1000000)^2 ≤ 2*∑ j ∈ range 12, sliceValue (j+1) := by
  norm_num [sliceValue, entryGain, radialGain, stepGain, sum_range_succ]

theorem bonus_lower (R S : ℕ) (hS : 7800000 ≤ S) (hR : 28*S ≤ R)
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
  have ht := sum_le_sum (s := range 12) (fun j _ => slice_lower S (j+1) hS (by omega))
  rw [← sum_mul] at ht
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg R) hK 2
  rw [mul_pow] at hsq
  have hh : (35170/1000000:ℝ)*(R:ℝ)^2 ≤ 2*∑ j ∈ range 12, ∑ s ∈ range S, 2*rate S s (j+1)*s := by
    linarith only [hsq,ht,mul_le_mul_of_nonneg_right finite_gain (sq_nonneg (S:ℝ))]
  unfold comparisonScale
  nlinarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) S)]

def terminal (S r s : ℕ) : ℝ :=
  if 13 ≤ indexOfRow S r s then (35/10:ℝ)*(2*s) else 0

theorem terminal_loss (S s : ℕ) (hs : s < S) :
    (35/10:ℝ) ≤ -Real.log (2*sharpFactor (pick S s 12)) := by
  have hc : checkPositiveLogBounds 8 (84/5) 4 (2821/1000) (2822/1000) = true := by
    norm_num [checkPositiveLogBounds,binaryLogLowerRat,binaryLogUpperRat,
      oddLogPrefixRat,oddLogRemainderRat,Finset.sum_range_succ]
  have h := checkPositiveLogBounds_sound 8 (84/5) 4 (2821/1000) (2822/1000) hc
  norm_num at h
  have hm := Real.log_le_log (show 0 < 2*sectionConstant 12 by unfold sectionConstant; positivity)
    (show 2*sectionConstant 12 ≤ (84/5:ℝ)⁻¹ by norm_num [sectionConstant])
  rw [Real.log_inv] at hm
  have hl := shift_loss S s 12 hs (by decide) (by decide)
  have he : entryGain 12 + radialGain 12 ≤ rate S s 12 := by
    unfold rate
    apply le_add_of_nonneg_right
    apply sum_nonneg
    intro i _
    split
    · unfold stepGain; positivity
    · exact le_rfl
  unfold entryGain at he
  norm_num at he
  unfold loss at hl
  linarith

theorem terminal_slice (R S s : ℕ) (hR : 28*S ≤ R) (hs : s < S) :
    (35/10:ℝ)*(2*(s:ℝ))*((S:ℝ)-s) ≤ ∑ r ∈ range R, terminal S r s := by
  let c := cut S s 12
  have hle : c+(S-s) ≤ R := by unfold c cut; omega
  have hp (r : ℕ) : 0 ≤ terminal S r s := by unfold terminal; split <;> positivity
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono hle) (fun i _ _ => hp i))
  rw [sum_range_add]
  have he : (∑ i ∈ range (S-s), terminal S (c+i) s) =
      ∑ _i ∈ range (S-s), (35/10:ℝ)*(2*(s:ℝ)) := by
    apply sum_congr rfl
    intro i _
    have hi : 13 ≤ indexOfRow S (c+i) s := by
      unfold indexOfRow c cut
      apply (Nat.le_div_iff_mul_le (by omega : 0 < 2*S)).mpr
      omega
    exact if_pos hi
  rw [he, sum_const, card_range, nsmul_eq_mul, Nat.cast_sub hs.le, mul_comm ((S:ℝ)-s)]
  exact le_add_of_nonneg_left (sum_nonneg (fun i _ => hp i))

theorem terminal_lower (R S : ℕ) (hS : 7800000 ≤ S) (hR : 28*S ≤ R)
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
  have hs : (7800000:ℝ) ≤ S := by exact_mod_cast hS
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg R) hK 2
  have h2 : (7800000:ℝ)^2 ≤ (S:ℝ)^2 := pow_le_pow_left₀ (by norm_num) hs 2
  unfold comparisonScale
  nlinarith only [mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg (α := ℝ) S),
    mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) S),Nat.cast_nonneg (α := ℝ) S]

theorem normalized_of_corrected_sum (Q : Finset (Int × Int)) (R S rho : Nat) (n : Real)
    (hS : 7800000 ≤ S) (hR : 28*S ≤ R)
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
    have hmin : (7800000:ℝ) ≤ S := by exact_mod_cast hS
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
  have tail := terminal_lower R S hS hR hK
  have extra := bonus_lower R S hS hR hK
  have gain := gain_lower_515 R S hS hR hK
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
  have hpen := Phase508.combined_penalty_515 rho R S hS hR hK hrhoS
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

theorem normalized_gram_upper (Q : Finset (Int × Int)) (D R S rho : Nat) (n : Real)
    (hD : 0 < D) (hS : 7800000 ≤ S) (hR : 28*S ≤ R)
    (hK : (R : Real) ≤ (28000004/1000000 : Real)*S)
    (hrho : 1000 ≤ rho) (hrhoS : 64*rho ≤ 17*S) (hrhoR : rho < R)
    (hcard : 2*(R-1)+(S-1) < Q.card) (hnpos : 0 < n)
    (hn : (Q.card : Real) ≤ n) (hbound : ∀ q ∈ Q, ‖pairEval D q‖ ≤ rho) :
    Real.log ((integerRectangularTraceGram Q D S R S).det : Real)/
      comparisonScale R S ≤ enderUpperB R S S rho n/comparisonScale R S-124820/1000000 := by
  exact normalized_of_corrected_sum Q R S rho n hS hR hK hrho hrhoS hrhoR hcard hnpos hn _
    (corrected_sum R S rho Q D hD (by omega) hS hrho (by omega) hcard hbound)

end
end TenthDiscriminant.Phase515
