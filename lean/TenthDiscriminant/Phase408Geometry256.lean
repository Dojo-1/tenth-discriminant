import TenthDiscriminant.Phase408Guards256
import TenthDiscriminant.Phase354OriginalGram14

/-! Phase408: strict original-ellipse count at the new radius 0.405 D^(3/4). Research candidate. -/

namespace TenthDiscriminant.FirstCertificate.Tuned
set_option autoImplicit false
noncomputable section

/-- Uniform cell debt on the new source radius. -/
private theorem cell_error_le_256 (t : Real) (ht : 256 ≤ t) :
    (1+t^2)/2 ≤ (977/500000 : Real)*t^3 := by
  have hs : (65536 : Real) ≤ t^2 := by
    have hm : 0 ≤ (t-256)*(t+256) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith only [hm]
  have hm : 0 ≤ (t-256)*t^2 :=
    mul_nonneg (by linarith) (sq_nonneg t)
  nlinarith only [hs,hm]

/-- All constants are rational, and the strict margin is positive.
The rational margin is strictly positive. -/
private theorem rational_cell_gap_256 (t : Real) (ht : 0 < t) :
    (51/100 : Real)*t^6 <
      (157/50 : Real)*((201523/500000 : Real)*t^3)^2 := by
  have h6 : 0 < t^6 := pow_pos ht 6
  nlinarith only [h6]

/-- An exact uniform ORIGINAL-SOURCE geometric theorem.
No change of Q, full row family, ordinary Z derivatives or trace. -/
theorem radius256_interpolation_count (D : Nat)
    (hD : (256 : Nat)^4 ≤ D) :
    2*(R D-1)+(S D-1) <
      (ellipsePairs D (radius256 D)).card := by
  let t : Real := fourthRoot D
  let rr : Real := radius256 D
  let delta : Real := (1+Real.sqrt D)/2
  let mm : Real := (201523/500000 : Real)*t^3
  have hi := fourthRoot_identities D
  have ht : (256 : Real) ≤ t := fourthRoot_ge_256 D hD
  have htpos : 0 < t := by linarith
  have ht2pos : 0 < t^2 := pow_pos htpos 2
  have hDpos : 0 < D := by omega
  have hceil : (81/200 : Real)*t^3 ≤ rr := by
    change (81/200 : Real)*fourthRoot D^3 ≤ (radius256 D : Real)
    unfold radius256
    exact Nat.le_ceil _
  have herror : delta ≤ (977/500000 : Real)*t^3 := by
    dsimp [delta,t]
    rw [← hi.2.1]
    exact cell_error_le_256 (fourthRoot D)
      (fourthRoot_ge_256 D hD)
  have hmpos : 0 ≤ mm := by
    dsimp [mm]
    positivity
  have hside : mm ≤ rr-delta := by
    dsimp [mm]
    linarith [hceil,herror]
  have hsidenonneg : 0 ≤ rr-delta := le_trans hmpos hside
  have hrho : (1+Real.sqrt D)/2 ≤ (radius256 D : Real) := by
    dsimp [rr,delta] at hsidenonneg
    linarith
  have harea := ellipsePairs_cell_area_bound
    D (radius256 D) hDpos hrho
  have hsq : mm^2 ≤ (rr-delta)^2 := by
    have hprod : 0 ≤ ((rr-delta)-mm)*((rr-delta)+mm) :=
      mul_nonneg (sub_nonneg.mpr hside)
        (add_nonneg hsidenonneg hmpos)
    nlinarith only [hprod]
  have hrnat : 4*R D ≤ D := by
    dsimp [R,envelopeR]
    omega
  have hsnat : 25*S D ≤ R D := by
    dsimp [S]
    omega
  have hrreal : (4 : Real)*(R D : Real) ≤ (D : Real) := by
    exact_mod_cast hrnat
  have hsreal : (25 : Real)*(S D : Real) ≤ (R D : Real) := by
    exact_mod_cast hsnat
  have hq : ((2*R D+S D : Nat) : Real) ≤
      (51/100 : Real)*(D : Real) := by
    push_cast
    linarith only [hrreal,hsreal]
  have hpi : (157/50 : Real) < Real.pi := by
    convert Real.pi_gt_d2 using 1 <;> norm_num
  have hbound :
      ((2*R D+S D : Nat) : Real)*t^2 <
        ((ellipsePairs D (radius256 D)).card : Real)*t^2 := by
    calc
      ((2*R D+S D : Nat) : Real)*t^2 ≤
          ((51/100 : Real)*(D : Real))*t^2 :=
        mul_le_mul_of_nonneg_right hq (sq_nonneg t)
      _ = (51/100 : Real)*t^6 := by
        dsimp [t]
        rw [← hi.2.2]
        ring
      _ < (157/50 : Real)*mm^2 := by
        exact rational_cell_gap_256 t htpos
      _ ≤ Real.pi*mm^2 := by
        exact mul_le_mul_of_nonneg_right
          (le_of_lt hpi) (sq_nonneg mm)
      _ ≤ Real.pi*(rr-delta)^2 := by
        exact mul_le_mul_of_nonneg_left hsq Real.pi_pos.le
      _ ≤ ((ellipsePairs D (radius256 D)).card : Real)*t^2 := by
        simpa only [rr,delta,t,← hi.2.1] using harea
  have hcast :
      ((2*R D+S D : Nat) : Real) <
        ((ellipsePairs D (radius256 D)).card : Real) :=
    (mul_lt_mul_right ht2pos).mp hbound
  have hnat : 2*R D+S D <
      (ellipsePairs D (radius256 D)).card := by
    exact_mod_cast hcast
  omega

/-- Full original integer ordinary-Z-jet Gram is strictly positive.
This is not positivity of a selected minor or a modified Gram. -/
theorem radius256_integer_gram_pos (D : Nat)
    (hD : (256 : Nat)^4 ≤ D) :
    0 < (integerRectangularTraceGram
      (ellipsePairs D (radius256 D)) D
      (S D) (R D) (S D)).det := by
  exact ellipseIntegerTraceGram_det_pos_of_count
    D (radius256 D) (S D) (R D) (S D)
    (by omega)
    (by change 1 ≤ D/4; omega)
    (by change 1 ≤ D/4/25; omega)
    le_rfl
    (radius256_interpolation_count D hD)

/-- Consequently no logarithm-of-zero or singular-original-Gram
shortcut is permitted in this lower domain. -/
theorem radius256_integer_gram_nonzero (D : Nat)
    (hD : (256 : Nat)^4 ≤ D) :
    (integerRectangularTraceGram
      (ellipsePairs D (radius256 D)) D
      (S D) (R D) (S D)).det ≠ 0 :=
  ne_of_gt (radius256_integer_gram_pos D hD)

/-- Original REAL Gram positivity AND the true original Hadamard
majorant follow from the same unchanged complete source count. -/
theorem radius256_real_gram_hadamard (D : Nat)
    (hD : (256 : Nat)^4 ≤ D) :
    0 < (rectangularTraceGram
        (ellipsePoints D (radius256 D)) (S D) (R D) (S D)).det ∧
      (rectangularTraceGram
        (ellipsePoints D (radius256 D)) (S D) (R D) (S D)).det ≤
        Finset.univ.prod (fun i =>
          rectangularTraceGram
            (ellipsePoints D (radius256 D)) (S D) (R D) (S D) i i) := by
  exact ellipseTraceGram_det_bounds
    D (radius256 D) (S D) (R D) (S D)
    (by omega)
    (by change 1 ≤ D/4; omega)
    (by change 1 ≤ D/4/25; omega)
    le_rfl
    (radius256_interpolation_count D hD)

theorem radius256_rational_margin :
    (51/100 : Real) < (157/50 : Real)*(201523/500000 : Real)^2 := by
  norm_num


end
end TenthDiscriminant.FirstCertificate.Tuned

#print axioms TenthDiscriminant.FirstCertificate.Tuned.radius256_interpolation_count
#print axioms TenthDiscriminant.FirstCertificate.Tuned.radius256_integer_gram_pos
#print axioms TenthDiscriminant.FirstCertificate.Tuned.radius256_integer_gram_nonzero
#print axioms TenthDiscriminant.FirstCertificate.Tuned.radius256_real_gram_hadamard
#print axioms TenthDiscriminant.FirstCertificate.Tuned.radius256_rational_margin
