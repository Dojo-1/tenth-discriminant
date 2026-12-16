import TenthDiscriminant.Phase458OutwardCells
import TenthDiscriminant.Phase457Field200Candidate

/-! Phase459: specialize complementary count estimates to the original
evaluation radius from fourth-root 181. This is a geometry-domain theorem
target, not a smaller class-number-one discriminant theorem. -/
namespace TenthDiscriminant.Phase459
open FirstCertificate FirstCertificate.Tuned Phase408 RadialCutoff
open scoped BigOperators Classical
set_option autoImplicit false
noncomputable section

theorem fourthRoot_ge_181 (D : Nat) (hD : (181 : Nat)^4 ≤ D) :
    (181 : Real) ≤ fourthRoot D := by
  unfold fourthRoot
  apply Real.le_sqrt_of_sq_le
  apply Real.le_sqrt_of_sq_le
  exact_mod_cast (show (181 : Nat)^2^2 ≤ D by omega)

theorem radius_upper_181 (D : Nat) (hD : (181 : Nat)^4 ≤ D) :
    (radius256 D : Real) ≤ (405001/1000000 : Real)*fourthRoot D^3 := by
  have ht := fourthRoot_ge_181 D hD
  have hc : (181 : Real)^3 ≤ fourthRoot D^3 :=
    pow_le_pow_left₀ (by norm_num) ht 3
  have hceil : (radius256 D : Real) < (81/200 : Real)*fourthRoot D^3+1 := by
    unfold radius256
    exact Nat.ceil_lt_add_one (by positivity)
  nlinarith only [hc,hceil]

theorem R_ge_45249_cubes_181 (D : Nat) (hD : (181 : Nat)^4 ≤ D) :
    (45249/1000 : Real)*fourthRoot D^3 ≤ R D := by
  have hi := fourthRoot_identities D
  have ht := fourthRoot_ge_181 D hD
  have hc : (181 : Real)^3 ≤ fourthRoot D^3 :=
    pow_le_pow_left₀ (by norm_num) ht 3
  have hgap : (4/1000 : Real) ≤ fourthRoot D-4*(45249/1000 : Real) := by linarith
  have hm := mul_le_mul_of_nonneg_right hgap (pow_nonneg hi.1 3)
  have hfloor : D ≤ 4*R D+3 := by unfold R envelopeR; omega
  have hf : (D : Real) ≤ 4*(R D : Real)+3 := by exact_mod_cast hfloor
  rw [← hi.2.2] at hf
  nlinarith only [hf,hm,hc]

theorem radius_guards_181 (D : Nat) (hD : (181 : Nat)^4 ≤ D) :
    10 ≤ radius256 D ∧ radius256 D < R D := by
  have ht := fourthRoot_ge_181 D hD
  have hc : (181 : Real)^3 ≤ fourthRoot D^3 :=
    pow_le_pow_left₀ (by norm_num) ht 3
  have hlo : (81/200 : Real)*fourthRoot D^3 ≤ (radius256 D : Real) := by
    unfold radius256
    exact Nat.le_ceil _
  have hu := radius_upper_181 D hD
  have hR := R_ge_45249_cubes_181 D hD
  have h10 : (10 : Real) ≤ radius256 D := by nlinarith only [hlo,hc]
  have hlt : (radius256 D : Real) < R D := by nlinarith only [hu,hR,hc]
  exact ⟨by exact_mod_cast h10, by exact_mod_cast hlt⟩


theorem stronger_dimensions_181 (D : Nat) (hD : (181 : Nat)^4 ≤ D) :
    10000000 ≤ S D ∧ 268000000 ≤ R D ∧
    25*S D ≤ R D ∧ (R D : Real) ≤ (25000003/1000000 : Real)*S D ∧
    1000 ≤ radius256 D ∧ 64*radius256 D ≤ 15*S D := by
  have hs : 10000000 ≤ S D := by unfold S R envelopeR; omega
  have hr : 268000000 ≤ R D := by unfold R envelopeR; omega
  have h25 : 25*S D ≤ R D := by unfold S; omega
  have hf : R D ≤ 25*S D+24 := by unfold S; omega
  have hn : 1000000*R D ≤ 25000003*S D := by omega
  have hnr : (1000000 : Real)*R D ≤ 25000003*S D := by exact_mod_cast hn
  have hK : (R D : Real) ≤ (25000003/1000000 : Real)*S D := by linarith
  let t := fourthRoot D
  have hi := fourthRoot_identities D
  have ht : (181 : Real) ≤ t := fourthRoot_ge_181 D hD
  have ht3 : (181 : Real)^3 ≤ t^3 := pow_le_pow_left₀ (by norm_num) ht 3
  have hlo : (81/200 : Real)*t^3 ≤ (radius256 D : Real) := by
    unfold radius256
    exact Nat.le_ceil _
  have h1000 : (1000 : Real) ≤ radius256 D := by nlinarith only [hlo,ht3]
  have hceil : (radius256 D : Real) ≤ (405001/1000000 : Real)*t^3 :=
    radius_upper_181 D hD
  have hfloor : D ≤ 100*S D+99 := by unfold S R envelopeR; omega
  have hfloorR : (D : Real) ≤ 100*(S D : Real)+99 := by exact_mod_cast hfloor
  have hgap : (1/10 : Real) ≤ 15*t/100-64*(405001/1000000 : Real) := by
    linarith only [ht]
  have hm := mul_le_mul_of_nonneg_right hgap (pow_nonneg (show 0 ≤ t by linarith) 3)
  have he : t^4 = (D : Real) := hi.2.2
  have hrad : (64 : Real)*radius256 D ≤ 15*S D := by
    rw [← he] at hfloorR
    nlinarith only [hm,hceil,hfloorR,ht3]
  exact ⟨hs,hr,h25,hK,by exact_mod_cast h1000,by exact_mod_cast hrad⟩


theorem count_le_sharp_181 (D : Nat) (hD : (181 : Nat)^4 ≤ D) :
    ellipsePaddedUpperCount D (radius256 D) (ellipseVerticalBound D (radius256 D)) ≤
      (51999/100000 : Real)*(D : Real) := by
  let t := fourthRoot D
  let a : Real := 405001/1000000
  have hi := fourthRoot_identities D
  have ht : (181 : Real) ≤ t := fourthRoot_ge_181 D hD
  have htpos : 0 < t := by linarith
  have ht2 : 0 < t^2 := pow_pos htpos 2
  have hu : (radius256 D : Real) ≤ a*t^3 := radius_upper_181 D hD
  have hru : (radius256 D : Real)^2 ≤ (a*t^3)^2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hu 2
  have hpi : Real.pi ≤ (22/7 : Real) := by
    have h := Real.pi_lt_d20
    linarith
  have hp := mul_le_mul_of_nonneg_right hpi (sq_nonneg (radius256 D : Real))
  have hpi2 := mul_le_mul_of_nonneg_left hru (by norm_num : (0 : Real) ≤ 22/7)
  have hy : (ellipseVerticalBound D (radius256 D) : Real) ≤
      (radius256 D : Real)/Real.sqrt D := by
    unfold ellipseVerticalBound
    exact Nat.floor_le (by positivity)
  have hsqrt : Real.sqrt D = t^2 := hi.2.1.symm
  rw [hsqrt] at hy
  have hy2 := (le_div_iff₀ ht2).mp hy
  have ht6 : t^4*t^2=t^6 := by ring
  have hd : (D : Real)=t^4 := hi.2.2.symm
  have hsmall1 : 181*t^5 ≤ t^6 := by
    have h := mul_le_mul_of_nonneg_right ht (pow_nonneg htpos.le 5)
    nlinarith only [h]
  have hsmall3 : (181 : Real)^3*t^3 ≤ t^6 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : Real) ≤ 181) ht 3
    have hm := mul_le_mul_of_nonneg_right h (pow_nonneg htpos.le 3)
    nlinarith only [hm]
  have hsmall4 : (181 : Real)^4*t^2 ≤ t^6 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : Real) ≤ 181) ht 4
    have hm := mul_le_mul_of_nonneg_right h (pow_nonneg htpos.le 2)
    nlinarith only [hm]
  have haxis := mul_le_mul_of_nonneg_right hu (sq_nonneg t)
  unfold ellipsePaddedUpperCount
  push_cast
  rw [hsqrt,hd]
  apply (mul_le_mul_iff_of_pos_right ht2).mp
  rw [add_mul,add_mul,div_mul_cancel₀ _ ht2.ne']
  dsimp only [a] at hu hpi2 haxis
  nlinarith only [hp,hpi2,hy2,hu,haxis,hsmall1,hsmall3,hsmall4]


/-- New outward-cell lower, valid uniformly on the old radius chart
already from fourth-root 181. No field or arithmetic premise. -/
theorem oldRadius_count_lower_181 (D : Nat) (hD : (181 : Nat)^4 ≤ D) :
    (5108/10000 : Real)*(D : Real) ≤ ((ellipsePairs D (radius256 D)).card : Real) := by
  let t := fourthRoot D
  let rho := radius256 D
  let Y := ellipseVerticalBound D rho
  let C := (ellipsePairs D rho).card
  have hi := fourthRoot_identities D
  have ht : (181 : Real) ≤ t := fourthRoot_ge_181 D hD
  have htpos : 0 < t := by linarith
  have ht2 : 0 < t^2 := pow_pos htpos 2
  have hD0 : 0 < D := by omega
  have hrlo : (81/200 : Real)*t^3 ≤ (rho : Real) := by
    change (81/200 : Real)*fourthRoot D^3 ≤ (radius256 D : Real)
    unfold radius256
    exact Nat.le_ceil _
  have hrhi : (rho : Real) ≤ (405001/1000000 : Real)*t^3 :=
    radius_upper_181 D hD
  have hrr := pow_le_pow_left₀ (show 0 ≤ (81/200 : Real)*t^3 by positivity) hrlo 2
  have hpi : (314159/100000 : Real) ≤ Real.pi := by
    linarith only [Real.pi_gt_d20]
  have hp := mul_le_mul_of_nonneg_right hpi (sq_nonneg (rho : Real))
  have hp2 := mul_le_mul_of_nonneg_left hrr (by norm_num : (0 : Real) ≤ 314159/100000)
  have hmain : (314159/100000 : Real)*(81/200)^2*t^6 ≤ Real.pi*(rho : Real)^2 := by
    nlinarith only [hp,hp2]
  have hy : (Y : Real) ≤ (rho : Real)/Real.sqrt D := by
    unfold Y ellipseVerticalBound
    exact Nat.floor_le (by positivity)
  have hsqrt : Real.sqrt D = t^2 := hi.2.1.symm
  rw [hsqrt] at hy
  have hy2 := (le_div_iff₀ ht2).mp hy
  have haxis := mul_le_mul_of_nonneg_right hrhi (sq_nonneg t)
  have hsmall1 : 181*t^5 ≤ t^6 := by
    have h := mul_le_mul_of_nonneg_right ht (pow_nonneg htpos.le 5)
    nlinarith only [h]
  have hsmall3 : (181 : Real)^3*t^3 ≤ t^6 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : Real) ≤ 181) ht 3
    have hm := mul_le_mul_of_nonneg_right h (pow_nonneg htpos.le 3)
    nlinarith only [hm]
  have hsmall4 : (181 : Real)^4*t^2 ≤ t^6 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : Real) ≤ 181) ht 4
    have hm := mul_le_mul_of_nonneg_right h (pow_nonneg htpos.le 2)
    nlinarith only [hm]
  have harea := Phase458.outward_area_lower D rho hD0
  push_cast at harea
  rw [hsqrt] at harea
  change Real.pi*(rho : Real)^2 ≤
    ((C : Real)+2*(rho : Real)+2*(Y : Real)+3)*t^2 at harea
  have hnum : (5108/10000 : Real)*t^6 ≤ (C : Real)*t^2 := by
    nlinarith only [hmain,harea,haxis,hy2,hrhi,hsmall1,hsmall3,hsmall4]
  have hd : (D : Real)=t^4 := hi.2.2.symm
  change (5108/10000 : Real)*(D : Real) ≤ (C : Real)
  rw [hd]
  apply (mul_le_mul_iff_of_pos_right ht2).mp
  convert hnum using 1 <;> ring

/-- Both genuine source-count obligations, with a stricter lower than
the interpolation theorem requires. The padded upper remains sufficient. -/
theorem oldRadius_capacity_181 (D : Nat) (hD : (181 : Nat)^4 ≤ D) :
    2*R D+S D < (ellipsePairs D (radius256 D)).card ∧
    (ellipsePairs D (radius256 D)).card ≤ 52*S D := by
  let C := (ellipsePairs D (radius256 D)).card
  have hD0 : 0 < D := by omega
  have hDp : (0 : Real) < D := by exact_mod_cast hD0
  have hlo := oldRadius_count_lower_181 D hD
  have hupper := (ellipsePairs_card_le_padded_upper_count D D (radius256 D)
    (ellipseVerticalBound D (radius256 D)) hD0 le_rfl le_rfl).trans
      (count_le_sharp_181 D hD)
  have hrnat : 4*R D ≤ D := by unfold R envelopeR; omega
  have hsnat : 25*S D ≤ R D := by unfold S; omega
  have hr : (4 : Real)*(R D : Real) ≤ D := by exact_mod_cast hrnat
  have hs : (25 : Real)*(S D : Real) ≤ R D := by exact_mod_cast hsnat
  have hfloor : D ≤ 100*S D+99 := by unfold S R envelopeR; omega
  have hf : (D : Real) ≤ 100*(S D : Real)+99 := by exact_mod_cast hfloor
  have hS0 := (stronger_dimensions_181 D hD).1
  have hS : (10000000 : Real) ≤ S D := by exact_mod_cast hS0
  have hlt : (2 : Real)*(R D : Real)+(S D : Real) < (C : Real) := by
    dsimp [C]
    linarith only [hlo,hr,hs,hDp]
  have hle : (C : Real) ≤ 52*(S D : Real) := by
    dsimp [C]
    linarith only [hupper,hf,hS]
  exact ⟨by exact_mod_cast hlt,by exact_mod_cast hle⟩

/-- The actual old-radius integer trace Gram is positive on the wider
geometry domain, with no class-number-one assumption. -/
theorem oldRadius_gram_pos_181 (D : Nat) (hD : (181 : Nat)^4 ≤ D) :
    0 < (integerRectangularTraceGram
      (ellipsePairs D (radius256 D)) D (S D) (R D) (S D)).det := by
  have hc := (oldRadius_capacity_181 D hD).1
  exact ellipseIntegerTraceGram_det_pos_of_count
    D (radius256 D) (S D) (R D) (S D)
    (by omega)
    (by change 1 ≤ D/4; omega)
    (by change 1 ≤ D/4/25; omega)
    le_rfl
    (by omega)

/-- Delayed long-sector activation under the new 15/64 radius guard.
This is the guard for a future geometric budget, not that budget itself. -/
theorem long_activation_181 (D r : Nat) (hD : (181 : Nat)^4 ≤ D)
    (hr : 79*S D ≤ 64*r) :
    radius256 D+S D ≤ r := by
  have h := (stronger_dimensions_181 D hD).2.2.2.2.2
  omega

end
end TenthDiscriminant.Phase459

#print axioms TenthDiscriminant.Phase459.oldRadius_count_lower_181
#print axioms TenthDiscriminant.Phase459.oldRadius_capacity_181
#print axioms TenthDiscriminant.Phase459.oldRadius_gram_pos_181
#print axioms TenthDiscriminant.Phase459.long_activation_181
#audit_namespace TenthDiscriminant.Phase459
