import TenthDiscriminant.Phase408UniformColumnGain
import TenthDiscriminant.Phase455Arithmetic200
import TenthDiscriminant.AxiomAudit

/-! Phase456: independently re-establish the original source's guards on the
200^4 domain. New radius200, unchanged R, S, ellipse construction, ordinary jets,
trace metric and arithmetic production mass. This is not a new field
theorem until the exact source lower and upper have been composed. -/
namespace TenthDiscriminant.Phase456
set_option autoImplicit false
noncomputable section

theorem log_radius200_factor :
    Real.log (405501/1000000 : Real) ≤ -9026/10000 := by
  have hc : checkPositiveLogBounds 8 (1000000/405501) 1
      (9026/10000) (9027/10000) = true := by
    norm_num [checkPositiveLogBounds, binaryLogLowerRat,
      binaryLogUpperRat, oddLogPrefixRat, oddLogRemainderRat, Finset.sum_range_succ]
  have h := checkPositiveLogBounds_sound 8 (1000000/405501) 1
      (9026/10000) (9027/10000) hc
  push_cast at h
  have he : (405501/1000000 : Real) = (1000000/405501 : Real)⁻¹ := by norm_num
  rw [he, Real.log_inv]
  linarith [h.1]

theorem log_floor_from_200 (D : Nat) (hD : (200 : Nat)^4 ≤ D) :
    (211932/10000 : Real) ≤ Real.log (D : Real) := by
  have hc : checkPositiveLogBounds 8 (1600000000 : Rat) 30
      (211932/10000) (211933/10000) = true := by
    norm_num [checkPositiveLogBounds,binaryLogLowerRat,binaryLogUpperRat,
      oddLogPrefixRat,oddLogRemainderRat,Finset.sum_range_succ]
  have h := checkPositiveLogBounds_sound 8 (1600000000 : Rat) 30
    (211932/10000) (211933/10000) hc
  norm_num at h
  have hn : (1600000000 : Nat) ≤ D := by omega
  have hR : (1600000000 : Real) ≤ D := by exact_mod_cast hn
  have hh := h.1.trans (Real.log_le_log (by norm_num) hR)
  linarith only [hh]

end
end TenthDiscriminant.Phase456

namespace TenthDiscriminant.FirstCertificate.Tuned
open TenthDiscriminant.Phase408 TenthDiscriminant.Phase456
open TenthDiscriminant.RadialCutoff
set_option autoImplicit false
noncomputable section

/-- New evaluation radius. Both source envelopes must use this value. -/
def radius200 (D : Nat) : Nat := ⌈(811/2000 : Real)*fourthRoot D^3⌉₊

theorem dimensions_200 (D : Nat) (hD : (200 : Nat)^4 ≤ D) :
    100000000 ≤ R D ∧ 500000 ≤ S D ∧ 10*R D ≤ 251*S D ∧
    R D ≤ 10000*S D ∧ (D : Real)/5 ≤ R D ∧
    (R D : Real) ≤ (D : Real)/4 ∧ (S D : Real) ≤ (R D : Real)/25 := by
  have hlo : D ≤ 5*(D/4) := by omega
  have hhi : 4*(D/4) ≤ D := by omega
  have hs : 25*((D/4)/25) ≤ D/4 := by omega
  refine ⟨by unfold R envelopeR; omega, by unfold S R envelopeR; omega,
    by unfold S R envelopeR; omega, by unfold S R envelopeR; omega, ?_, ?_, ?_⟩
  · have h : (D : Real) ≤ 5*(D/4 : Nat) := by exact_mod_cast hlo
    change (D : Real)/5 ≤ (D/4 : Nat)
    linarith
  · have h : 4*((D/4 : Nat) : Real) ≤ D := by exact_mod_cast hhi
    change ((D/4 : Nat) : Real) ≤ (D : Real)/4
    linarith
  · have h : 25*(((D/4)/25 : Nat) : Real) ≤ (D/4 : Nat) := by exact_mod_cast hs
    change (((D/4)/25 : Nat) : Real) ≤ ((D/4 : Nat) : Real)/25
    linarith

theorem aspect_ratio_sharp_200 (D : Nat) (hD : (200 : Nat)^4 ≤ D) :
    (R D : Real) ≤ (250001/10000 : Real)*S D := by
  have hd := dimensions_200 D hD
  have hfloor : R D ≤ 25*S D+24 := by unfold S; omega
  have hnat : 10000*R D ≤ 250001*S D := by omega
  have h : (10000 : Real)*R D ≤ 250001*S D := by exact_mod_cast hnat
  linarith

theorem log_R_bounds_sharp_200 (D : Nat) (hD : (200 : Nat)^4 ≤ D) :
    Real.log D-13863/10000 ≤ Real.log (R D) ∧
    Real.log (R D) ≤ Real.log D-13862/10000 := by
  have hd := dimensions_200 D hD
  have hp : (0 : Real) < D := by exact_mod_cast (show 0<D by omega)
  have hr : (0 : Real) < R D := by exact_mod_cast (show 0<R D by omega)
  have hlarge : (100000000 : Real) ≤ R D := by exact_mod_cast hd.1
  have h4 : Real.log (4 : Real) = 2*Real.log 2 := by
    have he : (4 : Real) = 2^2 := by norm_num
    rw [he, Real.log_pow]
    norm_num
  have hfloor : D ≤ 4*R D+3 := by unfold R envelopeR; omega
  have hfloorR : (D : Real) ≤ 4*(R D : Real)+3 := by exact_mod_cast hfloor
  have hfrac : (D : Real)/(4*(R D : Real)) ≤ 1+1/1000000 := by
    apply (div_le_iff₀ (by positivity : 0 < 4*(R D : Real))).2
    linarith
  have hlog := Real.log_le_sub_one_of_pos
      (div_pos hp (by positivity : 0 < 4*(R D : Real)))
  rw [Real.log_div hp.ne' (by positivity : 4*(R D : Real) ≠ 0),
      Real.log_mul (by norm_num : (4 : Real) ≠ 0) hr.ne', h4] at hlog
  constructor
  · linarith only [hlog, hfrac, log_two_sharp.2]
  · have hh := Real.log_le_log hr hd.2.2.2.2.2.1
    rw [Real.log_div hp.ne' (by norm_num : (4 : Real) ≠ 0), h4] at hh
    linarith only [hh, TenthDiscriminant.log_two_rational_control.1]

theorem fourthRoot_ge_200 (D : Nat) (hD : (200 : Nat)^4 ≤ D) :
    (200 : Real) ≤ fourthRoot D := by
  unfold fourthRoot
  apply Real.le_sqrt_of_sq_le
  apply Real.le_sqrt_of_sq_le
  exact_mod_cast (show (200 : Nat)^2^2 ≤ D by omega)

theorem radius_upper_200 (D : Nat) (hD : (200 : Nat)^4 ≤ D) :
    (radius200 D : Real) ≤ (405501/1000000 : Real)*fourthRoot D^3 := by
  have ht := fourthRoot_ge_200 D hD
  have hc : (200 : Real)^3 ≤ fourthRoot D^3 :=
    pow_le_pow_left₀ (by norm_num) ht 3
  have hceil : (radius200 D : Real) < (811/2000 : Real)*fourthRoot D^3+1 := by
    unfold radius200
    exact Nat.ceil_lt_add_one (by positivity)
  nlinarith only [hc,hceil]

theorem R_ge_49999_cubes_200 (D : Nat) (hD : (200 : Nat)^4 ≤ D) :
    (49999/1000 : Real)*fourthRoot D^3 ≤ R D := by
  have hi := fourthRoot_identities D
  have ht := fourthRoot_ge_200 D hD
  have hc : (200 : Real)^3 ≤ fourthRoot D^3 :=
    pow_le_pow_left₀ (by norm_num) ht 3
  have hgap : (4/1000 : Real) ≤ fourthRoot D-4*(49999/1000 : Real) := by linarith
  have hm := mul_le_mul_of_nonneg_right hgap (pow_nonneg hi.1 3)
  have hfloor : D ≤ 4*R D+3 := by unfold R envelopeR; omega
  have hf : (D : Real) ≤ 4*(R D : Real)+3 := by exact_mod_cast hfloor
  rw [← hi.2.2] at hf
  nlinarith only [hf,hm,hc]

theorem radius_guards_200 (D : Nat) (hD : (200 : Nat)^4 ≤ D) :
    10 ≤ radius200 D ∧ radius200 D < R D := by
  have ht := fourthRoot_ge_200 D hD
  have hc : (200 : Real)^3 ≤ fourthRoot D^3 :=
    pow_le_pow_left₀ (by norm_num) ht 3
  have hlo : (811/2000 : Real)*fourthRoot D^3 ≤ (radius200 D : Real) := by
    unfold radius200
    exact Nat.le_ceil _
  have hu := radius_upper_200 D hD
  have hR := R_ge_49999_cubes_200 D hD
  have h10 : (10 : Real) ≤ radius200 D := by nlinarith only [hlo,hc]
  have hlt : (radius200 D : Real) < R D := by nlinarith only [hu,hR,hc]
  exact ⟨by exact_mod_cast h10, by exact_mod_cast hlt⟩

theorem log_radius_upper_200 (D : Nat) (hD : (200 : Nat)^4 ≤ D) :
    Real.log (radius200 D) ≤ (3/4 : Real)*Real.log D-9026/10000 := by
  have hi := fourthRoot_identities D
  have ht := fourthRoot_ge_200 D hD
  have htpos : 0 < fourthRoot D := by linarith
  have hthin : (0 : Real) < radius200 D := by
    exact_mod_cast (show 0 < radius200 D by
      have h := (radius_guards_200 D hD).1
      omega)
  have h := Real.log_le_log hthin (radius_upper_200 D hD)
  rw [Real.log_mul (by norm_num : (405501/1000000 : Real) ≠ 0)
      (pow_ne_zero _ htpos.ne'),Real.log_pow] at h
  have hroot : 4*Real.log (fourthRoot D) = Real.log D := by
    have hh := congrArg Real.log hi.2.2
    rw [Real.log_pow] at hh
    simpa only [Nat.cast_ofNat] using hh
  norm_num only [Nat.cast_ofNat] at h
  linarith [log_radius200_factor]

theorem log_over_R_sharp_200 (D : Nat) (hD : (200 : Nat)^4 ≤ D) :
    Real.log D/(R D : Real) ≤ 1/1000000 := by
  have hi := fourthRoot_identities D
  have ht := fourthRoot_ge_200 D hD
  have htpos : 0 < fourthRoot D := by linarith
  have hR := R_ge_49999_cubes_200 D hD
  have hRp : (0 : Real) < R D := by
    have hd := dimensions_200 D hD
    exact_mod_cast (show 0 < R D by omega)
  have h2 : (200 : Real)^2 ≤ fourthRoot D^2 :=
    pow_le_pow_left₀ (by norm_num) ht 2
  have hsq : (4/3 : Real) ≤ (49999/1000000000 : Real)*fourthRoot D^2 := by
    nlinarith only [h2]
  have hm := mul_le_mul_of_nonneg_right hsq htpos.le
  have hLquarter := Real.log_le_sub_one_of_pos
    (div_pos htpos (by norm_num : (0 : Real) < 4))
  rw [Real.log_div htpos.ne' (by norm_num : (4 : Real) ≠ 0)] at hLquarter
  have hlog4 : Real.log (4 : Real) = 2*Real.log 2 := by
    have hh : (4 : Real) = 2^2 := by norm_num
    rw [hh,Real.log_pow]
    norm_num
  have hL : Real.log (fourthRoot D) ≤ fourthRoot D/3 := by
    linarith only [hLquarter,hlog4,log_two_sharp.2,ht]
  have he : 4*Real.log (fourthRoot D) = Real.log D := by
    have hh := congrArg Real.log hi.2.2
    rw [Real.log_pow] at hh
    simpa only [Nat.cast_ofNat] using hh
  apply (div_le_iff₀ hRp).2
  nlinarith only [hL,he,hm,hR]


theorem stronger_dimensions_200 (D : Nat) (hD : (200 : Nat)^4 ≤ D) :
    16000000 ≤ S D ∧ 400000000 ≤ R D ∧
    25*S D ≤ R D ∧ (R D : Real) ≤ (25000002/1000000 : Real)*S D ∧
    1000 ≤ radius200 D ∧ 64*radius200 D ≤ 13*S D := by
  have hs : 16000000 ≤ S D := by unfold S R envelopeR; omega
  have hr : 400000000 ≤ R D := by unfold R envelopeR; omega
  have h25 : 25*S D ≤ R D := by unfold S; omega
  have hf : R D ≤ 25*S D+24 := by unfold S; omega
  have hn : 1000000*R D ≤ 25000002*S D := by omega
  have hnr : (1000000 : Real)*R D ≤ 25000002*S D := by exact_mod_cast hn
  have hK : (R D : Real) ≤ (25000002/1000000 : Real)*S D := by linarith
  let t := fourthRoot D
  have hi := fourthRoot_identities D
  have ht : (200 : Real) ≤ t := fourthRoot_ge_200 D hD
  have ht3 : (200 : Real)^3 ≤ t^3 := pow_le_pow_left₀ (by norm_num) ht 3
  have hlo : (811/2000 : Real)*t^3 ≤ (radius200 D : Real) := by
    unfold radius200
    exact Nat.le_ceil _
  have h1000 : (1000 : Real) ≤ radius200 D := by nlinarith only [hlo,ht3]
  have hceil : (radius200 D : Real) ≤ (405501/1000000 : Real)*t^3 :=
    radius_upper_200 D hD
  have hfloor : D ≤ 100*S D+99 := by unfold S R envelopeR; omega
  have hfloorR : (D : Real) ≤ 100*(S D : Real)+99 := by exact_mod_cast hfloor
  have hgap : (1/25 : Real) ≤ 13*t/100-64*(405501/1000000 : Real) := by
    linarith only [ht]
  have hm := mul_le_mul_of_nonneg_right hgap (pow_nonneg (show 0 ≤ t by linarith) 3)
  have he : t^4 = (D : Real) := hi.2.2
  have hrad : (64 : Real)*radius200 D ≤ 13*S D := by
    rw [← he] at hfloorR
    nlinarith only [hm,hceil,hfloorR,ht3]
  exact ⟨hs,hr,h25,hK,by exact_mod_cast h1000,by exact_mod_cast hrad⟩

private theorem cell_error_le_200 (t : Real) (ht : 200 ≤ t) :
    (1+t^2)/2 ≤ (2501/1000000 : Real)*t^3 := by
  have hs : (40000 : Real) ≤ t^2 := by
    have hm : 0 ≤ (t-200)*(t+200) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith only [hm]
  have hm : 0 ≤ (t-200)*t^2 :=
    mul_nonneg (by linarith) (sq_nonneg t)
  nlinarith only [hs,hm]

/-- All constants are rational, and the strict margin is positive.
The rational margin is strictly positive. -/
private theorem rational_cell_gap_200 (t : Real) (ht : 0 < t) :
    (51/100 : Real)*t^6 <
      (314159/100000 : Real)*((402999/1000000 : Real)*t^3)^2 := by
  have h6 : 0 < t^6 := pow_pos ht 6
  nlinarith only [h6]

/-- An exact uniform ORIGINAL-SOURCE geometric theorem.
No change of Q, full row family, ordinary Z derivatives or trace. -/
theorem radius200_interpolation_count_200 (D : Nat)
    (hD : (200 : Nat)^4 ≤ D) :
    2*(R D-1)+(S D-1) <
      (ellipsePairs D (radius200 D)).card := by
  let t : Real := fourthRoot D
  let rr : Real := radius200 D
  let delta : Real := (1+Real.sqrt D)/2
  let mm : Real := (402999/1000000 : Real)*t^3
  have hi := fourthRoot_identities D
  have ht : (200 : Real) ≤ t := fourthRoot_ge_200 D hD
  have htpos : 0 < t := by linarith
  have ht2pos : 0 < t^2 := pow_pos htpos 2
  have hDpos : 0 < D := by omega
  have hceil : (811/2000 : Real)*t^3 ≤ rr := by
    change (811/2000 : Real)*fourthRoot D^3 ≤ (radius200 D : Real)
    unfold radius200
    exact Nat.le_ceil _
  have herror : delta ≤ (2501/1000000 : Real)*t^3 := by
    dsimp [delta,t]
    rw [← hi.2.1]
    exact cell_error_le_200 (fourthRoot D)
      (fourthRoot_ge_200 D hD)
  have hmpos : 0 ≤ mm := by
    dsimp [mm]
    positivity
  have hside : mm ≤ rr-delta := by
    dsimp [mm]
    linarith [hceil,herror]
  have hsidenonneg : 0 ≤ rr-delta := le_trans hmpos hside
  have hrho : (1+Real.sqrt D)/2 ≤ (radius200 D : Real) := by
    dsimp [rr,delta] at hsidenonneg
    linarith
  have harea := ellipsePairs_cell_area_bound
    D (radius200 D) hDpos hrho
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
  have hpi : (314159/100000 : Real) < Real.pi := by
    have hh := Real.pi_gt_d20
    linarith only [hh]
  have hbound :
      ((2*R D+S D : Nat) : Real)*t^2 <
        ((ellipsePairs D (radius200 D)).card : Real)*t^2 := by
    calc
      ((2*R D+S D : Nat) : Real)*t^2 ≤
          ((51/100 : Real)*(D : Real))*t^2 :=
        mul_le_mul_of_nonneg_right hq (sq_nonneg t)
      _ = (51/100 : Real)*t^6 := by
        dsimp [t]
        rw [← hi.2.2]
        ring
      _ < (314159/100000 : Real)*mm^2 := by
        exact rational_cell_gap_200 t htpos
      _ ≤ Real.pi*mm^2 := by
        exact mul_le_mul_of_nonneg_right
          (le_of_lt hpi) (sq_nonneg mm)
      _ ≤ Real.pi*(rr-delta)^2 := by
        exact mul_le_mul_of_nonneg_left hsq Real.pi_pos.le
      _ ≤ ((ellipsePairs D (radius200 D)).card : Real)*t^2 := by
        simpa only [rr,delta,t,← hi.2.1] using harea
  have hcast :
      ((2*R D+S D : Nat) : Real) <
        ((ellipsePairs D (radius200 D)).card : Real) :=
    (mul_lt_mul_right ht2pos).mp hbound
  have hnat : 2*R D+S D <
      (ellipsePairs D (radius200 D)).card := by
    exact_mod_cast hcast
  omega

/-- Full original integer ordinary-Z-jet Gram is strictly positive.
This is not positivity of a selected minor or a modified Gram. -/
theorem radius200_integer_gram_pos_200 (D : Nat)
    (hD : (200 : Nat)^4 ≤ D) :
    0 < (integerRectangularTraceGram
      (ellipsePairs D (radius200 D)) D
      (S D) (R D) (S D)).det := by
  exact ellipseIntegerTraceGram_det_pos_of_count
    D (radius200 D) (S D) (R D) (S D)
    (by omega)
    (by change 1 ≤ D/4; omega)
    (by change 1 ≤ D/4/25; omega)
    le_rfl
    (radius200_interpolation_count_200 D hD)


theorem count_le_sharp_200 (D : Nat) (hD : (200 : Nat)^4 ≤ D) :
    ellipsePaddedUpperCount D (radius200 D) (ellipseVerticalBound D (radius200 D)) ≤
      (521/1000 : Real)*(D : Real) := by
  let t := fourthRoot D
  let a : Real := 405501/1000000
  have hi := fourthRoot_identities D
  have ht : (200 : Real) ≤ t := fourthRoot_ge_200 D hD
  have htpos : 0 < t := by linarith
  have ht2 : 0 < t^2 := pow_pos htpos 2
  have hu : (radius200 D : Real) ≤ a*t^3 := radius_upper_200 D hD
  have hru : (radius200 D : Real)^2 ≤ (a*t^3)^2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hu 2
  have hpi : Real.pi ≤ (22/7 : Real) := by
    have h := Real.pi_lt_d20
    linarith
  have hp := mul_le_mul_of_nonneg_right hpi (sq_nonneg (radius200 D : Real))
  have hpi2 := mul_le_mul_of_nonneg_left hru (by norm_num : (0 : Real) ≤ 22/7)
  have hy : (ellipseVerticalBound D (radius200 D) : Real) ≤
      (radius200 D : Real)/Real.sqrt D := by
    unfold ellipseVerticalBound
    exact Nat.floor_le (by positivity)
  have hsqrt : Real.sqrt D = t^2 := hi.2.1.symm
  rw [hsqrt] at hy
  have hy2 := (le_div_iff₀ ht2).mp hy
  have ht6 : t^4*t^2=t^6 := by ring
  have hd : (D : Real)=t^4 := hi.2.2.symm
  have hsmall1 : 200*t^5 ≤ t^6 := by
    have h := mul_le_mul_of_nonneg_right ht (pow_nonneg htpos.le 5)
    nlinarith only [h]
  have hsmall3 : (200 : Real)^3*t^3 ≤ t^6 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : Real) ≤ 200) ht 3
    have hm := mul_le_mul_of_nonneg_right h (pow_nonneg htpos.le 3)
    nlinarith only [hm]
  have hsmall4 : (200 : Real)^4*t^2 ≤ t^6 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : Real) ≤ 200) ht 4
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

theorem count_le_200 (D : Nat) (hD : (200 : Nat)^4 ≤ D) :
    ellipsePaddedUpperCount D (radius200 D) (ellipseVerticalBound D (radius200 D)) ≤
      4*(D : Real) := by
  have h := count_le_sharp_200 D hD
  have hD0 : (0 : Real) ≤ D := by exact_mod_cast Nat.zero_le D
  linarith only [h,hD0]

theorem log_ratio_bounds_200 (D : Nat) (hD : (200 : Nat)^4 ≤ D) :
    0 ≤ Real.log ((R D : Real)/radius200 D) ∧
    Real.log ((R D : Real)/radius200 D) ≤ Real.log D := by
  have hthin : 0 < radius200 D := by
    have h := (radius_guards_200 D hD).1
    omega
  have hr := (radius_guards_200 D hD).2
  have hp : (0 : Real) < radius200 D := by exact_mod_cast hthin
  have hRp : (0 : Real) < R D := by exact_mod_cast (lt_trans hthin hr)
  have hlr := (log_R_bounds_sharp_200 D hD).2
  have hlp : 0 ≤ Real.log (radius200 D) :=
    Real.log_nonneg (by exact_mod_cast hthin)
  have hratio : (1 : Real) ≤ (R D : Real)/radius200 D := by
    apply (le_div_iff₀ hp).2
    simpa only [one_mul] using
      (show (radius200 D : Real) ≤ R D by exact_mod_cast hr.le)
  refine ⟨Real.log_nonneg hratio,?_⟩
  rw [Real.log_div hRp.ne' hp.ne']
  linarith

theorem count_log_error_200 (D : Nat) (hD : (200 : Nat)^4 ≤ D) :
    Real.log (2*(4*(D : Real))*S D)/(R D : Real) ≤ 3/1000000 := by
  have hd := dimensions_200 D hD
  have hr : (0 : Real) < R D := by
    exact_mod_cast (show 0 < R D by omega)
  have hs : (0 : Real) < S D := by
    exact_mod_cast (show 0 < S D by omega)
  have hdp : (0 : Real) < D := by exact_mod_cast (show 0 < D by omega)
  have hS : (S D : Real) ≤ D := by
    linarith [hd.2.2.2.2.2.1,hd.2.2.2.2.2.2]
  have harg : 2*(4*(D : Real))*S D ≤ 8*(D : Real)^2 := by
    nlinarith [mul_le_mul_of_nonneg_left hS hdp.le]
  have hl := Real.log_le_log
    (by positivity : 0 < 2*(4*(D : Real))*S D) harg
  rw [Real.log_mul (by norm_num : (8 : Real) ≠ 0)
    (pow_ne_zero _ hdp.ne'),Real.log_pow] at hl
  have h8 : Real.log (8 : Real) ≤ 3 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : Real) < 2)
    have he : (8 : Real)=2^3 := by norm_num
    rw [he,Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith
  have hlog := (div_le_iff₀ hr).mp (log_over_R_sharp_200 D hD)
  have hR : (100000000 : Real) ≤ R D := by exact_mod_cast hd.1
  apply (div_le_iff₀ hr).2
  norm_num only [Nat.cast_ofNat] at hl
  linarith only [hl,h8,hlog,hR]

theorem endpoint_error_200 (D : Nat) (hD : (200 : Nat)^4 ≤ D) :
    2*((S D : Real)-1)/(R D : Real)^2*
      (radius200 D+Real.log ((R D : Real)/radius200 D)) ≤ 66/100000 := by
  have hd := dimensions_200 D hD
  have hr : (0 : Real) < R D := by exact_mod_cast (show 0 < R D by omega)
  have hs : (0 : Real) ≤ (S D : Real)-1 := by
    have h : (500000 : Real) ≤ S D := by exact_mod_cast hd.2.1
    linarith
  have hratio := log_ratio_bounds_200 D hD
  have hu := radius_upper_200 D hD
  have hcube := R_ge_49999_cubes_200 D hD
  have hnonneg : 0 ≤ fourthRoot D^3 :=
    pow_nonneg (fourthRoot_identities D).1 3
  have hrad : (radius200 D : Real) ≤ (812/100000 : Real)*R D := by
    nlinarith only [hu,hcube,hnonneg]
  have hlog := (div_le_iff₀ hr).mp (log_over_R_sharp_200 D hD)
  have hc : 2*((S D : Real)-1) ≤ (2/25 : Real)*R D := by
    linarith [hd.2.2.2.2.2.2]
  have hpos : 0 ≤ (radius200 D : Real)+Real.log ((R D : Real)/radius200 D) :=
    add_nonneg (Nat.cast_nonneg _) hratio.1
  have hm := mul_le_mul_of_nonneg_right hc hpos
  have hsbound : (radius200 D : Real)+Real.log ((R D : Real)/radius200 D) ≤
      (8121/1000000 : Real)*R D := by linarith
  have he := mul_le_mul_of_nonneg_left hsbound hr.le
  have hdiv : 2*((S D : Real)-1)*
      (radius200 D+Real.log ((R D : Real)/radius200 D))/(R D : Real)^2 ≤
      66/100000 := by
    apply (div_le_iff₀ (sq_pos_of_pos hr)).2
    nlinarith only [hm,he,sq_nonneg (R D : Real)]
  convert hdiv using 1
  ring

theorem normalized_upper_200 (D : Nat) (hD : (200 : Nat)^4 ≤ D) :
    enderUpperB (R D) (S D) (S D) (radius200 D)
      (4*(D : Real))/comparisonScale (R D) (S D) ≤
      (4/5 : Real)*Real.log D-10567/10000 := by
  have hd := dimensions_200 D hD
  have hRn : 0 < R D := by omega
  have hSn : 1 ≤ S D := by omega
  have hr : (0 : Real) < R D := by exact_mod_cast hRn
  have hs : (0 : Real) ≤ S D := Nat.cast_nonneg _
  rw [upperB_normalized _ _ _ _ hRn hSn (by have h := (radius_guards_200 D hD).1; omega)]
  have hfirst := count_log_error_200 D hD
  have hend := endpoint_error_200 D hD
  have hu := TenthDiscriminant.Phase456.log_floor_from_200 D hD
  have hlogR := (log_R_bounds_sharp_200 D hD).2
  have hlogrho := log_radius_upper_200 D hD
  have hx : (S D : Real)/R D ≤ 1/25 :=
    (div_le_iff₀ hr).2 (by linarith [hd.2.2.2.2.2.2])
  have hx0 : (0 : Real) ≤ (S D : Real)/R D := by positivity
  have ha : 0 ≤ 1-(S D : Real)/R D := by linarith
  have hrad := mul_le_mul_of_nonneg_left hlogrho ha
  have hcoef : (0 : Real) ≤ 2*((S D : Real)-1)/R D := by
    apply div_nonneg _ hr.le
    have h : (1 : Real) ≤ S D := by exact_mod_cast hSn
    linarith
  have hRlog := mul_le_mul_of_nonneg_left
    (sub_le_sub_right hlogR 1) hcoef
  have hdrop : 2*((S D : Real)-1)/R D*
      (Real.log D-13862/10000-1) ≤
      2*((S D : Real)/R D)*(Real.log D-23862/10000) := by
    have he : 2*((S D : Real)-1)/R D ≤
        2*((S D : Real)/R D) := by
      apply (div_le_iff₀ hr).2
      field_simp
    have hm := mul_le_mul_of_nonneg_right he
      (show 0 ≤ Real.log D-23862/10000 by linarith)
    convert hm using 1
    ring
  have hmain := mul_le_mul_of_nonneg_right hx
      /- Direct thin-radius logarithm, rather than a padded radius saving. -/
    (show 0 ≤ (5/4 : Real)*Real.log D-38698/10000 by linarith)
  nlinarith only [hfirst,hend,hrad,hRlog,hdrop,hmain]


theorem normalized_lower_200 (D : Nat) (hD : (200 : Nat)^4 ≤ D) :
    (999997/1000000 : Real)*Real.log D-57987/10000 ≤
      rawPrimeMassLower (R D) (S D)
        FirstEnderInterval.tailBudget/comparisonScale (R D) (S D) := by
  have hd := dimensions_200 D hD
  have hl := (log_R_bounds_sharp_200 D hD).1
  have hlog := log_floor_from_200 D hD
  have hK := aspect_ratio_sharp_200 D hD
  have hRbig := (stronger_dimensions_200 D hD).2.1
  have hm := Phase455.rawPrimeMassLower_aspect_ratio_455 (R D) (S D)
    (250001/10000 : Real) hRbig hd.2.1 (by norm_num) hK (by linarith)
  linarith only [hm,hl]

theorem corrected_normalized_lower_200 (D : Nat) (hD : (200 : Nat)^4 ≤ D) :
    (999997/1000000 : Real)*Real.log D-552629/100000 ≤
      Phase452.correctedMass (R D) (S D)/comparisonScale (R D) (S D) := by
  obtain ⟨hS,hR,h25,hK,hrho,hrhoS⟩ := stronger_dimensions_200 D hD
  have hr := normalized_lower_200 D hD
  have h35 := Phase455.recovered35_normalized_gain_455 _ _ (by omega : 1000000 ≤ S D) h25 hK
  have hres := Phase455.normalized_ramp_residual _ _ (by omega : 1000000 ≤ S D) h25 hK
  unfold Phase452.correctedMass
  simp only [add_div]
  linarith only [hr,h35,hres]

end
end TenthDiscriminant.FirstCertificate.Tuned

namespace TenthDiscriminant.Phase456
open scoped BigOperators Classical
open TenthDiscriminant.FirstCertificate TenthDiscriminant.Phase408 TenthDiscriminant.Phase323
open TenthDiscriminant.Phase259 TenthDiscriminant.Phase331
set_option autoImplicit false
noncomputable section

/-- Rebuilt column coefficient with the larger rounding debt. -/
def columnFloor200 (p : Nat) : Real :=
  reciprocalLayers p/53-13/1000000000

private theorem log_lower_2 : (693147/1000000 : Real) ≤ Real.log 2 := by
  have hc : checkPositiveLogBounds 8 2 1 (693147/1000000) (693148/1000000) = true := by
    norm_num [checkPositiveLogBounds,binaryLogLowerRat,binaryLogUpperRat,
      oddLogPrefixRat,oddLogRemainderRat,Finset.sum_range_succ]
  have h := checkPositiveLogBounds_sound 8 2 1 (693147/1000000) (693148/1000000) hc
  norm_num at h
  linarith only [h.1]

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

private theorem log_lower_7 : (1945910/1000000 : Real) ≤ Real.log 7 := by
  have hc : checkPositiveLogBounds 8 7 2 (1945910/1000000) (1945911/1000000) = true := by
    norm_num [checkPositiveLogBounds,binaryLogLowerRat,binaryLogUpperRat,
      oddLogPrefixRat,oddLogRemainderRat,Finset.sum_range_succ]
  have h := checkPositiveLogBounds_sound 8 7 2 (1945910/1000000) (1945911/1000000) hc
  norm_num at h
  linarith only [h.1]

private theorem log_lower_11 : (2397895/1000000 : Real) ≤ Real.log 11 := by
  have hc : checkPositiveLogBounds 8 11 3 (2397895/1000000) (2397896/1000000) = true := by
    norm_num [checkPositiveLogBounds,binaryLogLowerRat,binaryLogUpperRat,
      oddLogPrefixRat,oddLogRemainderRat,Finset.sum_range_succ]
  have h := checkPositiveLogBounds_sound 8 11 3 (2397895/1000000) (2397896/1000000) hc
  norm_num at h
  linarith only [h.1]

private theorem log_lower_13 : (2564949/1000000 : Real) ≤ Real.log 13 := by
  have hc : checkPositiveLogBounds 8 13 3 (2564949/1000000) (2564950/1000000) = true := by
    norm_num [checkPositiveLogBounds,binaryLogLowerRat,binaryLogUpperRat,
      oddLogPrefixRat,oddLogRemainderRat,Finset.sum_range_succ]
  have h := checkPositiveLogBounds_sound 8 13 3 (2564949/1000000) (2564950/1000000) hc
  norm_num at h
  linarith only [h.1]

private theorem log_lower_17 : (2833213/1000000 : Real) ≤ Real.log 17 := by
  have hc : checkPositiveLogBounds 8 17 4 (2833213/1000000) (2833214/1000000) = true := by
    norm_num [checkPositiveLogBounds,binaryLogLowerRat,binaryLogUpperRat,
      oddLogPrefixRat,oddLogRemainderRat,Finset.sum_range_succ]
  have h := checkPositiveLogBounds_sound 8 17 4 (2833213/1000000) (2833214/1000000) hc
  norm_num at h
  linarith only [h.1]

private theorem log_lower_19 : (2944438/1000000 : Real) ≤ Real.log 19 := by
  have hc : checkPositiveLogBounds 8 19 4 (2944438/1000000) (2944439/1000000) = true := by
    norm_num [checkPositiveLogBounds,binaryLogLowerRat,binaryLogUpperRat,
      oddLogPrefixRat,oddLogRemainderRat,Finset.sum_range_succ]
  have h := checkPositiveLogBounds_sound 8 19 4 (2944438/1000000) (2944439/1000000) hc
  norm_num at h
  linarith only [h.1]

private theorem log_lower_23 : (3135494/1000000 : Real) ≤ Real.log 23 := by
  have hc : checkPositiveLogBounds 8 23 4 (3135494/1000000) (3135495/1000000) = true := by
    norm_num [checkPositiveLogBounds,binaryLogLowerRat,binaryLogUpperRat,
      oddLogPrefixRat,oddLogRemainderRat,Finset.sum_range_succ]
  have h := checkPositiveLogBounds_sound 8 23 4 (3135494/1000000) (3135495/1000000) hc
  norm_num at h
  linarith only [h.1]

private theorem log_lower_29 : (3367295/1000000 : Real) ≤ Real.log 29 := by
  have hc : checkPositiveLogBounds 8 29 4 (3367295/1000000) (3367296/1000000) = true := by
    norm_num [checkPositiveLogBounds,binaryLogLowerRat,binaryLogUpperRat,
      oddLogPrefixRat,oddLogRemainderRat,Finset.sum_range_succ]
  have h := checkPositiveLogBounds_sound 8 29 4 (3367295/1000000) (3367296/1000000) hc
  norm_num at h
  linarith only [h.1]

private theorem log_lower_31 : (3433987/1000000 : Real) ≤ Real.log 31 := by
  have hc : checkPositiveLogBounds 8 31 4 (3433987/1000000) (3433988/1000000) = true := by
    norm_num [checkPositiveLogBounds,binaryLogLowerRat,binaryLogUpperRat,
      oddLogPrefixRat,oddLogRemainderRat,Finset.sum_range_succ]
  have h := checkPositiveLogBounds_sound 8 31 4 (3433987/1000000) (3433988/1000000) hc
  norm_num at h
  linarith only [h.1]

private theorem log_lower_37 : (3610917/1000000 : Real) ≤ Real.log 37 := by
  have hc : checkPositiveLogBounds 8 37 5 (3610917/1000000) (3610918/1000000) = true := by
    norm_num [checkPositiveLogBounds,binaryLogLowerRat,binaryLogUpperRat,
      oddLogPrefixRat,oddLogRemainderRat,Finset.sum_range_succ]
  have h := checkPositiveLogBounds_sound 8 37 5 (3610917/1000000) (3610918/1000000) hc
  norm_num at h
  linarith only [h.1]

private theorem log_lower_41 : (3713572/1000000 : Real) ≤ Real.log 41 := by
  have hc : checkPositiveLogBounds 8 41 5 (3713572/1000000) (3713573/1000000) = true := by
    norm_num [checkPositiveLogBounds,binaryLogLowerRat,binaryLogUpperRat,
      oddLogPrefixRat,oddLogRemainderRat,Finset.sum_range_succ]
  have h := checkPositiveLogBounds_sound 8 41 5 (3713572/1000000) (3713573/1000000) hc
  norm_num at h
  linarith only [h.1]



private theorem finiteLayers : Finset.Ico 2 7 = ({2,3,4,5,6} : Finset Nat) := by decide

private theorem selected_prime_bounds (p : Nat) (hp : p ∈ selectedPrimes) :
    0 ≤ columnFloor200 p ∧ primeLogFloor p ≤ Real.log (p : Real) := by
  simp [selectedPrimes,selectedOddSet,oddHorizontalPrimes] at hp
  rcases hp with h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst p
  all_goals constructor
  all_goals first
    | (norm_num [columnFloor200,reciprocalLayers,finiteLayers] <;> done)
    | simpa [primeLogFloor] using log_lower_2
    | simpa [primeLogFloor] using log_lower_3
    | simpa [primeLogFloor] using log_lower_5
    | simpa [primeLogFloor] using log_lower_7
    | simpa [primeLogFloor] using log_lower_11
    | simpa [primeLogFloor] using log_lower_13
    | simpa [primeLogFloor] using log_lower_17
    | simpa [primeLogFloor] using log_lower_19
    | simpa [primeLogFloor] using log_lower_23
    | simpa [primeLogFloor] using log_lower_29
    | simpa [primeLogFloor] using log_lower_31
    | simpa [primeLogFloor] using log_lower_37
    | simpa [primeLogFloor] using log_lower_41

/-- Small rational certificates isolate the expensive denominator arithmetic
at each prime before the final aggregate. -/
private def primeMassNumerator (p : Nat) : Nat :=
  match p with
  | 2 => 6334766
  | 3 => 3440523
  | 5 => 1517830
  | 7 => 874096
  | 11 => 411269
  | 13 => 310191
  | 17 => 196495
  | 19 => 162404
  | 23 => 116876
  | 29 => 78199
  | 31 => 69624
  | 37 => 51102
  | 41 => 42675
  | _ => 0

private def primeMassFloor (p : Nat) : Real :=
  (primeMassNumerator p : Real)/1000000000

-- Kernel-computable finite natural sum, separated from real normalization.
private theorem primeMassNumerator_sum :
    (∑ p ∈ selectedPrimes, primeMassNumerator p) = 13606050 := by decide

private theorem finite_mass_floor :
    (136/10000 : Real) ≤ ∑ p ∈ selectedPrimes, primeMassFloor p := by
  calc
    _ ≤ (13606050 : Real)/1000000000 := by norm_num
    _ = _ := by
      simp only [primeMassFloor, ← Finset.sum_div, ← Nat.cast_sum,
        primeMassNumerator_sum, Nat.cast_ofNat]

private theorem primeMassFloor_le (p : Nat) (hp : p ∈ selectedPrimes) :
    primeMassFloor p ≤ columnFloor200 p*primeLogFloor p := by
  simp [selectedPrimes,selectedOddSet,oddHorizontalPrimes] at hp
  rcases hp with h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst p
  all_goals norm_num [primeMassFloor,primeMassNumerator,columnFloor200,reciprocalLayers,
    finiteLayers,primeLogFloor]

theorem finite_column_scalar_200 :
    (136/10000 : Real) ≤
      ∑ p ∈ selectedPrimes, (columnFloor200 p*Real.log (p : Real)) := by
  have h : (∑ p ∈ selectedPrimes, (columnFloor200 p*primeLogFloor p)) ≤
      ∑ p ∈ selectedPrimes, (columnFloor200 p*Real.log (p : Real)) := by
    apply Finset.sum_le_sum
    intro p hp
    exact mul_le_mul_of_nonneg_left (selected_prime_bounds p hp).2
      (selected_prime_bounds p hp).1
  have hs := finite_mass_floor
  have hm : (∑ p ∈ selectedPrimes, primeMassFloor p) ≤
      ∑ p ∈ selectedPrimes, (columnFloor200 p*primeLogFloor p) := by
    exact Finset.sum_le_sum (fun p hp => primeMassFloor_le p hp)
  exact hs.trans (hm.trans h)


theorem radius200_capacity_200 (D : Nat) (hD : (200 : Nat)^4 ≤ D) :
    0 < (ellipsePairs D (Tuned.radius200 D)).card ∧
    Tuned.R D ≤ (ellipsePairs D (Tuned.radius200 D)).card ∧
    (ellipsePairs D (Tuned.radius200 D)).card ≤ 53*Tuned.S D ∧
    400000000 ≤ Tuned.R D := by
  let C := (ellipsePairs D (Tuned.radius200 D)).card
  have hcount := Tuned.radius200_interpolation_count_200 D hD
  have hd := Tuned.dimensions_200 D hD
  have hR : 400000000 ≤ Tuned.R D := by
    unfold Tuned.R envelopeR
    omega
  have hC : Tuned.R D ≤ C := by dsimp [C]; omega
  have hD0 : 0 < D := by omega
  have hu := ellipsePairs_card_le_padded_upper_count D D (Tuned.radius200 D)
    (ellipseVerticalBound D (Tuned.radius200 D)) hD0 le_rfl le_rfl
  have hu' := hu.trans (Tuned.count_le_sharp_200 D hD)
  have hf : D ≤ 100*Tuned.S D+99 := by unfold Tuned.S Tuned.R envelopeR; omega
  have hfR : (D : Real) ≤ 100*(Tuned.S D : Real)+99 := by exact_mod_cast hf
  have hlarge : (1600000000 : Real) ≤ D := by exact_mod_cast hD
  have h53 : (C : Real) ≤ 53*(Tuned.S D : Real) := by
    dsimp [C] at *
    linarith only [hu',hfR,hlarge]
  exact ⟨by omega,hC,by exact_mod_cast h53,hR⟩

theorem uniform_column_floor_200 (D p : Nat) (hD : (200 : Nat)^4 ≤ D)
    (hp : 0 < p) :
    columnFloor200 p ≤
      (2*selectionCost (Tuned.R D*Tuned.S D)
        (ellipsePairs D (Tuned.radius200 D)).card p : Nat)/
        comparisonScale (Tuned.R D) (Tuned.S D) := by
  let R := Tuned.R D
  let S := Tuned.S D
  let C := (ellipsePairs D (Tuned.radius200 D)).card
  obtain ⟨hC,hRC,hCS,hR⟩ := radius200_capacity_200 D hD
  have hd := Tuned.dimensions_200 D hD
  have hR0 : 0 < R := by dsimp [R]; omega
  have hS0 : 0 < S := by dsimp [S]; omega
  have hCr : (0 : Real) < C := by exact_mod_cast hC
  have hRr : (0 : Real) < R := by exact_mod_cast hR0
  have hratio : (1/53 : Real) ≤ (S : Real)/C := by
    apply (le_div_iff₀ hCr).2
    have hh : (C : Real) ≤ 53*(S : Real) := by exact_mod_cast hCS
    linarith
  have hdebt : (5 : Real)/R ≤ 13/1000000000 := by
    apply (div_le_iff₀ hRr).2
    have hh : (400000000 : Real) ≤ R := by exact_mod_cast hR
    linarith
  have hnonneg : 0 ≤ reciprocalLayers p := by
    unfold reciprocalLayers
    positivity
  have hm := mul_le_mul_of_nonneg_right hratio hnonneg
  have hcost := normalized_selection_cost R S C p hR0 hS0 hC hp
  unfold columnFloor200
  dsimp [R,S,C] at *
  linarith only [hm,hdebt,hcost]


theorem normalized_extraMass_lower_200 (D : Nat) (hD : (200 : Nat)^4 ≤ D) :
    (136/10000 : Real) ≤
      extraMass (Tuned.R D) (Tuned.S D) (ellipsePairs D (Tuned.radius200 D)).card /
      comparisonScale (Tuned.R D) (Tuned.S D) := by
  let R := Tuned.R D
  let S := Tuned.S D
  let C := (ellipsePairs D (Tuned.radius200 D)).card
  obtain ⟨hC,hRC,hCS,hR⟩ := radius200_capacity_200 D hD
  have hd := Tuned.dimensions_200 D hD
  have hR0 : 0 < R := by dsimp [R]; omega
  have hS0 : 0 < S := by dsimp [S]; omega
  have hscale := comparisonScale_pos R S hR0 hS0
  have hsub : selectedOddSet ⊆ oddPrimesBelow R :=
    selectedOddSet_subset R (by omega)
  have hnot : 2 ∉ selectedOddSet := by decide
  have hb := mul_le_mul_of_nonneg_right (uniform_column_floor_200 D 2 hD (by decide))
    (Real.log_nonneg (by norm_num : (1 : Real) ≤ 2))
  have ho : (∑ p ∈ selectedOddSet, (columnFloor200 p*Real.log (p : Real))) ≤
      ∑ p ∈ oddPrimesBelow R,
        (((2*extraOddCost R S C p : Nat)/comparisonScale R S)*Real.log (p : Real)) := by
    calc
      _ ≤ ∑ p ∈ selectedOddSet,
          (((2*extraOddCost R S C p : Nat)/comparisonScale R S)*Real.log (p : Real)) := by
        apply Finset.sum_le_sum
        intro p hp
        have hprime := (selectedOddSet_props p hp).1
        have hl : 0 ≤ Real.log (p : Real) := Real.log_nonneg
          (by exact_mod_cast hprime.pos)
        have h := uniform_column_floor_200 D p hD hprime.pos
        dsimp [R,S,C]
        rw [extraOddCost,if_pos hp]
        exact mul_le_mul_of_nonneg_right h hl
      _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro p hp hpn
        simp [extraOddCost,hpn]
  have hsum := finite_column_scalar_200
  unfold selectedPrimes at hsum
  rw [Finset.sum_insert hnot] at hsum
  have he : extraMass R S C / comparisonScale R S =
      ((2*selectionCost (R*S) C 2 : Nat)/comparisonScale R S)*Real.log 2 +
      ∑ p ∈ oddPrimesBelow R,
        (((2*extraOddCost R S C p : Nat)/comparisonScale R S)*Real.log (p : Real)) := by
    unfold extraMass
    rw [add_div,Finset.sum_div]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro p hp
      ring
  change (136/10000 : Real) ≤ extraMass R S C / comparisonScale R S
  rw [he]
  dsimp [R,S,C] at *
  linarith only [hb,ho,hsum]


def tenCoeff200 (p : Nat) : Real :=
  1/((25000002/1000000 : Real)*(p : Real)^2)-2/400000000

def tenMassNum200 (p : Nat) : Nat :=
  match p with
  | 7 => 1588488
  | 11 => 792680
  | 13 => 607075
  | 17 => 392126
  | 19 => 326238
  | 23 => 237072
  | 29 => 160139
  | 31 => 142916
  | 37 => 105487
  | 41 => 88347
  | _ => 0

private theorem ten_mass_num_sum :
    (∑ p ∈ oddHorizontalPrimes,tenMassNum200 p) = 4440568 := by
  decide +kernel

private theorem ten_log_lower (p : Nat) (hp : p ∈ oddHorizontalPrimes) :
    primeLogFloor p ≤ Real.log (p : Real) := by
  simp [oddHorizontalPrimes] at hp
  rcases hp with h|h|h|h|h|h|h|h|h|h <;> subst p
  all_goals first
    | simpa [primeLogFloor] using log_lower_7
    | simpa [primeLogFloor] using log_lower_11
    | simpa [primeLogFloor] using log_lower_13
    | simpa [primeLogFloor] using log_lower_17
    | simpa [primeLogFloor] using log_lower_19
    | simpa [primeLogFloor] using log_lower_23
    | simpa [primeLogFloor] using log_lower_29
    | simpa [primeLogFloor] using log_lower_31
    | simpa [primeLogFloor] using log_lower_37
    | simpa [primeLogFloor] using log_lower_41

private theorem ten_point_constants (p : Nat) (hp : p ∈ oddHorizontalPrimes) :
    0 < p ∧ 0 ≤ tenCoeff200 p ∧ 0 ≤ primeLogFloor p ∧
      (tenMassNum200 p : Real)/1000000000 ≤ tenCoeff200 p*primeLogFloor p := by
  simp [oddHorizontalPrimes] at hp
  rcases hp with h|h|h|h|h|h|h|h|h|h <;> subst p <;>
    norm_num [tenCoeff200,primeLogFloor,tenMassNum200]

/-- Retain the actual integral floorMass source and its rounding debt. -/
theorem ten_coeff_le_source_200 (R S p : Nat) (hR : 0 < R) (hS : 0 < S)
    (hRbig : 400000000 ≤ R)
    (hK : (R : Real) ≤ (25000002/1000000 : Real)*S) (hp : 0 < p) :
    tenCoeff200 p ≤ ((2*R*floorMass (p*p) S : Nat) : Real)/comparisonScale R S := by
  let F := floorMass (p*p) S
  let K : Real := 25000002/1000000
  have hr : (0 : Real) < R := by exact_mod_cast hR
  have hs : (0 : Real) < S := by exact_mod_cast hS
  have hpR : (0 : Real) < p := by exact_mod_cast hp
  have hk : 0 < K := by dsimp [K]; norm_num
  have hr0 : (400000000 : Real) ≤ R := by exact_mod_cast hRbig
  have hm := floorMass_lower (p*p) S (Nat.mul_pos hp hp)
  have hweak : S*S ≤ 2*(p*p)*F+2*(p*p)*S := by
    apply hm.trans
    change 2*(p*p)*F+(2*(p*p)-1)*S ≤ 2*(p*p)*F+2*(p*p)*S
    exact Nat.add_le_add_left (Nat.mul_le_mul_right S (Nat.sub_le (2*(p*p)) 1)) _
  have hweakR : (S : Real)*(S : Real) ≤
      2*((p : Real)*(p : Real))*(F : Real)+2*((p : Real)*(p : Real))*(S : Real) := by
    exact_mod_cast hweak
  have hdiv : (S : Real)^2/(p : Real)^2 ≤ 2*(F : Real)+2*(S : Real) := by
    apply (div_le_iff₀ (sq_pos_of_pos hpR)).2
    nlinarith only [hweakR]
  have hFs : (S : Real)/(p : Real)^2-2 ≤ 2*(F : Real)/(S : Real) := by
    apply (le_div_iff₀ hs).2
    calc
      _ = (S : Real)^2/(p : Real)^2-2*(S : Real) := by ring
      _ ≤ _ := by linarith only [hdiv]
  have hnorm : (S : Real)/((p : Real)^2*(R : Real))-2/(R : Real) ≤
      ((2*R*F : Nat) : Real)/comparisonScale R S := by
    calc
      _ = ((S : Real)/(p : Real)^2-2)/(R : Real) := by
        field_simp [hpR.ne',hr.ne'] <;> ring <;> simp
      _ ≤ (2*(F : Real)/(S : Real))/(R : Real) :=
        div_le_div_of_nonneg_right hFs hr.le
      _ = _ := by
        unfold comparisonScale
        push_cast
        field_simp [hr.ne',hs.ne'] <;> ring <;> simp
  have hratio : 1/K ≤ (S : Real)/(R : Real) := by
    apply (div_le_div_iff₀ hk hr).2
    rw [one_mul,mul_comm (S : Real) K]
    exact hK
  have hrec : 1/(K*(p : Real)^2) ≤ (S : Real)/((p : Real)^2*(R : Real)) := by
    calc
      _ = (1/K)/(p : Real)^2 := by
        field_simp [hk.ne',hpR.ne'] <;> ring <;> simp
      _ ≤ ((S : Real)/(R : Real))/(p : Real)^2 :=
        div_le_div_of_nonneg_right hratio (sq_nonneg _)
      _ = _ := by field_simp [hpR.ne',hr.ne'] <;> ring <;> simp
  have hdebt : (2 : Real)/(R : Real) ≤ 2/400000000 := by
    apply (div_le_div_iff₀ hr (by norm_num)).2
    linarith only [hr0]
  change 1/(K*(p : Real)^2)-2/400000000 ≤
      ((2*R*F : Nat) : Real)/comparisonScale R S
  linarith only [hnorm,hrec,hdebt]

theorem normalized_ten_prime_lower_200 (R S : Nat) (hR : 0 < R) (hS : 0 < S)
    (hRbig : 400000000 ≤ R)
    (hK : (R : Real) ≤ (25000002/1000000 : Real)*S) :
    (111/25000 : Real) ≤ Phase438.tenMass R S/comparisonScale R S := by
  have hsum : (∑ p ∈ oddHorizontalPrimes,(tenMassNum200 p : Real)/1000000000) ≤
      ∑ p ∈ oddHorizontalPrimes,
        (((2*R*floorMass (p*p) S : Nat) : Real)/comparisonScale R S)*
          Real.log (p : Real) := by
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨hp0,hnonneg,hlog0,hnum⟩ := ten_point_constants p hp
    have hcoef := ten_coeff_le_source_200 R S p hR hS hRbig hK hp0
    have hlog := ten_log_lower p hp
    exact hnum.trans (mul_le_mul hcoef hlog hlog0 (hnonneg.trans hcoef))
  rw [← Finset.sum_div,← Nat.cast_sum,ten_mass_num_sum] at hsum
  unfold Phase438.tenMass
  rw [Finset.sum_div]
  have he : (∑ p ∈ oddHorizontalPrimes,
      (((2*R*floorMass (p*p) S : Nat) : Real)*Real.log (p : Real))/comparisonScale R S) =
      ∑ p ∈ oddHorizontalPrimes,
        (((2*R*floorMass (p*p) S : Nat) : Real)/comparisonScale R S)*Real.log (p : Real) := by
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [he]
  linarith only [hsum]


theorem original_source_corrected_lower_200
    (D : Nat)
    (hD : (200 : Nat)^4 ≤ D)
    [Fact ((D : Int)%4=3)] (hsq : Squarefree D)
    (hc : NumberField.classNumber
       (QuadraticField (((D : Int)+1)/4)) = 1)
    :
    (999997/1000000 : Real)*Real.log D-552629/100000 +
      Real.log 2/4 +
      ((4659/625000 : Real)-16895455/(625000*(D : Real))) +
      ((6931/1000000 : Real)-2/(Tuned.R D : Real)) +
      (111/25000 : Real) +
      (136/10000 : Real) ≤
      Real.log ((integerRectangularTraceGram (ellipsePairs D (Tuned.radius200 D)) D
        (Tuned.S D) (Tuned.R D) (Tuned.S D)).det : Real) /
          comparisonScale (Tuned.R D) (Tuned.S D) := by
  let R := Tuned.R D
  let S := Tuned.S D
  let Q := ellipsePairs D (Tuned.radius200 D)
  have hd := Tuned.dimensions_200 D hD
  have hR : 0 < R := by dsimp [R]; omega
  have hS : 0 < S := by dsimp [S]; omega
  have hcap : D ≤ 5*R := by
    change D ≤ 5*(D/4)
    omega
  have hpositive := Tuned.radius200_integer_gram_pos_200 D hD
  obtain ⟨hC,hRC,hCS,hRbig⟩ := radius200_capacity_200 D hD
  have hselect : R*S ≤ Q.card*S := Nat.mul_le_mul_right S hRC
  have hsource := joint_selection_log_of_pos D (Tuned.radius200 D) R S
    hsq hc (by omega) (Tuned.strict_inertness D) hC hselect hpositive
  have hodd := Phase452.correctedMass_le_exactOdd R S (by omega) (by omega) hd.2.2.2.1
  have h35 := TenthDiscriminant.Phase262.enhancedOddMass_ge_old_plus_horizontal
    R S (by omega)
  have heq := jointOddMass_eq_enhanced_plus_ten R S (by omega)
  have hsplit : exactOddPrimeMass R S+(horizontalPrimeMass R S : Real)/500+
      Phase438.tenMass R S ≤ jointOddMass R S := by
    change _ ≤ jointOddMass R S
    rw [heq]
    exact add_le_add_right h35 _
  have hexp : jointBinaryGramExponent R S =
      binaryNullGramExponent R S + 2*R*floorMass 4 S := by
    simpa only [floorMass] using jointBinaryGramExponent_eq_old_add R S
  have hexpReal :
      (jointBinaryGramExponent R S : Real) =
      (binaryNullGramExponent R S : Real) +
      ((2*R*floorMass 4 S : Nat) : Real) := by
    rw [hexp]
    push_cast
    ring
  rw [hexpReal] at hsource
  have hmass :
      (binaryNullGramExponent R S : Real)*Real.log 2 +
      ((2*R*floorMass 4 S : Nat) : Real)*Real.log 2 +
      Phase452.correctedMass R S +
      (horizontalPrimeMass R S : Real)/500 +
      Phase438.tenMass R S +
      extraMass R S Q.card ≤
        Real.log ((integerRectangularTraceGram Q D S R S).det : Real) := by
    nlinarith only [hsource,hodd,hsplit]
  have hp := comparisonScale_pos R S hR hS
  have hscaled := div_le_div_of_nonneg_right hmass hp.le
  simp only [add_div] at hscaled
  have hbase := Tuned.corrected_normalized_lower_200 D hD
  have hbin := normalized_binary_quarter R S hR hS
  have hthree := normalizedHorizontalGain_lower
    D R S (by omega) hR hS hcap (by
      dsimp [R,S]
      rfl)
  change (4659/625000 : Real)-16895455/(625000*(D : Real)) ≤
    ((horizontalPrimeMass R S : Real)/500)/comparisonScale R S at hthree
  have hbinary := normalized_new_horizontal_binary_gain R S hR hS (by
    dsimp [R,S]
    rfl)
  have hK := (Tuned.stronger_dimensions_200 D hD).2.2.2.1
  have hten := normalized_ten_prime_lower_200 R S hR hS hRbig hK
  have hextra := normalized_extraMass_lower_200 D hD
  dsimp [R,S,Q] at *
  linarith only [hscaled,hbase,hbin,hthree,hbinary,hten,hextra]





/-- The end-to-end scalar collision is independent of how the two
envelopes were obtained; the actual field return must use the SAME Gram. -/
theorem no_scalar_overlap_200 (D : Nat) (hD : (200 : Nat)^4 ≤ D)
    (L : Real)
    (hupper : L ≤ (4/5 : Real)*Real.log D-10567/10000-273/10000)
    (hlower : (999997/1000000 : Real)*Real.log D-552629/100000+
      Real.log 2/4+((4659/625000 : Real)-16895455/(625000*(D : Real)))+
      ((6931/1000000 : Real)-2/(Tuned.R D : Real))+
      (111/25000 : Real)+(136/10000 : Real) ≤ L) : False := by
  have hf := log_floor_from_200 D hD
  have htwo := Phase408.log_two_sharp.1
  have hDnat : 1600000000 ≤ D := by omega
  have hlarge : (1600000000 : Real) ≤ D := by exact_mod_cast hDnat
  have hp : (0 : Real) < D := by linarith
  have hRnat := (Tuned.stronger_dimensions_200 D hD).2.1
  have hR : (400000000 : Real) ≤ Tuned.R D := by exact_mod_cast hRnat
  have hRp : (0 : Real) < Tuned.R D := by linarith
  have hd : (16895455 : Real)/(625000*(D : Real)) ≤ 2/100000000 := by
    apply (div_le_iff₀ (by positivity : 0 < 625000*(D : Real))).2
    linarith only [hlarge]
  have h2 : (2 : Real)/(Tuned.R D : Real) ≤ 2/400000000 := by
    apply (div_le_iff₀ hRp).2
    linarith only [hR]
  linarith only [hupper,hlower,hf,htwo,hd,h2]

end
end TenthDiscriminant.Phase456

#print axioms TenthDiscriminant.FirstCertificate.Tuned.stronger_dimensions_200
#print axioms TenthDiscriminant.FirstCertificate.Tuned.radius200_interpolation_count_200
#print axioms TenthDiscriminant.FirstCertificate.Tuned.normalized_upper_200
#print axioms TenthDiscriminant.FirstCertificate.Tuned.corrected_normalized_lower_200
#print axioms TenthDiscriminant.Phase456.normalized_extraMass_lower_200
#print axioms TenthDiscriminant.Phase456.no_scalar_overlap_200
#print axioms TenthDiscriminant.Phase456.normalized_ten_prime_lower_200
#print axioms TenthDiscriminant.Phase456.original_source_corrected_lower_200
#audit_namespace TenthDiscriminant.Phase456
