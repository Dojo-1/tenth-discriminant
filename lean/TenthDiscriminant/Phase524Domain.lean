import TenthDiscriminant.Phase485Aspect28Domain195

/-! Local aspect-28 estimates on the interval from 841000000 to 872000000. -/
namespace TenthDiscriminant.Phase524
open FirstCertificate FirstCertificate.Tuned Phase408 RadialCutoff
open scoped BigOperators Classical
set_option autoImplicit false
noncomputable section

theorem dimensions_841000000 (D : Nat) (hD : 841000000 ≤ D) :
    100000000 ≤ R D ∧ 500000 ≤ Phase485.S28 D ∧ 10*R D ≤ 281*Phase485.S28 D ∧
    R D ≤ 10000*Phase485.S28 D ∧ (D : Real)/5 ≤ R D ∧
    (R D : Real) ≤ (D : Real)/4 ∧ (Phase485.S28 D : Real) ≤ (R D : Real)/28 := by
  have hlo : D ≤ 5*(D/4) := by omega
  have hhi : 4*(D/4) ≤ D := by omega
  have hs : 28*((D/4)/28) ≤ D/4 := by omega
  refine ⟨by unfold R envelopeR; omega, by unfold Phase485.S28 R envelopeR; omega,
    by unfold Phase485.S28 R envelopeR; omega, by unfold Phase485.S28 R envelopeR; omega, ?_, ?_, ?_⟩
  · have h : (D : Real) ≤ 5*(D/4 : Nat) := by exact_mod_cast hlo
    change (D : Real)/5 ≤ (D/4 : Nat)
    linarith
  · have h : 4*((D/4 : Nat) : Real) ≤ D := by exact_mod_cast hhi
    change ((D/4 : Nat) : Real) ≤ (D : Real)/4
    linarith
  · have h : 28*(((D/4)/28 : Nat) : Real) ≤ (D/4 : Nat) := by exact_mod_cast hs
    change (((D/4)/28 : Nat) : Real) ≤ ((D/4 : Nat) : Real)/28
    linarith


theorem log_R_bounds_sharp_841000000 (D : Nat) (hD : 841000000 ≤ D) :
    Real.log D-13863/10000 ≤ Real.log (R D) ∧
    Real.log (R D) ≤ Real.log D-13862/10000 := by
  have hd := dimensions_841000000 D (by omega)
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

theorem fourthRoot_ge_17028 (D : Nat) (hD : 841000000 ≤ D) :
    (17028/100 : Real) ≤ fourthRoot D := by
  unfold fourthRoot
  apply Real.le_sqrt_of_sq_le
  apply Real.le_sqrt_of_sq_le
  have hd : (841000000 : Real) ≤ D := by exact_mod_cast hD
  linarith only [hd]

theorem R_ge_42569_cubes_841000000 (D : Nat) (hD : 841000000 ≤ D) :
    (42569/1000 : Real)*fourthRoot D^3 ≤ R D := by
  have hi := fourthRoot_identities D
  have ht := fourthRoot_ge_17028 D (by omega)
  have hc : (17028/100 : Real)^3 ≤ fourthRoot D^3 :=
    pow_le_pow_left₀ (by norm_num) ht 3
  have hgap : (4/1000 : Real) ≤ fourthRoot D-4*(42569/1000 : Real) := by linarith
  have hm := mul_le_mul_of_nonneg_right hgap (pow_nonneg hi.1 3)
  have hfloor : D ≤ 4*R D+3 := by unfold R envelopeR; omega
  have hf : (D : Real) ≤ 4*(R D : Real)+3 := by exact_mod_cast hfloor
  rw [← hi.2.2] at hf
  nlinarith only [hf,hm,hc]

theorem log_over_R_sharp_841000000 (D : Nat) (hD : 841000000 ≤ D) :
    Real.log D/(R D : Real) ≤ 1/1000000 := by
  have hi := fourthRoot_identities D
  have ht := fourthRoot_ge_17028 D (by omega)
  have htpos : 0 < fourthRoot D := by linarith
  have hR := R_ge_42569_cubes_841000000 D (by omega)
  have hRp : (0 : Real) < R D := by
    have hd := dimensions_841000000 D (by omega)
    exact_mod_cast (show 0 < R D by omega)
  have h2 : (17028/100 : Real)^2 ≤ fourthRoot D^2 :=
    pow_le_pow_left₀ (by norm_num) ht 2
  have hsq : (6/5 : Real) ≤ (42569/1000000000 : Real)*fourthRoot D^2 := by
    nlinarith only [h2]
  have hm := mul_le_mul_of_nonneg_right hsq htpos.le
  have hLquarter := Real.log_le_sub_one_of_pos
    (div_pos htpos (by norm_num : (0 : Real) < 4))
  rw [Real.log_div htpos.ne' (by norm_num : (4 : Real) ≠ 0)] at hLquarter
  have hlog4 : Real.log (4 : Real) = 2*Real.log 2 := by
    have hh : (4 : Real) = 2^2 := by norm_num
    rw [hh,Real.log_pow]
    norm_num
  have hL : Real.log (fourthRoot D) ≤ 3*fourthRoot D/10 := by
    linarith only [hLquarter,hlog4,log_two_sharp.2,ht]
  have he : 4*Real.log (fourthRoot D) = Real.log D := by
    have hh := congrArg Real.log hi.2.2
    rw [Real.log_pow] at hh
    simpa only [Nat.cast_ofNat] using hh
  apply (div_le_iff₀ hRp).2
  nlinarith only [hL,he,hm,hR]



theorem count_log_error_841000000 (D : Nat) (hD : 841000000 ≤ D) :
    Real.log (2*(4*(D : Real))*Phase485.S28 D)/(R D : Real) ≤ 3/1000000 := by
  have hd := dimensions_841000000 D (by omega)
  have hr : (0 : Real) < R D := by
    exact_mod_cast (show 0 < R D by omega)
  have hs : (0 : Real) < Phase485.S28 D := by
    exact_mod_cast (show 0 < Phase485.S28 D by omega)
  have hdp : (0 : Real) < D := by exact_mod_cast (show 0 < D by omega)
  have hS : (Phase485.S28 D : Real) ≤ D := by
    linarith [hd.2.2.2.2.2.1,hd.2.2.2.2.2.2]
  have harg : 2*(4*(D : Real))*Phase485.S28 D ≤ 8*(D : Real)^2 := by
    nlinarith [mul_le_mul_of_nonneg_left hS hdp.le]
  have hl := Real.log_le_log
    (by positivity : 0 < 2*(4*(D : Real))*Phase485.S28 D) harg
  rw [Real.log_mul (by norm_num : (8 : Real) ≠ 0)
    (pow_ne_zero _ hdp.ne'),Real.log_pow] at hl
  have h8 : Real.log (8 : Real) ≤ 3 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : Real) < 2)
    have he : (8 : Real)=2^3 := by norm_num
    rw [he,Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith
  have hlog := (div_le_iff₀ hr).mp (log_over_R_sharp_841000000 D (by omega))
  have hR : (100000000 : Real) ≤ R D := by exact_mod_cast hd.1
  apply (div_le_iff₀ hr).2
  norm_num only [Nat.cast_ofNat] at hl
  linarith only [hl,h8,hlog,hR]

theorem log_radius524_factor :
    Real.log (402741/1000000 : Real) ≤ -909460/1000000 := by
  have hc : checkPositiveLogBounds 8 (1000000/402741) 1
      (909460/1000000) (90947/100000) = true := by
    norm_num [checkPositiveLogBounds, binaryLogLowerRat,
      binaryLogUpperRat, oddLogPrefixRat, oddLogRemainderRat, Finset.sum_range_succ]
  have h := checkPositiveLogBounds_sound 8 (1000000/402741) 1
      (909460/1000000) (90947/100000) hc
  push_cast at h
  have he : (402741/1000000 : Real) = (1000000/402741 : Real)⁻¹ := by norm_num
  rw [he, Real.log_inv]
  linarith [h.1]

theorem log_floor_from_841000000 (D : Nat) (hD : 841000000 ≤ D) :
    (2055000/100000 : Real) ≤ Real.log (D : Real) := by
  have hc : checkPositiveLogBounds 8 (841000000 : Rat) 29
      (2055000/100000) (205503/10000) = true := by
    norm_num [checkPositiveLogBounds,binaryLogLowerRat,binaryLogUpperRat,
      oddLogPrefixRat,oddLogRemainderRat,Finset.sum_range_succ]
  have h := checkPositiveLogBounds_sound 8 (841000000 : Rat) 29
    (2055000/100000) (205503/10000) hc
  norm_num at h
  have hn : (841000000 : Nat) ≤ D := by omega
  have hR : (841000000 : Real) ≤ D := by exact_mod_cast hn
  have hh := h.1.trans (Real.log_le_log (by norm_num) hR)
  linarith only [hh]


def radius524 (D : Nat) : Nat := ⌈(402740/1000000 : Real)*fourthRoot D^3⌉₊




theorem radius_upper_841000000 (D : Nat) (hD : 841000000 ≤ D) :
    (radius524 D : Real) ≤ (402741/1000000 : Real)*fourthRoot D^3 := by
  have ht := fourthRoot_ge_17028 D hD
  have hc : (17028/100 : Real)^3 ≤ fourthRoot D^3 :=
    pow_le_pow_left₀ (by norm_num) ht 3
  have hceil : (radius524 D : Real) < (402740/1000000 : Real)*fourthRoot D^3+1 := by
    unfold radius524
    exact Nat.ceil_lt_add_one (by positivity)
  nlinarith only [hc,hceil]


theorem radius_guards_841000000 (D : Nat) (hD : 841000000 ≤ D) :
    10 ≤ radius524 D ∧ radius524 D < R D := by
  have ht := fourthRoot_ge_17028 D hD
  have hc : (17028/100 : Real)^3 ≤ fourthRoot D^3 :=
    pow_le_pow_left₀ (by norm_num) ht 3
  have hlo : (402740/1000000 : Real)*fourthRoot D^3 ≤ (radius524 D : Real) := by
    unfold radius524
    exact Nat.le_ceil _
  have hu := radius_upper_841000000 D hD
  have hR := R_ge_42569_cubes_841000000 D hD
  have h10 : (10 : Real) ≤ radius524 D := by nlinarith only [hlo,hc]
  have hlt : (radius524 D : Real) < R D := by nlinarith only [hu,hR,hc]
  exact ⟨by exact_mod_cast h10, by exact_mod_cast hlt⟩

theorem log_radius_upper_841000000 (D : Nat) (hD : 841000000 ≤ D) :
    Real.log (radius524 D) ≤ (3/4 : Real)*Real.log D-909460/1000000 := by
  have hi := fourthRoot_identities D
  have ht := fourthRoot_ge_17028 D hD
  have htpos : 0 < fourthRoot D := by linarith
  have hthin : (0 : Real) < radius524 D := by
    exact_mod_cast (show 0 < radius524 D by
      have h := (radius_guards_841000000 D hD).1
      omega)
  have h := Real.log_le_log hthin (radius_upper_841000000 D hD)
  rw [Real.log_mul (by norm_num : (402741/1000000 : Real) ≠ 0)
      (pow_ne_zero _ htpos.ne'),Real.log_pow] at h
  have hroot : 4*Real.log (fourthRoot D) = Real.log D := by
    have hh := congrArg Real.log hi.2.2
    rw [Real.log_pow] at hh
    simpa only [Nat.cast_ofNat] using hh
  norm_num only [Nat.cast_ofNat] at h
  linarith [log_radius524_factor]


theorem stronger_dimensions_841000000 (D : Nat) (hD : 841000000 ≤ D) :
    7500000 ≤ Phase485.S28 D ∧ 210000000 ≤ R D ∧
    28*Phase485.S28 D ≤ R D ∧ (R D : Real) ≤ (28000004/1000000 : Real)*Phase485.S28 D ∧
    1000 ≤ radius524 D ∧ 64*radius524 D ≤ 17*Phase485.S28 D := by
  have hs : 7500000 ≤ Phase485.S28 D := by unfold Phase485.S28 R envelopeR; omega
  have hr : 210000000 ≤ R D := by unfold R envelopeR; omega
  have h25 : 28*Phase485.S28 D ≤ R D := by unfold Phase485.S28; omega
  have hf : R D ≤ 28*Phase485.S28 D+27 := by unfold Phase485.S28; omega
  have hn : 1000000*R D ≤ 28000004*Phase485.S28 D := by omega
  have hnr : (1000000 : Real)*R D ≤ 28000004*Phase485.S28 D := by exact_mod_cast hn
  have hK : (R D : Real) ≤ (28000004/1000000 : Real)*Phase485.S28 D := by linarith
  let t := fourthRoot D
  have hi := fourthRoot_identities D
  have ht : (17028/100 : Real) ≤ t := fourthRoot_ge_17028 D hD
  have ht3 : (17028/100 : Real)^3 ≤ t^3 := pow_le_pow_left₀ (by norm_num) ht 3
  have hlo : (402740/1000000 : Real)*t^3 ≤ (radius524 D : Real) := by
    unfold radius524
    exact Nat.le_ceil _
  have h1000 : (1000 : Real) ≤ radius524 D := by nlinarith only [hlo,ht3]
  have hceil : (radius524 D : Real) ≤ (402741/1000000 : Real)*t^3 :=
    radius_upper_841000000 D hD
  have hfloor : D ≤ 112*Phase485.S28 D+111 := by unfold Phase485.S28 R envelopeR; omega
  have hfloorR : (D : Real) ≤ 112*(Phase485.S28 D : Real)+111 := by exact_mod_cast hfloor
  have hgap : (1/20 : Real) ≤ 17*t/112-64*(402741/1000000 : Real) := by
    linarith only [ht]
  have hm := mul_le_mul_of_nonneg_right hgap (pow_nonneg (show 0 ≤ t by linarith) 3)
  have he : t^4 = (D : Real) := hi.2.2
  have hrad : 64*(radius524 D : Real) ≤ 17*Phase485.S28 D := by
    rw [← he] at hfloorR
    nlinarith only [hm,hceil,hfloorR,ht3]
  exact ⟨hs,hr,h25,hK,by exact_mod_cast h1000,by exact_mod_cast hrad⟩


theorem count_le_sharp_841000000 (D : Nat) (hD : 841000000 ≤ D) :
    ellipsePaddedUpperCount D (radius524 D) (ellipseVerticalBound D (radius524 D)) ≤
      (517000/1000000 : Real)*(D : Real) := by
  let t := fourthRoot D
  let a : Real := 402741/1000000
  have hi := fourthRoot_identities D
  have ht : (17028/100 : Real) ≤ t := fourthRoot_ge_17028 D hD
  have htpos : 0 < t := by linarith
  have ht2 : 0 < t^2 := pow_pos htpos 2
  have hu : (radius524 D : Real) ≤ a*t^3 := radius_upper_841000000 D hD
  have hru : (radius524 D : Real)^2 ≤ (a*t^3)^2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hu 2
  have hpi : Real.pi ≤ (3141593/1000000 : Real) := by
    have h := Real.pi_lt_d20
    linarith
  have hp := mul_le_mul_of_nonneg_right hpi (sq_nonneg (radius524 D : Real))
  have hpi2 := mul_le_mul_of_nonneg_left hru (by norm_num : (0 : Real) ≤ 3141593/1000000)
  have hy : (ellipseVerticalBound D (radius524 D) : Real) ≤
      (radius524 D : Real)/Real.sqrt D := by
    unfold ellipseVerticalBound
    exact Nat.floor_le (by positivity)
  have hsqrt : Real.sqrt D = t^2 := hi.2.1.symm
  rw [hsqrt] at hy
  have hy2 := (le_div_iff₀ ht2).mp hy
  have ht6 : t^4*t^2=t^6 := by ring
  have hd : (D : Real)=t^4 := hi.2.2.symm
  have hsmall1 : (17028/100 : Real)*t^5 ≤ t^6 := by
    have h := mul_le_mul_of_nonneg_right ht (pow_nonneg htpos.le 5)
    nlinarith only [h]
  have hsmall3 : (17028/100 : Real)^3*t^3 ≤ t^6 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : Real) ≤ 17028/100) ht 3
    have hm := mul_le_mul_of_nonneg_right h (pow_nonneg htpos.le 3)
    nlinarith only [hm]
  have hsmall4 : (17028/100 : Real)^4*t^2 ≤ t^6 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : Real) ≤ 17028/100) ht 4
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

theorem count_le_841000000 (D : Nat) (hD : 841000000 ≤ D) :
    ellipsePaddedUpperCount D (radius524 D) (ellipseVerticalBound D (radius524 D)) ≤
      4*(D : Real) := by
  have h := count_le_sharp_841000000 D hD
  have hD0 : (0 : Real) ≤ D := by exact_mod_cast Nat.zero_le D
  linarith only [h,hD0]

theorem log_ratio_bounds_841000000 (D : Nat) (hD : 841000000 ≤ D) :
    0 ≤ Real.log ((R D : Real)/radius524 D) ∧
    Real.log ((R D : Real)/radius524 D) ≤ Real.log D := by
  have hthin : 0 < radius524 D := by
    have h := (radius_guards_841000000 D hD).1
    omega
  have hr := (radius_guards_841000000 D hD).2
  have hp : (0 : Real) < radius524 D := by exact_mod_cast hthin
  have hRp : (0 : Real) < R D := by exact_mod_cast (lt_trans hthin hr)
  have hlr := (log_R_bounds_sharp_841000000 D hD).2
  have hlp : 0 ≤ Real.log (radius524 D) :=
    Real.log_nonneg (by exact_mod_cast hthin)
  have hratio : (1 : Real) ≤ (R D : Real)/radius524 D := by
    apply (le_div_iff₀ hp).2
    simpa only [one_mul] using
      (show (radius524 D : Real) ≤ R D by exact_mod_cast hr.le)
  refine ⟨Real.log_nonneg hratio,?_⟩
  rw [Real.log_div hRp.ne' hp.ne']
  linarith


theorem endpoint_error_841000000 (D : Nat) (hD : 841000000 ≤ D) :
    2*((Phase485.S28 D : Real)-1)/(R D : Real)^2*
      (radius524 D+Real.log ((R D : Real)/radius524 D)) ≤ 676/1000000 := by
  have hd := dimensions_841000000 D hD
  have hr : (0 : Real) < R D := by exact_mod_cast (show 0 < R D by omega)
  have hs : (0 : Real) ≤ (Phase485.S28 D : Real)-1 := by
    have h : (500000 : Real) ≤ Phase485.S28 D := by exact_mod_cast hd.2.1
    linarith
  have hratio := log_ratio_bounds_841000000 D hD
  have hu := radius_upper_841000000 D hD
  have hcube := R_ge_42569_cubes_841000000 D hD
  have hnonneg : 0 ≤ fourthRoot D^3 :=
    pow_nonneg (fourthRoot_identities D).1 3
  have hrad : (radius524 D : Real) ≤ (9462/1000000 : Real)*R D := by
    nlinarith only [hu,hcube,hnonneg]
  have hlog := (div_le_iff₀ hr).mp (log_over_R_sharp_841000000 D hD)
  have hc : 2*((Phase485.S28 D : Real)-1) ≤ (2/28 : Real)*R D := by
    linarith [hd.2.2.2.2.2.2]
  have hpos : 0 ≤ (radius524 D : Real)+Real.log ((R D : Real)/radius524 D) :=
    add_nonneg (Nat.cast_nonneg _) hratio.1
  have hm := mul_le_mul_of_nonneg_right hc hpos
  have hsbound : (radius524 D : Real)+Real.log ((R D : Real)/radius524 D) ≤
      (9463/1000000 : Real)*R D := by linarith
  have he := mul_le_mul_of_nonneg_left hsbound hr.le
  have hdiv : 2*((Phase485.S28 D : Real)-1)*
      (radius524 D+Real.log ((R D : Real)/radius524 D))/(R D : Real)^2 ≤
      676/1000000 := by
    apply (div_le_iff₀ (sq_pos_of_pos hr)).2
    nlinarith only [hm,he,sq_nonneg (R D : Real)]
  convert hdiv using 1
  ring

theorem normalized_upper_841000000 (D : Nat) (hD : 841000000 ≤ D) :
    enderUpperB (R D) (Phase485.S28 D) (Phase485.S28 D) (radius524 D)
      (4*(D : Real))/comparisonScale (R D) (Phase485.S28 D) ≤
      (89/112 : Real)*Real.log D-104674/100000 := by
  have hd := dimensions_841000000 D hD
  have hRn : 0 < R D := by omega
  have hSn : 1 ≤ Phase485.S28 D := by omega
  have hr : (0 : Real) < R D := by exact_mod_cast hRn
  have hs : (0 : Real) ≤ Phase485.S28 D := Nat.cast_nonneg _
  rw [upperB_normalized _ _ _ _ hRn hSn (by have h := (radius_guards_841000000 D hD).1; omega)]
  have hfirst := count_log_error_841000000 D hD
  have hend := endpoint_error_841000000 D hD
  have hu := log_floor_from_841000000 D hD
  have hlogR := (log_R_bounds_sharp_841000000 D hD).2
  have hlogrho := log_radius_upper_841000000 D hD
  have hx : (Phase485.S28 D : Real)/R D ≤ 1/28 :=
    (div_le_iff₀ hr).2 (by linarith [hd.2.2.2.2.2.2])
  have hx0 : (0 : Real) ≤ (Phase485.S28 D : Real)/R D := by positivity
  have ha : 0 ≤ 1-(Phase485.S28 D : Real)/R D := by linarith
  have hrad := mul_le_mul_of_nonneg_left hlogrho ha
  have hcoef : (0 : Real) ≤ 2*((Phase485.S28 D : Real)-1)/R D := by
    apply div_nonneg _ hr.le
    have h : (1 : Real) ≤ Phase485.S28 D := by exact_mod_cast hSn
    linarith
  have hRlog := mul_le_mul_of_nonneg_left
    (sub_le_sub_right hlogR 1) hcoef
  have hdrop : 2*((Phase485.S28 D : Real)-1)/R D*
      (Real.log D-13862/10000-1) ≤
      2*((Phase485.S28 D : Real)/R D)*(Real.log D-23862/10000) := by
    have he : 2*((Phase485.S28 D : Real)-1)/R D ≤
        2*((Phase485.S28 D : Real)/R D) := by
      apply (div_le_iff₀ hr).2
      field_simp
    have hm := mul_le_mul_of_nonneg_right he
      (show 0 ≤ Real.log D-23862/10000 by linarith)
    convert hm using 1
    ring
  have hmain := mul_le_mul_of_nonneg_right hx
      /- Direct thin-radius logarithm, rather than a padded radius saving. -/
    (show 0 ≤ (5/4 : Real)*Real.log D-3862940/1000000 by linarith)
  nlinarith only [hfirst,hend,hrad,hRlog,hdrop,hmain]



open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

def table0 : List ℕ := [
  8932285, 14655569, 18649013, 21881172, 24653310, 27106931, 29322102, 31349413, 33223270,
  34968353, 36603083, 38141653, 39595273, 40972987, 42282215, 43529136, 44718963, 45856141,
  46944496, 47987349, 48987607, 49947829, 50870283, 51756987, 52609749, 53430194, 54219790,
  54979866, 55711630, 56416183, 57094533, 57747603, 58376242, 58981231, 59563291, 60123088,
  60661237, 61178310, 61674838, 62151313, 62608192, 63045901, 63464838, 63865371, 64247846,
  64612581, 64959877, 65290012, 65603244, 65899815, 66179949, 66443853, 66691721, 66923730,
  67140045, 67340817, 67526185, 67696275, 67851202, 67991070, 68115972, 68225990, 68321195,
  68401649, 68467406, 68518506, 68554983, 68576859, 68584150, 68576859, 68554983, 68518506,
  68467406, 68401649, 68321195, 68225990, 68115972, 67991070, 67851202, 67696275, 67526185,
  67340817, 67140045, 66923730, 66691721, 66443853, 66179949, 65899815, 65603244, 65290012,
  64959877, 64612581, 64247846, 63865371, 63464838, 63045901, 62608192, 62151313, 61674838,
  61178310, 60661237, 60123088, 59563291, 58981231, 58376242, 57747603, 57094533, 56416183,
  55711630, 54979866, 54219790, 53430194, 52609749, 51756987, 50870283, 49947829, 48987607,
  47987349, 46944496, 45856141, 44718963, 43529136, 42282215, 40972987, 39595273, 38141653,
  36603083, 34968353, 33223270, 31349413, 29322102, 27106931, 24653310, 21881172, 18649013,
  14655569, 8932285]

def table1 : List ℕ := [
  12874449, 17342187, 20826700, 23764499, 26339162, 28648760, 30753072, 32691764, 34492774,
  36176670, 37759124, 39252407, 40666343, 42008944, 43286850, 44505634, 45670028, 46784094,
  47851347, 48874855, 49857310, 50801097, 51708330, 52580903, 53420515, 54228695, 55006831,
  55756178, 56477884, 57172995, 57842471, 58487190, 59107964, 59705539, 60280605, 60833801,
  61365718, 61876905, 62367872, 62839091, 63291006, 63724025, 64138533, 64534885, 64913415,
  65274431, 65618225, 65945063, 66255199, 66548865, 66826278, 67087640, 67333137, 67562944,
  67777219, 67976109, 68159749, 68328262, 68481760, 68620342, 68744101, 68853115, 68947454,
  69027179, 69092340, 69142978, 69179125, 69200805, 69208030, 69200805, 69179125, 69142978,
  69092340, 69027179, 68947454, 68853115, 68744101, 68620342, 68481760, 68328262, 68159749,
  67976109, 67777219, 67562944, 67333137, 67087640, 66826278, 66548865, 66255199, 65945063,
  65618225, 65274431, 64913415, 64534885, 64138533, 63724025, 63291006, 62839091, 62367872,
  61876905, 61365718, 60833801, 60280605, 59705539, 59107964, 58487190, 57842471, 57172995,
  56477884, 55756178, 55006831, 54228695, 53420515, 52580903, 51708330, 50801097, 49857310,
  48874855, 47851347, 46784094, 45670028, 44505634, 43286850, 42008944, 40666343, 39252407,
  37759124, 36176670, 34492774, 32691764, 30753072, 28648760, 26339162, 23764499, 20826700,
  17342187, 12874449]

def width (v i : ℕ) : ℕ :=
  if v = 29000 then table0[i]?.getD 0 else table1[i]?.getD 0

theorem endpoints : (∑ i ∈ range 137, width 29000 i) = 7389423354 ∧
    (∑ i ∈ range 137, width 29530 i) = 7514951512 := by decide +kernel

theorem pointCheck : ∀ i ∈ range 137,
    ((width 29000 i : ℤ)^2 + 1000000000000*((i : ℤ)-68)^2 ≤ 402740^2*29000) ∧
    ((width 29530 i : ℤ)^2 + 1000000000000*((i : ℤ)-68)^2 ≤ 402740^2*29530) := by
  decide +kernel

def chord (v : ℝ) (i : ℕ) : ℝ :=
  ((29530-v)*width 29000 i+(v-29000)*width 29530 i)/530000000

/-- For a fixed row the allowed half-width is a square root of an
affine function of v = √D. The chord between certified endpoint widths
therefore fits throughout the interval. We verify this by squaring. -/
theorem chord_bound (v : ℝ) (hl : 29000 ≤ v) (hu : v ≤ 29530)
    (i : ℕ) (hi : i ∈ range 137) :
    (chord v i)^2 + ((i : ℝ)-68)^2 ≤ (402740/1000000 : ℝ)^2*v := by
  obtain ⟨ha,hb⟩ := pointCheck i hi
  have ha' := (Int.cast_le (R := ℝ)).mpr ha
  have hb' := (Int.cast_le (R := ℝ)).mpr hb
  push_cast at ha' hb'
  have h1 := mul_le_mul_of_nonneg_left ha' (sub_nonneg.mpr hu)
  have h2 := mul_le_mul_of_nonneg_left hb' (sub_nonneg.mpr hl)
  have h3 := mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl))
    (sq_nonneg ((width 29000 i : ℝ)-width 29530 i))
  unfold chord
  ring_nf at h1 h2 h3 ⊢
  linarith only [h1,h2,h3]

/-- Each symmetric integer row contributes at least twice its real
half-width minus one. Sum those rounding losses before comparing densities. -/
theorem chord_total (v : ℝ) (hl : 29000 ≤ v) (hu : v ≤ 29530) :
    (508929/1000000 : ℝ)*v^2 + 30000 ≤ ∑ i ∈ range 137, (2*(v*chord v i)-1) := by
  have ha : (∑ i ∈ range 137, (width 29000 i : ℝ)) = 7389423354 := by
    exact_mod_cast endpoints.1
  have hb : (∑ i ∈ range 137, (width 29530 i : ℝ)) = 7514951512 := by
    exact_mod_cast endpoints.2
  simp only [chord, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
    ← Finset.mul_sum, ← Finset.sum_div, sum_add_distrib, ha, hb]
  push_cast
  nlinarith only [hl, hu, sq_nonneg (v-29000), mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]

def strip (v : ℝ) (i : ℕ) : Finset (ℤ × ℤ) :=
  let m : ℤ := ⌊v*chord v i⌋
  Icc (-m) m ×ˢ {((i : ℤ)-68)}

theorem strip_card (v : ℝ) (i : ℕ) :
    2*(v*chord v i)-1 ≤ ((strip v i).card : ℝ) := by
  simp only [strip, card_product, card_singleton, mul_one, Int.card_Icc]
  have h := Int.lt_floor_add_one (v*chord v i)
  have h' : ⌊v*chord v i⌋ + 1 - -⌊v*chord v i⌋ ≤ ((⌊v*chord v i⌋ + 1 - -⌊v*chord v i⌋).toNat : ℤ) := by omega
  have hh := (Int.cast_le (R := ℝ)).mpr h'
  push_cast at hh
  linarith

theorem count_lower_841000000 (D : Nat) (hD : 841000000 ≤ D) (hmax : D < 872000000) :
    (508929/1000000 : Real)*(D : Real) + 30000 ≤ ((ellipsePairs D (radius524 D)).card : Real) := by
  let t := fourthRoot D
  let v := t^2
  have ht : (17028/100 : Real) ≤ t := fourthRoot_ge_17028 D hD
  have hd : v^2 = (D : ℝ) := by
    change (fourthRoot D ^ 2)^2 = _
    rw [← pow_mul]
    exact (fourthRoot_identities D).2.2
  have hl : 29000 ≤ v := by
    have hh : (841000000 : ℝ) ≤ D := by exact_mod_cast hD
    have hv : 0 ≤ v := sq_nonneg t
    by_contra! h
    have hp := mul_pos (sub_pos.mpr h) (show 0 < 29000 + v by linarith)
    nlinarith only [hh,hd,hp]
  have hu : v ≤ 29530 := by
    have hh : (D : ℝ) < 872000000 := by exact_mod_cast (show D < 872000000 by omega)
    nlinarith
  have hr : (402740/1000000 : ℝ)*t^3 ≤ radius524 D := by
    unfold radius524
    change (402740/1000000 : ℝ)*fourthRoot D^3 ≤ _
    exact Nat.le_ceil ((402740/1000000 : ℝ)*fourthRoot D^3)
  have hr2 := pow_le_pow_left₀ (show 0 ≤ (402740/1000000 : ℝ)*t^3 by
    have : 0 ≤ t := by linarith
    positivity) hr 2
  have hsub : (range 137).biUnion (strip v) ⊆ ellipsePairs D (radius524 D) := by
    rintro ⟨x,y⟩ hp
    obtain ⟨i,hi,hm⟩ := mem_biUnion.mp hp
    simp only [strip, mem_product, mem_Icc, mem_singleton] at hm
    obtain ⟨⟨hx,hy⟩,rfl⟩ := hm
    have hx' := (Int.cast_le (R := ℝ)).mpr hx
    have hy' := (Int.cast_le (R := ℝ)).mpr hy
    push_cast at hx' hy'
    have hf := Int.floor_le (v*chord v i)
    have hx2 : (x : ℝ)^2 ≤ (v*chord v i)^2 := by
      nlinarith only [mul_nonneg (show 0 ≤ v*chord v i - x by linarith)
        (show 0 ≤ v*chord v i + x by linarith)]
    apply (mem_ellipsePairs_iff D _ (by omega) _ _).2
    apply (Int.cast_le (R := ℝ)).mp
    push_cast
    rw [← hd]
    have hc := mul_le_mul_of_nonneg_left (chord_bound v hl hu i hi) (sq_nonneg v)
    have hrv : (402740/1000000 : ℝ)^2*v^3 ≤ (radius524 D : ℝ)^2 := by
      unfold v
      ring_nf at hr2 ⊢
      exact hr2
    ring_nf at hx2 hc hrv ⊢
    linarith only [hx2,hc,hrv]
  have hdis : Set.PairwiseDisjoint (↑(range 137) : Set ℕ) (strip v) := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro z hz hw
    simp only [strip,mem_product,mem_singleton] at hz hw
    omega
  have hh := card_le_card hsub
  rw [card_biUnion hdis] at hh
  calc
    _ = (508929/1000000 : ℝ)*v^2 + 30000 := by rw [hd]
    _ ≤ ∑ i ∈ range 137, (2*(v*chord v i)-1) := chord_total v hl hu
    _ ≤ ∑ i ∈ range 137, ((strip v i).card : ℝ) := sum_le_sum (fun i _ => strip_card v i)
    _ ≤ _ := by exact_mod_cast hh

theorem count_capacity_841000000 (D : Nat) (hD : 841000000 ≤ D) (hmax : D < 872000000) :
    2*R D+Phase485.S28 D < (ellipsePairs D (radius524 D)).card := by
  let C := (ellipsePairs D (radius524 D)).card
  have hD0 : 0 < D := by omega
  have hDp : (0 : Real) < D := by exact_mod_cast hD0
  have hlo := count_lower_841000000 D hD hmax
  have hrnat : 4*R D ≤ D := by unfold R envelopeR; omega
  have hsnat : 28*Phase485.S28 D ≤ R D := by unfold Phase485.S28; omega
  have hr : (4 : Real)*(R D : Real) ≤ D := by exact_mod_cast hrnat
  have hs : (28 : Real)*(Phase485.S28 D : Real) ≤ R D := by exact_mod_cast hsnat
  have hlt : (2 : Real)*(R D : Real)+(Phase485.S28 D : Real) < (C : Real) := by
    dsimp [C]
    linarith only [hlo,hr,hs,hDp]
  exact_mod_cast hlt

theorem gram_pos_841000000 (D : Nat) (hD : 841000000 ≤ D) (hmax : D < 872000000) :
    0 < (integerRectangularTraceGram
      (ellipsePairs D (radius524 D)) D (Phase485.S28 D) (R D) (Phase485.S28 D)).det := by
  have hc := count_capacity_841000000 D hD hmax
  exact ellipseIntegerTraceGram_det_pos_of_count
    D (radius524 D) (Phase485.S28 D) (R D) (Phase485.S28 D)
    (by omega)
    (by change 1 ≤ D/4; omega)
    (by change 1 ≤ D/4/28; omega)
    le_rfl
    (by omega)



end
end TenthDiscriminant.Phase524
