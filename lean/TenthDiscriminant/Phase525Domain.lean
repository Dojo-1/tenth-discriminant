import TenthDiscriminant.Phase485Aspect28Domain195

/-! Local aspect-28 estimates on the interval from 837000000 to 841000000. -/
namespace TenthDiscriminant.Phase525
open FirstCertificate FirstCertificate.Tuned Phase408 RadialCutoff
open scoped BigOperators Classical
set_option autoImplicit false
noncomputable section

theorem dimensions_837000000 (D : Nat) (hD : 837000000 ≤ D) :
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


theorem log_R_bounds_sharp_837000000 (D : Nat) (hD : 837000000 ≤ D) :
    Real.log D-13863/10000 ≤ Real.log (R D) ∧
    Real.log (R D) ≤ Real.log D-13862/10000 := by
  have hd := dimensions_837000000 D (by omega)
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

theorem fourthRoot_ge_17008 (D : Nat) (hD : 837000000 ≤ D) :
    (17008/100 : Real) ≤ fourthRoot D := by
  unfold fourthRoot
  apply Real.le_sqrt_of_sq_le
  apply Real.le_sqrt_of_sq_le
  have hd : (837000000 : Real) ≤ D := by exact_mod_cast hD
  linarith only [hd]

theorem R_ge_42519_cubes_837000000 (D : Nat) (hD : 837000000 ≤ D) :
    (42519/1000 : Real)*fourthRoot D^3 ≤ R D := by
  have hi := fourthRoot_identities D
  have ht := fourthRoot_ge_17008 D (by omega)
  have hc : (17008/100 : Real)^3 ≤ fourthRoot D^3 :=
    pow_le_pow_left₀ (by norm_num) ht 3
  have hgap : (4/1000 : Real) ≤ fourthRoot D-4*(42519/1000 : Real) := by linarith
  have hm := mul_le_mul_of_nonneg_right hgap (pow_nonneg hi.1 3)
  have hfloor : D ≤ 4*R D+3 := by unfold R envelopeR; omega
  have hf : (D : Real) ≤ 4*(R D : Real)+3 := by exact_mod_cast hfloor
  rw [← hi.2.2] at hf
  nlinarith only [hf,hm,hc]

theorem log_over_R_sharp_837000000 (D : Nat) (hD : 837000000 ≤ D) :
    Real.log D/(R D : Real) ≤ 1/1000000 := by
  have hi := fourthRoot_identities D
  have ht := fourthRoot_ge_17008 D (by omega)
  have htpos : 0 < fourthRoot D := by linarith
  have hR := R_ge_42519_cubes_837000000 D (by omega)
  have hRp : (0 : Real) < R D := by
    have hd := dimensions_837000000 D (by omega)
    exact_mod_cast (show 0 < R D by omega)
  have h2 : (17008/100 : Real)^2 ≤ fourthRoot D^2 :=
    pow_le_pow_left₀ (by norm_num) ht 2
  have hsq : (6/5 : Real) ≤ (42519/1000000000 : Real)*fourthRoot D^2 := by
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



theorem count_log_error_837000000 (D : Nat) (hD : 837000000 ≤ D) :
    Real.log (2*(4*(D : Real))*Phase485.S28 D)/(R D : Real) ≤ 3/1000000 := by
  have hd := dimensions_837000000 D (by omega)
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
  have hlog := (div_le_iff₀ hr).mp (log_over_R_sharp_837000000 D (by omega))
  have hR : (100000000 : Real) ≤ R D := by exact_mod_cast hd.1
  apply (div_le_iff₀ hr).2
  norm_num only [Nat.cast_ofNat] at hl
  linarith only [hl,h8,hlog,hR]

theorem log_radius525_factor :
    Real.log (402461/1000000 : Real) ≤ -910156/1000000 := by
  have hc : checkPositiveLogBounds 8 (1000000/402461) 1
      (910156/1000000) (91016/100000) = true := by
    norm_num [checkPositiveLogBounds, binaryLogLowerRat,
      binaryLogUpperRat, oddLogPrefixRat, oddLogRemainderRat, Finset.sum_range_succ]
  have h := checkPositiveLogBounds_sound 8 (1000000/402461) 1
      (910156/1000000) (91016/100000) hc
  push_cast at h
  have he : (402461/1000000 : Real) = (1000000/402461 : Real)⁻¹ := by norm_num
  rw [he, Real.log_inv]
  linarith [h.1]

theorem log_floor_from_837000000 (D : Nat) (hD : 837000000 ≤ D) :
    (2054530/100000 : Real) ≤ Real.log (D : Real) := by
  have hc : checkPositiveLogBounds 8 (837000000 : Rat) 29
      (2054530/100000) (205455/10000) = true := by
    norm_num [checkPositiveLogBounds,binaryLogLowerRat,binaryLogUpperRat,
      oddLogPrefixRat,oddLogRemainderRat,Finset.sum_range_succ]
  have h := checkPositiveLogBounds_sound 8 (837000000 : Rat) 29
    (2054530/100000) (205455/10000) hc
  norm_num at h
  have hn : (837000000 : Nat) ≤ D := by omega
  have hR : (837000000 : Real) ≤ D := by exact_mod_cast hn
  have hh := h.1.trans (Real.log_le_log (by norm_num) hR)
  linarith only [hh]


def radius525 (D : Nat) : Nat := ⌈(402460/1000000 : Real)*fourthRoot D^3⌉₊




theorem radius_upper_837000000 (D : Nat) (hD : 837000000 ≤ D) :
    (radius525 D : Real) ≤ (402461/1000000 : Real)*fourthRoot D^3 := by
  have ht := fourthRoot_ge_17008 D hD
  have hc : (17008/100 : Real)^3 ≤ fourthRoot D^3 :=
    pow_le_pow_left₀ (by norm_num) ht 3
  have hceil : (radius525 D : Real) < (402460/1000000 : Real)*fourthRoot D^3+1 := by
    unfold radius525
    exact Nat.ceil_lt_add_one (by positivity)
  nlinarith only [hc,hceil]


theorem radius_guards_837000000 (D : Nat) (hD : 837000000 ≤ D) :
    10 ≤ radius525 D ∧ radius525 D < R D := by
  have ht := fourthRoot_ge_17008 D hD
  have hc : (17008/100 : Real)^3 ≤ fourthRoot D^3 :=
    pow_le_pow_left₀ (by norm_num) ht 3
  have hlo : (402460/1000000 : Real)*fourthRoot D^3 ≤ (radius525 D : Real) := by
    unfold radius525
    exact Nat.le_ceil _
  have hu := radius_upper_837000000 D hD
  have hR := R_ge_42519_cubes_837000000 D hD
  have h10 : (10 : Real) ≤ radius525 D := by nlinarith only [hlo,hc]
  have hlt : (radius525 D : Real) < R D := by nlinarith only [hu,hR,hc]
  exact ⟨by exact_mod_cast h10, by exact_mod_cast hlt⟩

theorem log_radius_upper_837000000 (D : Nat) (hD : 837000000 ≤ D) :
    Real.log (radius525 D) ≤ (3/4 : Real)*Real.log D-910156/1000000 := by
  have hi := fourthRoot_identities D
  have ht := fourthRoot_ge_17008 D hD
  have htpos : 0 < fourthRoot D := by linarith
  have hthin : (0 : Real) < radius525 D := by
    exact_mod_cast (show 0 < radius525 D by
      have h := (radius_guards_837000000 D hD).1
      omega)
  have h := Real.log_le_log hthin (radius_upper_837000000 D hD)
  rw [Real.log_mul (by norm_num : (402461/1000000 : Real) ≠ 0)
      (pow_ne_zero _ htpos.ne'),Real.log_pow] at h
  have hroot : 4*Real.log (fourthRoot D) = Real.log D := by
    have hh := congrArg Real.log hi.2.2
    rw [Real.log_pow] at hh
    simpa only [Nat.cast_ofNat] using hh
  norm_num only [Nat.cast_ofNat] at h
  linarith [log_radius525_factor]


theorem stronger_dimensions_837000000 (D : Nat) (hD : 837000000 ≤ D) :
    7470000 ≤ Phase485.S28 D ∧ 209000000 ≤ R D ∧
    28*Phase485.S28 D ≤ R D ∧ (R D : Real) ≤ (28000004/1000000 : Real)*Phase485.S28 D ∧
    1000 ≤ radius525 D ∧ 64*radius525 D ≤ 17*Phase485.S28 D := by
  have hs : 7470000 ≤ Phase485.S28 D := by unfold Phase485.S28 R envelopeR; omega
  have hr : 209000000 ≤ R D := by unfold R envelopeR; omega
  have h25 : 28*Phase485.S28 D ≤ R D := by unfold Phase485.S28; omega
  have hf : R D ≤ 28*Phase485.S28 D+27 := by unfold Phase485.S28; omega
  have hn : 1000000*R D ≤ 28000004*Phase485.S28 D := by omega
  have hnr : (1000000 : Real)*R D ≤ 28000004*Phase485.S28 D := by exact_mod_cast hn
  have hK : (R D : Real) ≤ (28000004/1000000 : Real)*Phase485.S28 D := by linarith
  let t := fourthRoot D
  have hi := fourthRoot_identities D
  have ht : (17008/100 : Real) ≤ t := fourthRoot_ge_17008 D hD
  have ht3 : (17008/100 : Real)^3 ≤ t^3 := pow_le_pow_left₀ (by norm_num) ht 3
  have hlo : (402460/1000000 : Real)*t^3 ≤ (radius525 D : Real) := by
    unfold radius525
    exact Nat.le_ceil _
  have h1000 : (1000 : Real) ≤ radius525 D := by nlinarith only [hlo,ht3]
  have hceil : (radius525 D : Real) ≤ (402461/1000000 : Real)*t^3 :=
    radius_upper_837000000 D hD
  have hfloor : D ≤ 112*Phase485.S28 D+111 := by unfold Phase485.S28 R envelopeR; omega
  have hfloorR : (D : Real) ≤ 112*(Phase485.S28 D : Real)+111 := by exact_mod_cast hfloor
  have hgap : (1/20 : Real) ≤ 17*t/112-64*(402461/1000000 : Real) := by
    linarith only [ht]
  have hm := mul_le_mul_of_nonneg_right hgap (pow_nonneg (show 0 ≤ t by linarith) 3)
  have he : t^4 = (D : Real) := hi.2.2
  have hrad : 64*(radius525 D : Real) ≤ 17*Phase485.S28 D := by
    rw [← he] at hfloorR
    nlinarith only [hm,hceil,hfloorR,ht3]
  exact ⟨hs,hr,h25,hK,by exact_mod_cast h1000,by exact_mod_cast hrad⟩


theorem count_le_sharp_837000000 (D : Nat) (hD : 837000000 ≤ D) :
    ellipsePaddedUpperCount D (radius525 D) (ellipseVerticalBound D (radius525 D)) ≤
      (514000/1000000 : Real)*(D : Real) := by
  let t := fourthRoot D
  let a : Real := 402461/1000000
  have hi := fourthRoot_identities D
  have ht : (17008/100 : Real) ≤ t := fourthRoot_ge_17008 D hD
  have htpos : 0 < t := by linarith
  have ht2 : 0 < t^2 := pow_pos htpos 2
  have hu : (radius525 D : Real) ≤ a*t^3 := radius_upper_837000000 D hD
  have hru : (radius525 D : Real)^2 ≤ (a*t^3)^2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hu 2
  have hpi : Real.pi ≤ (3141593/1000000 : Real) := by
    have h := Real.pi_lt_d20
    linarith
  have hp := mul_le_mul_of_nonneg_right hpi (sq_nonneg (radius525 D : Real))
  have hpi2 := mul_le_mul_of_nonneg_left hru (by norm_num : (0 : Real) ≤ 3141593/1000000)
  have hy : (ellipseVerticalBound D (radius525 D) : Real) ≤
      (radius525 D : Real)/Real.sqrt D := by
    unfold ellipseVerticalBound
    exact Nat.floor_le (by positivity)
  have hsqrt : Real.sqrt D = t^2 := hi.2.1.symm
  rw [hsqrt] at hy
  have hy2 := (le_div_iff₀ ht2).mp hy
  have ht6 : t^4*t^2=t^6 := by ring
  have hd : (D : Real)=t^4 := hi.2.2.symm
  have hsmall1 : (17008/100 : Real)*t^5 ≤ t^6 := by
    have h := mul_le_mul_of_nonneg_right ht (pow_nonneg htpos.le 5)
    nlinarith only [h]
  have hsmall3 : (17008/100 : Real)^3*t^3 ≤ t^6 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : Real) ≤ 17008/100) ht 3
    have hm := mul_le_mul_of_nonneg_right h (pow_nonneg htpos.le 3)
    nlinarith only [hm]
  have hsmall4 : (17008/100 : Real)^4*t^2 ≤ t^6 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : Real) ≤ 17008/100) ht 4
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

theorem count_le_837000000 (D : Nat) (hD : 837000000 ≤ D) :
    ellipsePaddedUpperCount D (radius525 D) (ellipseVerticalBound D (radius525 D)) ≤
      4*(D : Real) := by
  have h := count_le_sharp_837000000 D hD
  have hD0 : (0 : Real) ≤ D := by exact_mod_cast Nat.zero_le D
  linarith only [h,hD0]

theorem log_ratio_bounds_837000000 (D : Nat) (hD : 837000000 ≤ D) :
    0 ≤ Real.log ((R D : Real)/radius525 D) ∧
    Real.log ((R D : Real)/radius525 D) ≤ Real.log D := by
  have hthin : 0 < radius525 D := by
    have h := (radius_guards_837000000 D hD).1
    omega
  have hr := (radius_guards_837000000 D hD).2
  have hp : (0 : Real) < radius525 D := by exact_mod_cast hthin
  have hRp : (0 : Real) < R D := by exact_mod_cast (lt_trans hthin hr)
  have hlr := (log_R_bounds_sharp_837000000 D hD).2
  have hlp : 0 ≤ Real.log (radius525 D) :=
    Real.log_nonneg (by exact_mod_cast hthin)
  have hratio : (1 : Real) ≤ (R D : Real)/radius525 D := by
    apply (le_div_iff₀ hp).2
    simpa only [one_mul] using
      (show (radius525 D : Real) ≤ R D by exact_mod_cast hr.le)
  refine ⟨Real.log_nonneg hratio,?_⟩
  rw [Real.log_div hRp.ne' hp.ne']
  linarith


theorem endpoint_error_837000000 (D : Nat) (hD : 837000000 ≤ D) :
    2*((Phase485.S28 D : Real)-1)/(R D : Real)^2*
      (radius525 D+Real.log ((R D : Real)/radius525 D)) ≤ 677/1000000 := by
  have hd := dimensions_837000000 D hD
  have hr : (0 : Real) < R D := by exact_mod_cast (show 0 < R D by omega)
  have hs : (0 : Real) ≤ (Phase485.S28 D : Real)-1 := by
    have h : (500000 : Real) ≤ Phase485.S28 D := by exact_mod_cast hd.2.1
    linarith
  have hratio := log_ratio_bounds_837000000 D hD
  have hu := radius_upper_837000000 D hD
  have hcube := R_ge_42519_cubes_837000000 D hD
  have hnonneg : 0 ≤ fourthRoot D^3 :=
    pow_nonneg (fourthRoot_identities D).1 3
  have hrad : (radius525 D : Real) ≤ (9466/1000000 : Real)*R D := by
    nlinarith only [hu,hcube,hnonneg]
  have hlog := (div_le_iff₀ hr).mp (log_over_R_sharp_837000000 D hD)
  have hc : 2*((Phase485.S28 D : Real)-1) ≤ (2/28 : Real)*R D := by
    linarith [hd.2.2.2.2.2.2]
  have hpos : 0 ≤ (radius525 D : Real)+Real.log ((R D : Real)/radius525 D) :=
    add_nonneg (Nat.cast_nonneg _) hratio.1
  have hm := mul_le_mul_of_nonneg_right hc hpos
  have hsbound : (radius525 D : Real)+Real.log ((R D : Real)/radius525 D) ≤
      (9467/1000000 : Real)*R D := by linarith
  have he := mul_le_mul_of_nonneg_left hsbound hr.le
  have hdiv : 2*((Phase485.S28 D : Real)-1)*
      (radius525 D+Real.log ((R D : Real)/radius525 D))/(R D : Real)^2 ≤
      677/1000000 := by
    apply (div_le_iff₀ (sq_pos_of_pos hr)).2
    nlinarith only [hm,he,sq_nonneg (R D : Real)]
  convert hdiv using 1
  ring

theorem normalized_upper_837000000 (D : Nat) (hD : 837000000 ≤ D) :
    enderUpperB (R D) (Phase485.S28 D) (Phase485.S28 D) (radius525 D)
      (4*(D : Real))/comparisonScale (R D) (Phase485.S28 D) ≤
      (89/112 : Real)*Real.log D-104741/100000 := by
  have hd := dimensions_837000000 D hD
  have hRn : 0 < R D := by omega
  have hSn : 1 ≤ Phase485.S28 D := by omega
  have hr : (0 : Real) < R D := by exact_mod_cast hRn
  have hs : (0 : Real) ≤ Phase485.S28 D := Nat.cast_nonneg _
  rw [upperB_normalized _ _ _ _ hRn hSn (by have h := (radius_guards_837000000 D hD).1; omega)]
  have hfirst := count_log_error_837000000 D hD
  have hend := endpoint_error_837000000 D hD
  have hu := log_floor_from_837000000 D hD
  have hlogR := (log_R_bounds_sharp_837000000 D hD).2
  have hlogrho := log_radius_upper_837000000 D hD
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
    (show 0 ≤ (5/4 : Real)*Real.log D-3862244/1000000 by linarith)
  nlinarith only [hfirst,hend,hrad,hRlog,hdrop,hmain]



open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

def table0 : List ℕ := [
  7868247, 14032437, 18163405, 21468798, 24288048, 26775162, 29015673, 31062989, 32953138,
  34711803, 36358070, 37906586, 39368887, 40754255, 42070290, 43323311, 44518640, 45660807,
  46753709, 47800725, 48804808, 49768557, 50694272, 51584002, 52439577, 53262644, 54054688,
  54817053, 55550961, 56257526, 56937767, 57592615, 58222927, 58829493, 59413039, 59974238,
  60513711, 61032035, 61529743, 62007332, 62465264, 62903968, 63323844, 63725264, 64108574,
  64474097, 64822135, 65152968, 65466856, 65764042, 66044752, 66309194, 66557563, 66790039,
  67006785, 67207955, 67393688, 67564112, 67719342, 67859482, 67984625, 68094855, 68190243,
  68270852, 68336734, 68387932, 68424478, 68446397, 68453701, 68446397, 68424478, 68387932,
  68336734, 68270852, 68190243, 68094855, 67984625, 67859482, 67719342, 67564112, 67393688,
  67207955, 67006785, 66790039, 66557563, 66309194, 66044752, 65764042, 65466856, 65152968,
  64822135, 64474097, 64108574, 63725264, 63323844, 62903968, 62465264, 62007332, 61529743,
  61032035, 60513711, 59974238, 59413039, 58829493, 58222927, 57592615, 56937767, 56257526,
  55550961, 54817053, 54054688, 53262644, 52439577, 51584002, 50694272, 49768557, 48804808,
  47800725, 46753709, 45660807, 44518640, 43323311, 42070290, 40754255, 39368887, 37906586,
  36358070, 34711803, 32953138, 31062989, 29015673, 26775162, 24288048, 21468798, 18163405,
  14032437, 7868247]

def table1 : List ℕ := [
  8558475, 14430782, 18472885, 21731256, 24520348, 26986061, 29210400, 31244959, 33124726,
  34874740, 36513661, 38055847, 39512624, 40893122, 42204827, 43453969, 44645800, 45784795,
  46874806, 47919176, 48920828, 49882336, 50805978, 51693785, 52547573, 53368975, 54159463,
  54920374, 55652919, 56358207, 57037246, 57690965, 58320215, 58925779, 59508381, 60068689,
  60607322, 61124851, 61621810, 62098691, 62555954, 62994027, 63413306, 63814163, 64196943,
  64561966, 64909533, 65239922, 65553394, 65850189, 66130533, 66394634, 66642685, 66874864,
  67091336, 67292254, 67477755, 67647967, 67803005, 67942972, 68067962, 68178057, 68273329,
  68353840, 68419642, 68470778, 68507280, 68529172, 68536468, 68529172, 68507280, 68470778,
  68419642, 68353840, 68273329, 68178057, 68067962, 67942972, 67803005, 67647967, 67477755,
  67292254, 67091336, 66874864, 66642685, 66394634, 66130533, 65850189, 65553394, 65239922,
  64909533, 64561966, 64196943, 63814163, 63413306, 62994027, 62555954, 62098691, 61621810,
  61124851, 60607322, 60068689, 59508381, 58925779, 58320215, 57690965, 57037246, 56358207,
  55652919, 54920374, 54159463, 53368975, 52547573, 51693785, 50805978, 49882336, 48920828,
  47919176, 46874806, 45784795, 44645800, 43453969, 42204827, 40893122, 39512624, 38055847,
  36513661, 34874740, 33124726, 31244959, 29210400, 26986061, 24520348, 21731256, 18472885,
  14430782, 8558475]

def width (v i : ℕ) : ℕ :=
  if v = 28930 then table0[i]?.getD 0 else table1[i]?.getD 0

theorem endpoints : (∑ i ∈ range 137, width 28930 i) = 7362329717 ∧
    (∑ i ∈ range 137, width 29000 i) = 7379566684 := by decide +kernel

theorem pointCheck : ∀ i ∈ range 137,
    ((width 28930 i : ℤ)^2 + 1000000000000*((i : ℤ)-68)^2 ≤ 402460^2*28930) ∧
    ((width 29000 i : ℤ)^2 + 1000000000000*((i : ℤ)-68)^2 ≤ 402460^2*29000) := by
  decide +kernel

def chord (v : ℝ) (i : ℕ) : ℝ :=
  ((29000-v)*width 28930 i+(v-28930)*width 29000 i)/70000000

/-- For a fixed row the allowed half-width is a square root of an
affine function of v = √D. The chord between certified endpoint widths
therefore fits throughout the interval. We verify this by squaring. -/
theorem chord_bound (v : ℝ) (hl : 28930 ≤ v) (hu : v ≤ 29000)
    (i : ℕ) (hi : i ∈ range 137) :
    (chord v i)^2 + ((i : ℝ)-68)^2 ≤ (402460/1000000 : ℝ)^2*v := by
  obtain ⟨ha,hb⟩ := pointCheck i hi
  have ha' := (Int.cast_le (R := ℝ)).mpr ha
  have hb' := (Int.cast_le (R := ℝ)).mpr hb
  push_cast at ha' hb'
  have h1 := mul_le_mul_of_nonneg_left ha' (sub_nonneg.mpr hu)
  have h2 := mul_le_mul_of_nonneg_left hb' (sub_nonneg.mpr hl)
  have h3 := mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl))
    (sq_nonneg ((width 28930 i : ℝ)-width 29000 i))
  unfold chord
  ring_nf at h1 h2 h3 ⊢
  linarith only [h1,h2,h3]

/-- Each symmetric integer row contributes at least twice its real
half-width minus one. Sum those rounding losses before comparing densities. -/
theorem chord_total (v : ℝ) (hl : 28930 ≤ v) (hu : v ≤ 29000) :
    (508929/1000000 : ℝ)*v^2 + 4000 ≤ ∑ i ∈ range 137, (2*(v*chord v i)-1) := by
  have ha : (∑ i ∈ range 137, (width 28930 i : ℝ)) = 7362329717 := by
    exact_mod_cast endpoints.1
  have hb : (∑ i ∈ range 137, (width 29000 i : ℝ)) = 7379566684 := by
    exact_mod_cast endpoints.2
  simp only [chord, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
    ← Finset.mul_sum, ← Finset.sum_div, sum_add_distrib, ha, hb]
  push_cast
  nlinarith only [hl, hu, sq_nonneg (v-28930), mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]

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

theorem count_lower_837000000 (D : Nat) (hD : 837000000 ≤ D) (hmax : D < 841000000) :
    (508929/1000000 : Real)*(D : Real) + 4000 ≤ ((ellipsePairs D (radius525 D)).card : Real) := by
  let t := fourthRoot D
  let v := t^2
  have ht : (17008/100 : Real) ≤ t := fourthRoot_ge_17008 D hD
  have hd : v^2 = (D : ℝ) := by
    change (fourthRoot D ^ 2)^2 = _
    rw [← pow_mul]
    exact (fourthRoot_identities D).2.2
  have hl : 28930 ≤ v := by
    have hh : (837000000 : ℝ) ≤ D := by exact_mod_cast hD
    have hv : 0 ≤ v := sq_nonneg t
    by_contra! h
    have hp := mul_pos (sub_pos.mpr h) (show 0 < 28930 + v by linarith)
    nlinarith only [hh,hd,hp]
  have hu : v ≤ 29000 := by
    have hh : (D : ℝ) < 841000000 := by exact_mod_cast (show D < 841000000 by omega)
    nlinarith
  have hr : (402460/1000000 : ℝ)*t^3 ≤ radius525 D := by
    unfold radius525
    change (402460/1000000 : ℝ)*fourthRoot D^3 ≤ _
    exact Nat.le_ceil ((402460/1000000 : ℝ)*fourthRoot D^3)
  have hr2 := pow_le_pow_left₀ (show 0 ≤ (402460/1000000 : ℝ)*t^3 by
    have : 0 ≤ t := by linarith
    positivity) hr 2
  have hsub : (range 137).biUnion (strip v) ⊆ ellipsePairs D (radius525 D) := by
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
    have hrv : (402460/1000000 : ℝ)^2*v^3 ≤ (radius525 D : ℝ)^2 := by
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
    _ = (508929/1000000 : ℝ)*v^2 + 4000 := by rw [hd]
    _ ≤ ∑ i ∈ range 137, (2*(v*chord v i)-1) := chord_total v hl hu
    _ ≤ ∑ i ∈ range 137, ((strip v i).card : ℝ) := sum_le_sum (fun i _ => strip_card v i)
    _ ≤ _ := by exact_mod_cast hh

theorem count_capacity_837000000 (D : Nat) (hD : 837000000 ≤ D) (hmax : D < 841000000) :
    2*R D+Phase485.S28 D < (ellipsePairs D (radius525 D)).card := by
  let C := (ellipsePairs D (radius525 D)).card
  have hD0 : 0 < D := by omega
  have hDp : (0 : Real) < D := by exact_mod_cast hD0
  have hlo := count_lower_837000000 D hD hmax
  have hrnat : 4*R D ≤ D := by unfold R envelopeR; omega
  have hsnat : 28*Phase485.S28 D ≤ R D := by unfold Phase485.S28; omega
  have hr : (4 : Real)*(R D : Real) ≤ D := by exact_mod_cast hrnat
  have hs : (28 : Real)*(Phase485.S28 D : Real) ≤ R D := by exact_mod_cast hsnat
  have hlt : (2 : Real)*(R D : Real)+(Phase485.S28 D : Real) < (C : Real) := by
    dsimp [C]
    linarith only [hlo,hr,hs,hDp]
  exact_mod_cast hlt

theorem gram_pos_837000000 (D : Nat) (hD : 837000000 ≤ D) (hmax : D < 841000000) :
    0 < (integerRectangularTraceGram
      (ellipsePairs D (radius525 D)) D (Phase485.S28 D) (R D) (Phase485.S28 D)).det := by
  have hc := count_capacity_837000000 D hD hmax
  exact ellipseIntegerTraceGram_det_pos_of_count
    D (radius525 D) (Phase485.S28 D) (R D) (Phase485.S28 D)
    (by omega)
    (by change 1 ≤ D/4; omega)
    (by change 1 ≤ D/4/28; omega)
    le_rfl
    (by omega)



end
end TenthDiscriminant.Phase525
