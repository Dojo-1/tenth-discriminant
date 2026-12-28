import TenthDiscriminant.Phase485Aspect28Domain195

/-! Local aspect-28 estimates on the interval from 173^4 to 175^4. -/
namespace TenthDiscriminant.Phase514
open FirstCertificate FirstCertificate.Tuned Phase408 RadialCutoff
open scoped BigOperators Classical
set_option autoImplicit false
noncomputable section

theorem dimensions_173 (D : Nat) (hD : 895745041 ≤ D) :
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


theorem log_R_bounds_sharp_173 (D : Nat) (hD : 895745041 ≤ D) :
    Real.log D-13863/10000 ≤ Real.log (R D) ∧
    Real.log (R D) ≤ Real.log D-13862/10000 := by
  have hd := dimensions_173 D (by omega)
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

theorem fourthRoot_ge_1730 (D : Nat) (hD : 895745041 ≤ D) :
    (1730/10 : Real) ≤ fourthRoot D := by
  unfold fourthRoot
  apply Real.le_sqrt_of_sq_le
  apply Real.le_sqrt_of_sq_le
  have hd : (895745041 : Real) ≤ D := by exact_mod_cast hD
  linarith only [hd]

theorem R_ge_43249_cubes_173 (D : Nat) (hD : 895745041 ≤ D) :
    (43249/1000 : Real)*fourthRoot D^3 ≤ R D := by
  have hi := fourthRoot_identities D
  have ht := fourthRoot_ge_1730 D (by omega)
  have hc : (1730/10 : Real)^3 ≤ fourthRoot D^3 :=
    pow_le_pow_left₀ (by norm_num) ht 3
  have hgap : (4/1000 : Real) ≤ fourthRoot D-4*(43249/1000 : Real) := by linarith
  have hm := mul_le_mul_of_nonneg_right hgap (pow_nonneg hi.1 3)
  have hfloor : D ≤ 4*R D+3 := by unfold R envelopeR; omega
  have hf : (D : Real) ≤ 4*(R D : Real)+3 := by exact_mod_cast hfloor
  rw [← hi.2.2] at hf
  nlinarith only [hf,hm,hc]

theorem log_over_R_sharp_173 (D : Nat) (hD : 895745041 ≤ D) :
    Real.log D/(R D : Real) ≤ 1/1000000 := by
  have hi := fourthRoot_identities D
  have ht := fourthRoot_ge_1730 D (by omega)
  have htpos : 0 < fourthRoot D := by linarith
  have hR := R_ge_43249_cubes_173 D (by omega)
  have hRp : (0 : Real) < R D := by
    have hd := dimensions_173 D (by omega)
    exact_mod_cast (show 0 < R D by omega)
  have h2 : (1730/10 : Real)^2 ≤ fourthRoot D^2 :=
    pow_le_pow_left₀ (by norm_num) ht 2
  have hsq : (6/5 : Real) ≤ (43249/1000000000 : Real)*fourthRoot D^2 := by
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



theorem count_log_error_173 (D : Nat) (hD : 895745041 ≤ D) :
    Real.log (2*(4*(D : Real))*Phase485.S28 D)/(R D : Real) ≤ 3/1000000 := by
  have hd := dimensions_173 D (by omega)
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
  have hlog := (div_le_iff₀ hr).mp (log_over_R_sharp_173 D (by omega))
  have hR : (100000000 : Real) ≤ R D := by exact_mod_cast hd.1
  apply (div_le_iff₀ hr).2
  norm_num only [Nat.cast_ofNat] at hl
  linarith only [hl,h8,hlog,hR]

theorem log_radius173_factor :
    Real.log (403001/1000000 : Real) ≤ -90881/100000 := by
  have hc : checkPositiveLogBounds 8 (1000000/403001) 1
      (90881/100000) (90885/100000) = true := by
    norm_num [checkPositiveLogBounds, binaryLogLowerRat,
      binaryLogUpperRat, oddLogPrefixRat, oddLogRemainderRat, Finset.sum_range_succ]
  have h := checkPositiveLogBounds_sound 8 (1000000/403001) 1
      (90881/100000) (90885/100000) hc
  push_cast at h
  have he : (403001/1000000 : Real) = (1000000/403001 : Real)⁻¹ := by norm_num
  rw [he, Real.log_inv]
  linarith [h.1]

theorem log_floor_from_173 (D : Nat) (hD : 895745041 ≤ D) :
    (206131/10000 : Real) ≤ Real.log (D : Real) := by
  have hc : checkPositiveLogBounds 8 (895745041 : Rat) 29
      (206131/10000) (206140/10000) = true := by
    norm_num [checkPositiveLogBounds,binaryLogLowerRat,binaryLogUpperRat,
      oddLogPrefixRat,oddLogRemainderRat,Finset.sum_range_succ]
  have h := checkPositiveLogBounds_sound 8 (895745041 : Rat) 29
    (206131/10000) (206140/10000) hc
  norm_num at h
  have hn : (895745041 : Nat) ≤ D := by omega
  have hR : (895745041 : Real) ≤ D := by exact_mod_cast hn
  have hh := h.1.trans (Real.log_le_log (by norm_num) hR)
  linarith only [hh]


def radius173 (D : Nat) : Nat := ⌈(403000/1000000 : Real)*fourthRoot D^3⌉₊




theorem radius_upper_173 (D : Nat) (hD : 895745041 ≤ D) :
    (radius173 D : Real) ≤ (403001/1000000 : Real)*fourthRoot D^3 := by
  have ht := fourthRoot_ge_1730 D hD
  have hc : (1730/10 : Real)^3 ≤ fourthRoot D^3 :=
    pow_le_pow_left₀ (by norm_num) ht 3
  have hceil : (radius173 D : Real) < (403000/1000000 : Real)*fourthRoot D^3+1 := by
    unfold radius173
    exact Nat.ceil_lt_add_one (by positivity)
  nlinarith only [hc,hceil]


theorem radius_guards_173 (D : Nat) (hD : 895745041 ≤ D) :
    10 ≤ radius173 D ∧ radius173 D < R D := by
  have ht := fourthRoot_ge_1730 D hD
  have hc : (1730/10 : Real)^3 ≤ fourthRoot D^3 :=
    pow_le_pow_left₀ (by norm_num) ht 3
  have hlo : (403000/1000000 : Real)*fourthRoot D^3 ≤ (radius173 D : Real) := by
    unfold radius173
    exact Nat.le_ceil _
  have hu := radius_upper_173 D hD
  have hR := R_ge_43249_cubes_173 D hD
  have h10 : (10 : Real) ≤ radius173 D := by nlinarith only [hlo,hc]
  have hlt : (radius173 D : Real) < R D := by nlinarith only [hu,hR,hc]
  exact ⟨by exact_mod_cast h10, by exact_mod_cast hlt⟩

theorem log_radius_upper_173 (D : Nat) (hD : 895745041 ≤ D) :
    Real.log (radius173 D) ≤ (3/4 : Real)*Real.log D-90881/100000 := by
  have hi := fourthRoot_identities D
  have ht := fourthRoot_ge_1730 D hD
  have htpos : 0 < fourthRoot D := by linarith
  have hthin : (0 : Real) < radius173 D := by
    exact_mod_cast (show 0 < radius173 D by
      have h := (radius_guards_173 D hD).1
      omega)
  have h := Real.log_le_log hthin (radius_upper_173 D hD)
  rw [Real.log_mul (by norm_num : (403001/1000000 : Real) ≠ 0)
      (pow_ne_zero _ htpos.ne'),Real.log_pow] at h
  have hroot : 4*Real.log (fourthRoot D) = Real.log D := by
    have hh := congrArg Real.log hi.2.2
    rw [Real.log_pow] at hh
    simpa only [Nat.cast_ofNat] using hh
  norm_num only [Nat.cast_ofNat] at h
  linarith [log_radius173_factor]


theorem stronger_dimensions_173 (D : Nat) (hD : 895745041 ≤ D) :
    7900000 ≤ Phase485.S28 D ∧ 223000000 ≤ R D ∧
    28*Phase485.S28 D ≤ R D ∧ (R D : Real) ≤ (28000004/1000000 : Real)*Phase485.S28 D ∧
    1000 ≤ radius173 D ∧ 64*radius173 D ≤ 17*Phase485.S28 D := by
  have hs : 7900000 ≤ Phase485.S28 D := by unfold Phase485.S28 R envelopeR; omega
  have hr : 223000000 ≤ R D := by unfold R envelopeR; omega
  have h25 : 28*Phase485.S28 D ≤ R D := by unfold Phase485.S28; omega
  have hf : R D ≤ 28*Phase485.S28 D+27 := by unfold Phase485.S28; omega
  have hn : 1000000*R D ≤ 28000004*Phase485.S28 D := by omega
  have hnr : (1000000 : Real)*R D ≤ 28000004*Phase485.S28 D := by exact_mod_cast hn
  have hK : (R D : Real) ≤ (28000004/1000000 : Real)*Phase485.S28 D := by linarith
  let t := fourthRoot D
  have hi := fourthRoot_identities D
  have ht : (1730/10 : Real) ≤ t := fourthRoot_ge_1730 D hD
  have ht3 : (1730/10 : Real)^3 ≤ t^3 := pow_le_pow_left₀ (by norm_num) ht 3
  have hlo : (403000/1000000 : Real)*t^3 ≤ (radius173 D : Real) := by
    unfold radius173
    exact Nat.le_ceil _
  have h1000 : (1000 : Real) ≤ radius173 D := by nlinarith only [hlo,ht3]
  have hceil : (radius173 D : Real) ≤ (403001/1000000 : Real)*t^3 :=
    radius_upper_173 D hD
  have hfloor : D ≤ 112*Phase485.S28 D+111 := by unfold Phase485.S28 R envelopeR; omega
  have hfloorR : (D : Real) ≤ 112*(Phase485.S28 D : Real)+111 := by exact_mod_cast hfloor
  have hgap : (1/20 : Real) ≤ 17*t/112-64*(403001/1000000 : Real) := by
    linarith only [ht]
  have hm := mul_le_mul_of_nonneg_right hgap (pow_nonneg (show 0 ≤ t by linarith) 3)
  have he : t^4 = (D : Real) := hi.2.2
  have hrad : 64*(radius173 D : Real) ≤ 17*Phase485.S28 D := by
    rw [← he] at hfloorR
    nlinarith only [hm,hceil,hfloorR,ht3]
  exact ⟨hs,hr,h25,hK,by exact_mod_cast h1000,by exact_mod_cast hrad⟩


theorem count_le_sharp_173 (D : Nat) (hD : 895745041 ≤ D) :
    ellipsePaddedUpperCount D (radius173 D) (ellipseVerticalBound D (radius173 D)) ≤
      (517000/1000000 : Real)*(D : Real) := by
  let t := fourthRoot D
  let a : Real := 403001/1000000
  have hi := fourthRoot_identities D
  have ht : (1730/10 : Real) ≤ t := fourthRoot_ge_1730 D hD
  have htpos : 0 < t := by linarith
  have ht2 : 0 < t^2 := pow_pos htpos 2
  have hu : (radius173 D : Real) ≤ a*t^3 := radius_upper_173 D hD
  have hru : (radius173 D : Real)^2 ≤ (a*t^3)^2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hu 2
  have hpi : Real.pi ≤ (3141593/1000000 : Real) := by
    have h := Real.pi_lt_d20
    linarith
  have hp := mul_le_mul_of_nonneg_right hpi (sq_nonneg (radius173 D : Real))
  have hpi2 := mul_le_mul_of_nonneg_left hru (by norm_num : (0 : Real) ≤ 3141593/1000000)
  have hy : (ellipseVerticalBound D (radius173 D) : Real) ≤
      (radius173 D : Real)/Real.sqrt D := by
    unfold ellipseVerticalBound
    exact Nat.floor_le (by positivity)
  have hsqrt : Real.sqrt D = t^2 := hi.2.1.symm
  rw [hsqrt] at hy
  have hy2 := (le_div_iff₀ ht2).mp hy
  have ht6 : t^4*t^2=t^6 := by ring
  have hd : (D : Real)=t^4 := hi.2.2.symm
  have hsmall1 : (1730/10 : Real)*t^5 ≤ t^6 := by
    have h := mul_le_mul_of_nonneg_right ht (pow_nonneg htpos.le 5)
    nlinarith only [h]
  have hsmall3 : (1730/10 : Real)^3*t^3 ≤ t^6 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : Real) ≤ 1730/10) ht 3
    have hm := mul_le_mul_of_nonneg_right h (pow_nonneg htpos.le 3)
    nlinarith only [hm]
  have hsmall4 : (1730/10 : Real)^4*t^2 ≤ t^6 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : Real) ≤ 1730/10) ht 4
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

theorem count_le_173 (D : Nat) (hD : 895745041 ≤ D) :
    ellipsePaddedUpperCount D (radius173 D) (ellipseVerticalBound D (radius173 D)) ≤
      4*(D : Real) := by
  have h := count_le_sharp_173 D hD
  have hD0 : (0 : Real) ≤ D := by exact_mod_cast Nat.zero_le D
  linarith only [h,hD0]

theorem log_ratio_bounds_173 (D : Nat) (hD : 895745041 ≤ D) :
    0 ≤ Real.log ((R D : Real)/radius173 D) ∧
    Real.log ((R D : Real)/radius173 D) ≤ Real.log D := by
  have hthin : 0 < radius173 D := by
    have h := (radius_guards_173 D hD).1
    omega
  have hr := (radius_guards_173 D hD).2
  have hp : (0 : Real) < radius173 D := by exact_mod_cast hthin
  have hRp : (0 : Real) < R D := by exact_mod_cast (lt_trans hthin hr)
  have hlr := (log_R_bounds_sharp_173 D hD).2
  have hlp : 0 ≤ Real.log (radius173 D) :=
    Real.log_nonneg (by exact_mod_cast hthin)
  have hratio : (1 : Real) ≤ (R D : Real)/radius173 D := by
    apply (le_div_iff₀ hp).2
    simpa only [one_mul] using
      (show (radius173 D : Real) ≤ R D by exact_mod_cast hr.le)
  refine ⟨Real.log_nonneg hratio,?_⟩
  rw [Real.log_div hRp.ne' hp.ne']
  linarith


theorem endpoint_error_173 (D : Nat) (hD : 895745041 ≤ D) :
    2*((Phase485.S28 D : Real)-1)/(R D : Real)^2*
      (radius173 D+Real.log ((R D : Real)/radius173 D)) ≤ 667/1000000 := by
  have hd := dimensions_173 D hD
  have hr : (0 : Real) < R D := by exact_mod_cast (show 0 < R D by omega)
  have hs : (0 : Real) ≤ (Phase485.S28 D : Real)-1 := by
    have h : (500000 : Real) ≤ Phase485.S28 D := by exact_mod_cast hd.2.1
    linarith
  have hratio := log_ratio_bounds_173 D hD
  have hu := radius_upper_173 D hD
  have hcube := R_ge_43249_cubes_173 D hD
  have hnonneg : 0 ≤ fourthRoot D^3 :=
    pow_nonneg (fourthRoot_identities D).1 3
  have hrad : (radius173 D : Real) ≤ (9319/1000000 : Real)*R D := by
    nlinarith only [hu,hcube,hnonneg]
  have hlog := (div_le_iff₀ hr).mp (log_over_R_sharp_173 D hD)
  have hc : 2*((Phase485.S28 D : Real)-1) ≤ (2/28 : Real)*R D := by
    linarith [hd.2.2.2.2.2.2]
  have hpos : 0 ≤ (radius173 D : Real)+Real.log ((R D : Real)/radius173 D) :=
    add_nonneg (Nat.cast_nonneg _) hratio.1
  have hm := mul_le_mul_of_nonneg_right hc hpos
  have hsbound : (radius173 D : Real)+Real.log ((R D : Real)/radius173 D) ≤
      (9320/1000000 : Real)*R D := by linarith
  have he := mul_le_mul_of_nonneg_left hsbound hr.le
  have hdiv : 2*((Phase485.S28 D : Real)-1)*
      (radius173 D+Real.log ((R D : Real)/radius173 D))/(R D : Real)^2 ≤
      667/1000000 := by
    apply (div_le_iff₀ (sq_pos_of_pos hr)).2
    nlinarith only [hm,he,sq_nonneg (R D : Real)]
  convert hdiv using 1
  ring

theorem normalized_upper_173 (D : Nat) (hD : 895745041 ≤ D) :
    enderUpperB (R D) (Phase485.S28 D) (Phase485.S28 D) (radius173 D)
      (4*(D : Real))/comparisonScale (R D) (Phase485.S28 D) ≤
      (89/112 : Real)*Real.log D-104612/100000 := by
  have hd := dimensions_173 D hD
  have hRn : 0 < R D := by omega
  have hSn : 1 ≤ Phase485.S28 D := by omega
  have hr : (0 : Real) < R D := by exact_mod_cast hRn
  have hs : (0 : Real) ≤ Phase485.S28 D := Nat.cast_nonneg _
  rw [upperB_normalized _ _ _ _ hRn hSn (by have h := (radius_guards_173 D hD).1; omega)]
  have hfirst := count_log_error_173 D hD
  have hend := endpoint_error_173 D hD
  have hu := log_floor_from_173 D hD
  have hlogR := (log_R_bounds_sharp_173 D hD).2
  have hlogrho := log_radius_upper_173 D hD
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
    (show 0 ≤ (5/4 : Real)*Real.log D-386359/100000 by linarith)
  nlinarith only [hfirst,hend,hrad,hRlog,hdrop,hmain]



open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

def table0 : List ℕ := [
  9986939, 15386323, 19280533, 22466396, 25213864, 27653914, 29861998, 31886344, 33760020,
  35506886, 37144837, 38687710, 40146468, 41529976, 42845524, 44099194, 45296125, 46440703,
  47536711, 48587436, 49595755, 50564206, 51495038, 52390256, 53251656, 54080855, 54879312,
  55648350, 56389174, 57102880, 57790474, 58452878, 59090938, 59705434, 60297089, 60866566,
  61414484, 61941415, 62447889, 62934402, 63401411, 63849345, 64278604, 64689558, 65082554,
  65457917, 65815947, 66156926, 66481117, 66788763, 67080093, 67355318, 67614635, 67858226,
  68086261, 68298894, 68496269, 68678518, 68845762, 68998108, 69135656, 69258493, 69366699,
  69460340, 69539477, 69604159, 69654425, 69690307, 69711827, 69719000, 69711827, 69690307,
  69654425, 69604159, 69539477, 69460340, 69366699, 69258493, 69135656, 68998108, 68845762,
  68678518, 68496269, 68298894, 68086261, 67858226, 67614635, 67355318, 67080093, 66788763,
  66481117, 66156926, 65815947, 65457917, 65082554, 64689558, 64278604, 63849345, 63401411,
  62934402, 62447889, 61941415, 61414484, 60866566, 60297089, 59705434, 59090938, 58452878,
  57790474, 57102880, 56389174, 55648350, 54879312, 54080855, 53251656, 52390256, 51495038,
  50564206, 49595755, 48587436, 47536711, 46440703, 45296125, 44099194, 42845524, 41529976,
  40146468, 38687710, 37144837, 35506886, 33760020, 31886344, 29861998, 27653914, 25213864,
  22466396, 19280533, 15386323, 9986939]

def table1 : List ℕ := [
  14586830, 18702289, 22017620, 24855092, 27363764, 29627278, 31698195, 33612135, 35394570,
  37064479, 38636454, 40122009, 41530418, 42869285, 44144938, 45362711, 46527149, 47642162,
  48711144, 49737064, 50722535, 51669871, 52581133, 53458167, 54302630, 55116019, 55899692,
  56654881, 57382711, 58084211, 58760323, 59411914, 60039783, 60644666, 61227245, 61788151,
  62327968, 62847240, 63346472, 63826135, 64286667, 64728476, 65151942, 65557422, 65945247,
  66315726, 66669150, 67005787, 67325891, 67629694, 67917417, 68189263, 68445420, 68686065,
  68911360, 69121455, 69316488, 69496587, 69661866, 69812431, 69948378, 70069791, 70176745,
  70269307, 70347534, 70411473, 70461163, 70496635, 70517909, 70525000, 70517909, 70496635,
  70461163, 70411473, 70347534, 70269307, 70176745, 70069791, 69948378, 69812431, 69661866,
  69496587, 69316488, 69121455, 68911360, 68686065, 68445420, 68189263, 67917417, 67629694,
  67325891, 67005787, 66669150, 66315726, 65945247, 65557422, 65151942, 64728476, 64286667,
  63826135, 63346472, 62847240, 62327968, 61788151, 61227245, 60644666, 60039783, 59411914,
  58760323, 58084211, 57382711, 56654881, 55899692, 55116019, 54302630, 53458167, 52581133,
  51669871, 50722535, 49737064, 48711144, 47642162, 46527149, 45362711, 44144938, 42869285,
  41530418, 40122009, 38636454, 37064479, 35394570, 33612135, 31698195, 29627278, 27363764,
  24855092, 22017620, 18702289, 14586830]

def width (v i : ℕ) : ℕ :=
  if v = 29929 then table0[i]?.getD 0 else table1[i]?.getD 0

theorem endpoints : (∑ i ∈ range 139, width 29929 i) = 7634504122 ∧
    (∑ i ∈ range 139, width 30625 i) = 7796866244 := by decide +kernel

theorem pointCheck : ∀ i ∈ range 139,
    ((width 29929 i : ℤ)^2 + 1000000000000*((i : ℤ)-69)^2 ≤ 403000^2*29929) ∧
    ((width 30625 i : ℤ)^2 + 1000000000000*((i : ℤ)-69)^2 ≤ 403000^2*30625) := by
  decide +kernel

def chord (v : ℝ) (i : ℕ) : ℝ :=
  ((30625-v)*width 29929 i+(v-29929)*width 30625 i)/696000000

/-- For a fixed row the allowed half-width is a square root of an
affine function of v = √D. The chord between certified endpoint widths
therefore fits throughout the interval. We verify this by squaring. -/
theorem chord_bound (v : ℝ) (hl : 29929 ≤ v) (hu : v ≤ 30625)
    (i : ℕ) (hi : i ∈ range 139) :
    (chord v i)^2 + ((i : ℝ)-69)^2 ≤ (403000/1000000 : ℝ)^2*v := by
  obtain ⟨ha,hb⟩ := pointCheck i hi
  have ha' := (Int.cast_le (R := ℝ)).mpr ha
  have hb' := (Int.cast_le (R := ℝ)).mpr hb
  push_cast at ha' hb'
  have h1 := mul_le_mul_of_nonneg_left ha' (sub_nonneg.mpr hu)
  have h2 := mul_le_mul_of_nonneg_left hb' (sub_nonneg.mpr hl)
  have h3 := mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl))
    (sq_nonneg ((width 29929 i : ℝ)-width 30625 i))
  unfold chord
  ring_nf at h1 h2 h3 ⊢
  linarith only [h1,h2,h3]

/-- Each symmetric integer row contributes at least twice its real
half-width minus one. Sum those rounding losses before comparing densities. -/
theorem chord_total (v : ℝ) (hl : 29929 ≤ v) (hu : v ≤ 30625) :
    (508929/1000000 : ℝ)*v^2 + 30000 ≤ ∑ i ∈ range 139, (2*(v*chord v i)-1) := by
  have ha : (∑ i ∈ range 139, (width 29929 i : ℝ)) = 7634504122 := by
    exact_mod_cast endpoints.1
  have hb : (∑ i ∈ range 139, (width 30625 i : ℝ)) = 7796866244 := by
    exact_mod_cast endpoints.2
  simp only [chord, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
    ← Finset.mul_sum, ← Finset.sum_div, sum_add_distrib, ha, hb]
  push_cast
  nlinarith only [hl, hu, sq_nonneg (v-29929), mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]

def strip (v : ℝ) (i : ℕ) : Finset (ℤ × ℤ) :=
  let m : ℤ := ⌊v*chord v i⌋
  Icc (-m) m ×ˢ {((i : ℤ)-69)}

theorem strip_card (v : ℝ) (i : ℕ) :
    2*(v*chord v i)-1 ≤ ((strip v i).card : ℝ) := by
  simp only [strip, card_product, card_singleton, mul_one, Int.card_Icc]
  have h := Int.lt_floor_add_one (v*chord v i)
  have h' : ⌊v*chord v i⌋ + 1 - -⌊v*chord v i⌋ ≤ ((⌊v*chord v i⌋ + 1 - -⌊v*chord v i⌋).toNat : ℤ) := by omega
  have hh := (Int.cast_le (R := ℝ)).mpr h'
  push_cast at hh
  linarith

theorem count_lower_173 (D : Nat) (hD : 895745041 ≤ D) (hmax : D < 937890625) :
    (508929/1000000 : Real)*(D : Real) + 30000 ≤ ((ellipsePairs D (radius173 D)).card : Real) := by
  let t := fourthRoot D
  let v := t^2
  have ht : (1730/10 : Real) ≤ t := fourthRoot_ge_1730 D hD
  have hd : v^2 = (D : ℝ) := by
    change (fourthRoot D ^ 2)^2 = _
    rw [← pow_mul]
    exact (fourthRoot_identities D).2.2
  have hl : 29929 ≤ v := by
    have hh : (895745041 : ℝ) ≤ D := by exact_mod_cast hD
    have hv : 0 ≤ v := sq_nonneg t
    by_contra! h
    have hp := mul_pos (sub_pos.mpr h) (show 0 < 29929 + v by linarith)
    nlinarith only [hh,hd,hp]
  have hu : v ≤ 30625 := by
    have hh : (D : ℝ) < 937890625 := by exact_mod_cast (show D < 937890625 by omega)
    nlinarith
  have hr : (403000/1000000 : ℝ)*t^3 ≤ radius173 D := by
    unfold radius173
    change (403000/1000000 : ℝ)*fourthRoot D^3 ≤ _
    exact Nat.le_ceil ((403000/1000000 : ℝ)*fourthRoot D^3)
  have hr2 := pow_le_pow_left₀ (show 0 ≤ (403000/1000000 : ℝ)*t^3 by
    have : 0 ≤ t := by linarith
    positivity) hr 2
  have hsub : (range 139).biUnion (strip v) ⊆ ellipsePairs D (radius173 D) := by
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
    have hrv : (403000/1000000 : ℝ)^2*v^3 ≤ (radius173 D : ℝ)^2 := by
      unfold v
      ring_nf at hr2 ⊢
      exact hr2
    ring_nf at hx2 hc hrv ⊢
    linarith only [hx2,hc,hrv]
  have hdis : Set.PairwiseDisjoint (↑(range 139) : Set ℕ) (strip v) := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro z hz hw
    simp only [strip,mem_product,mem_singleton] at hz hw
    omega
  have hh := card_le_card hsub
  rw [card_biUnion hdis] at hh
  calc
    _ = (508929/1000000 : ℝ)*v^2 + 30000 := by rw [hd]
    _ ≤ ∑ i ∈ range 139, (2*(v*chord v i)-1) := chord_total v hl hu
    _ ≤ ∑ i ∈ range 139, ((strip v i).card : ℝ) := sum_le_sum (fun i _ => strip_card v i)
    _ ≤ _ := by exact_mod_cast hh

theorem count_capacity_173 (D : Nat) (hD : 895745041 ≤ D) (hmax : D < 937890625) :
    2*R D+Phase485.S28 D < (ellipsePairs D (radius173 D)).card := by
  let C := (ellipsePairs D (radius173 D)).card
  have hD0 : 0 < D := by omega
  have hDp : (0 : Real) < D := by exact_mod_cast hD0
  have hlo := count_lower_173 D hD hmax
  have hrnat : 4*R D ≤ D := by unfold R envelopeR; omega
  have hsnat : 28*Phase485.S28 D ≤ R D := by unfold Phase485.S28; omega
  have hr : (4 : Real)*(R D : Real) ≤ D := by exact_mod_cast hrnat
  have hs : (28 : Real)*(Phase485.S28 D : Real) ≤ R D := by exact_mod_cast hsnat
  have hlt : (2 : Real)*(R D : Real)+(Phase485.S28 D : Real) < (C : Real) := by
    dsimp [C]
    linarith only [hlo,hr,hs,hDp]
  exact_mod_cast hlt

theorem gram_pos_173 (D : Nat) (hD : 895745041 ≤ D) (hmax : D < 937890625) :
    0 < (integerRectangularTraceGram
      (ellipsePairs D (radius173 D)) D (Phase485.S28 D) (R D) (Phase485.S28 D)).det := by
  have hc := count_capacity_173 D hD hmax
  exact ellipseIntegerTraceGram_det_pos_of_count
    D (radius173 D) (Phase485.S28 D) (R D) (Phase485.S28 D)
    (by omega)
    (by change 1 ≤ D/4; omega)
    (by change 1 ≤ D/4/28; omega)
    le_rfl
    (by omega)



end
end TenthDiscriminant.Phase514
