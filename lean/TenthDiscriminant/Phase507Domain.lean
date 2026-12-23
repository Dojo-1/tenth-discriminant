import TenthDiscriminant.Phase485Aspect28Domain195

/-! Local aspect-28 estimates on the interval from 181^4 to 183^4. -/
namespace TenthDiscriminant.Phase507
open FirstCertificate FirstCertificate.Tuned Phase408 RadialCutoff
open scoped BigOperators Classical
set_option autoImplicit false
noncomputable section

theorem dimensions_181 (D : Nat) (hD : 1073283121 ≤ D) :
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


theorem log_R_bounds_sharp_181 (D : Nat) (hD : 1073283121 ≤ D) :
    Real.log D-13863/10000 ≤ Real.log (R D) ∧
    Real.log (R D) ≤ Real.log D-13862/10000 := by
  have hd := dimensions_181 D (by omega)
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

theorem fourthRoot_ge_1810 (D : Nat) (hD : 1073283121 ≤ D) :
    (1810/10 : Real) ≤ fourthRoot D := by
  unfold fourthRoot
  apply Real.le_sqrt_of_sq_le
  apply Real.le_sqrt_of_sq_le
  have hd : (1073283121 : Real) ≤ D := by exact_mod_cast hD
  linarith only [hd]

theorem R_ge_45249_cubes_181 (D : Nat) (hD : 1073283121 ≤ D) :
    (45249/1000 : Real)*fourthRoot D^3 ≤ R D := by
  have hi := fourthRoot_identities D
  have ht := fourthRoot_ge_1810 D (by omega)
  have hc : (1810/10 : Real)^3 ≤ fourthRoot D^3 :=
    pow_le_pow_left₀ (by norm_num) ht 3
  have hgap : (4/1000 : Real) ≤ fourthRoot D-4*(45249/1000 : Real) := by linarith
  have hm := mul_le_mul_of_nonneg_right hgap (pow_nonneg hi.1 3)
  have hfloor : D ≤ 4*R D+3 := by unfold R envelopeR; omega
  have hf : (D : Real) ≤ 4*(R D : Real)+3 := by exact_mod_cast hfloor
  rw [← hi.2.2] at hf
  nlinarith only [hf,hm,hc]

theorem log_over_R_sharp_181 (D : Nat) (hD : 1073283121 ≤ D) :
    Real.log D/(R D : Real) ≤ 1/1000000 := by
  have hi := fourthRoot_identities D
  have ht := fourthRoot_ge_1810 D (by omega)
  have htpos : 0 < fourthRoot D := by linarith
  have hR := R_ge_45249_cubes_181 D (by omega)
  have hRp : (0 : Real) < R D := by
    have hd := dimensions_181 D (by omega)
    exact_mod_cast (show 0 < R D by omega)
  have h2 : (1810/10 : Real)^2 ≤ fourthRoot D^2 :=
    pow_le_pow_left₀ (by norm_num) ht 2
  have hsq : (4/3 : Real) ≤ (45249/1000000000 : Real)*fourthRoot D^2 := by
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



theorem count_log_error_181 (D : Nat) (hD : 1073283121 ≤ D) :
    Real.log (2*(4*(D : Real))*Phase485.S28 D)/(R D : Real) ≤ 3/1000000 := by
  have hd := dimensions_181 D (by omega)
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
  have hlog := (div_le_iff₀ hr).mp (log_over_R_sharp_181 D (by omega))
  have hR : (100000000 : Real) ≤ R D := by exact_mod_cast hd.1
  apply (div_le_iff₀ hr).2
  norm_num only [Nat.cast_ofNat] at hl
  linarith only [hl,h8,hlog,hR]

theorem log_radius181_factor :
    Real.log (403031/1000000 : Real) ≤ -90874/100000 := by
  have hc : checkPositiveLogBounds 8 (1000000/403031) 1
      (90874/100000) (90880/100000) = true := by
    norm_num [checkPositiveLogBounds, binaryLogLowerRat,
      binaryLogUpperRat, oddLogPrefixRat, oddLogRemainderRat, Finset.sum_range_succ]
  have h := checkPositiveLogBounds_sound 8 (1000000/403031) 1
      (90874/100000) (90880/100000) hc
  push_cast at h
  have he : (403031/1000000 : Real) = (1000000/403031 : Real)⁻¹ := by norm_num
  rw [he, Real.log_inv]
  linarith [h.1]

theorem log_floor_from_181 (D : Nat) (hD : 1073283121 ≤ D) :
    (207939/10000 : Real) ≤ Real.log (D : Real) := by
  have hc : checkPositiveLogBounds 8 (1073283121 : Rat) 29
      (207939/10000) (207950/10000) = true := by
    norm_num [checkPositiveLogBounds,binaryLogLowerRat,binaryLogUpperRat,
      oddLogPrefixRat,oddLogRemainderRat,Finset.sum_range_succ]
  have h := checkPositiveLogBounds_sound 8 (1073283121 : Rat) 29
    (207939/10000) (207950/10000) hc
  norm_num at h
  have hn : (1073283121 : Nat) ≤ D := by omega
  have hR : (1073283121 : Real) ≤ D := by exact_mod_cast hn
  have hh := h.1.trans (Real.log_le_log (by norm_num) hR)
  linarith only [hh]


def radius181 (D : Nat) : Nat := ⌈(403030/1000000 : Real)*fourthRoot D^3⌉₊




theorem radius_upper_181 (D : Nat) (hD : 1073283121 ≤ D) :
    (radius181 D : Real) ≤ (403031/1000000 : Real)*fourthRoot D^3 := by
  have ht := fourthRoot_ge_1810 D hD
  have hc : (1810/10 : Real)^3 ≤ fourthRoot D^3 :=
    pow_le_pow_left₀ (by norm_num) ht 3
  have hceil : (radius181 D : Real) < (403030/1000000 : Real)*fourthRoot D^3+1 := by
    unfold radius181
    exact Nat.ceil_lt_add_one (by positivity)
  nlinarith only [hc,hceil]


theorem radius_guards_181 (D : Nat) (hD : 1073283121 ≤ D) :
    10 ≤ radius181 D ∧ radius181 D < R D := by
  have ht := fourthRoot_ge_1810 D hD
  have hc : (1810/10 : Real)^3 ≤ fourthRoot D^3 :=
    pow_le_pow_left₀ (by norm_num) ht 3
  have hlo : (403030/1000000 : Real)*fourthRoot D^3 ≤ (radius181 D : Real) := by
    unfold radius181
    exact Nat.le_ceil _
  have hu := radius_upper_181 D hD
  have hR := R_ge_45249_cubes_181 D hD
  have h10 : (10 : Real) ≤ radius181 D := by nlinarith only [hlo,hc]
  have hlt : (radius181 D : Real) < R D := by nlinarith only [hu,hR,hc]
  exact ⟨by exact_mod_cast h10, by exact_mod_cast hlt⟩

theorem log_radius_upper_181 (D : Nat) (hD : 1073283121 ≤ D) :
    Real.log (radius181 D) ≤ (3/4 : Real)*Real.log D-90874/100000 := by
  have hi := fourthRoot_identities D
  have ht := fourthRoot_ge_1810 D hD
  have htpos : 0 < fourthRoot D := by linarith
  have hthin : (0 : Real) < radius181 D := by
    exact_mod_cast (show 0 < radius181 D by
      have h := (radius_guards_181 D hD).1
      omega)
  have h := Real.log_le_log hthin (radius_upper_181 D hD)
  rw [Real.log_mul (by norm_num : (403031/1000000 : Real) ≠ 0)
      (pow_ne_zero _ htpos.ne'),Real.log_pow] at h
  have hroot : 4*Real.log (fourthRoot D) = Real.log D := by
    have hh := congrArg Real.log hi.2.2
    rw [Real.log_pow] at hh
    simpa only [Nat.cast_ofNat] using hh
  norm_num only [Nat.cast_ofNat] at h
  linarith [log_radius181_factor]


theorem stronger_dimensions_181 (D : Nat) (hD : 1073283121 ≤ D) :
    9500000 ≤ Phase485.S28 D ∧ 268000000 ≤ R D ∧
    28*Phase485.S28 D ≤ R D ∧ (R D : Real) ≤ (28000004/1000000 : Real)*Phase485.S28 D ∧
    1000 ≤ radius181 D ∧ radius181 D ≤ Phase485.S28 D := by
  have hs : 9500000 ≤ Phase485.S28 D := by unfold Phase485.S28 R envelopeR; omega
  have hr : 268000000 ≤ R D := by unfold R envelopeR; omega
  have h25 : 28*Phase485.S28 D ≤ R D := by unfold Phase485.S28; omega
  have hf : R D ≤ 28*Phase485.S28 D+27 := by unfold Phase485.S28; omega
  have hn : 1000000*R D ≤ 28000004*Phase485.S28 D := by omega
  have hnr : (1000000 : Real)*R D ≤ 28000004*Phase485.S28 D := by exact_mod_cast hn
  have hK : (R D : Real) ≤ (28000004/1000000 : Real)*Phase485.S28 D := by linarith
  let t := fourthRoot D
  have hi := fourthRoot_identities D
  have ht : (1810/10 : Real) ≤ t := fourthRoot_ge_1810 D hD
  have ht3 : (1810/10 : Real)^3 ≤ t^3 := pow_le_pow_left₀ (by norm_num) ht 3
  have hlo : (403030/1000000 : Real)*t^3 ≤ (radius181 D : Real) := by
    unfold radius181
    exact Nat.le_ceil _
  have h1000 : (1000 : Real) ≤ radius181 D := by nlinarith only [hlo,ht3]
  have hceil : (radius181 D : Real) ≤ (403031/1000000 : Real)*t^3 :=
    radius_upper_181 D hD
  have hfloor : D ≤ 112*Phase485.S28 D+111 := by unfold Phase485.S28 R envelopeR; omega
  have hfloorR : (D : Real) ≤ 112*(Phase485.S28 D : Real)+111 := by exact_mod_cast hfloor
  have hgap : (1/20 : Real) ≤ t/112-(403031/1000000 : Real) := by
    linarith only [ht]
  have hm := mul_le_mul_of_nonneg_right hgap (pow_nonneg (show 0 ≤ t by linarith) 3)
  have he : t^4 = (D : Real) := hi.2.2
  have hrad : (radius181 D : Real) ≤ Phase485.S28 D := by
    rw [← he] at hfloorR
    nlinarith only [hm,hceil,hfloorR,ht3]
  exact ⟨hs,hr,h25,hK,by exact_mod_cast h1000,by exact_mod_cast hrad⟩


theorem count_le_sharp_181 (D : Nat) (hD : 1073283121 ≤ D) :
    ellipsePaddedUpperCount D (radius181 D) (ellipseVerticalBound D (radius181 D)) ≤
      (517000/1000000 : Real)*(D : Real) := by
  let t := fourthRoot D
  let a : Real := 403031/1000000
  have hi := fourthRoot_identities D
  have ht : (1810/10 : Real) ≤ t := fourthRoot_ge_1810 D hD
  have htpos : 0 < t := by linarith
  have ht2 : 0 < t^2 := pow_pos htpos 2
  have hu : (radius181 D : Real) ≤ a*t^3 := radius_upper_181 D hD
  have hru : (radius181 D : Real)^2 ≤ (a*t^3)^2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hu 2
  have hpi : Real.pi ≤ (3141593/1000000 : Real) := by
    have h := Real.pi_lt_d20
    linarith
  have hp := mul_le_mul_of_nonneg_right hpi (sq_nonneg (radius181 D : Real))
  have hpi2 := mul_le_mul_of_nonneg_left hru (by norm_num : (0 : Real) ≤ 3141593/1000000)
  have hy : (ellipseVerticalBound D (radius181 D) : Real) ≤
      (radius181 D : Real)/Real.sqrt D := by
    unfold ellipseVerticalBound
    exact Nat.floor_le (by positivity)
  have hsqrt : Real.sqrt D = t^2 := hi.2.1.symm
  rw [hsqrt] at hy
  have hy2 := (le_div_iff₀ ht2).mp hy
  have ht6 : t^4*t^2=t^6 := by ring
  have hd : (D : Real)=t^4 := hi.2.2.symm
  have hsmall1 : (1810/10 : Real)*t^5 ≤ t^6 := by
    have h := mul_le_mul_of_nonneg_right ht (pow_nonneg htpos.le 5)
    nlinarith only [h]
  have hsmall3 : (1810/10 : Real)^3*t^3 ≤ t^6 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : Real) ≤ 1810/10) ht 3
    have hm := mul_le_mul_of_nonneg_right h (pow_nonneg htpos.le 3)
    nlinarith only [hm]
  have hsmall4 : (1810/10 : Real)^4*t^2 ≤ t^6 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : Real) ≤ 1810/10) ht 4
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

theorem count_le_181 (D : Nat) (hD : 1073283121 ≤ D) :
    ellipsePaddedUpperCount D (radius181 D) (ellipseVerticalBound D (radius181 D)) ≤
      4*(D : Real) := by
  have h := count_le_sharp_181 D hD
  have hD0 : (0 : Real) ≤ D := by exact_mod_cast Nat.zero_le D
  linarith only [h,hD0]

theorem log_ratio_bounds_181 (D : Nat) (hD : 1073283121 ≤ D) :
    0 ≤ Real.log ((R D : Real)/radius181 D) ∧
    Real.log ((R D : Real)/radius181 D) ≤ Real.log D := by
  have hthin : 0 < radius181 D := by
    have h := (radius_guards_181 D hD).1
    omega
  have hr := (radius_guards_181 D hD).2
  have hp : (0 : Real) < radius181 D := by exact_mod_cast hthin
  have hRp : (0 : Real) < R D := by exact_mod_cast (lt_trans hthin hr)
  have hlr := (log_R_bounds_sharp_181 D hD).2
  have hlp : 0 ≤ Real.log (radius181 D) :=
    Real.log_nonneg (by exact_mod_cast hthin)
  have hratio : (1 : Real) ≤ (R D : Real)/radius181 D := by
    apply (le_div_iff₀ hp).2
    simpa only [one_mul] using
      (show (radius181 D : Real) ≤ R D by exact_mod_cast hr.le)
  refine ⟨Real.log_nonneg hratio,?_⟩
  rw [Real.log_div hRp.ne' hp.ne']
  linarith


theorem endpoint_error_181 (D : Nat) (hD : 1073283121 ≤ D) :
    2*((Phase485.S28 D : Real)-1)/(R D : Real)^2*
      (radius181 D+Real.log ((R D : Real)/radius181 D)) ≤ 637/1000000 := by
  have hd := dimensions_181 D hD
  have hr : (0 : Real) < R D := by exact_mod_cast (show 0 < R D by omega)
  have hs : (0 : Real) ≤ (Phase485.S28 D : Real)-1 := by
    have h : (500000 : Real) ≤ Phase485.S28 D := by exact_mod_cast hd.2.1
    linarith
  have hratio := log_ratio_bounds_181 D hD
  have hu := radius_upper_181 D hD
  have hcube := R_ge_45249_cubes_181 D hD
  have hnonneg : 0 ≤ fourthRoot D^3 :=
    pow_nonneg (fourthRoot_identities D).1 3
  have hrad : (radius181 D : Real) ≤ (8907/1000000 : Real)*R D := by
    nlinarith only [hu,hcube,hnonneg]
  have hlog := (div_le_iff₀ hr).mp (log_over_R_sharp_181 D hD)
  have hc : 2*((Phase485.S28 D : Real)-1) ≤ (2/28 : Real)*R D := by
    linarith [hd.2.2.2.2.2.2]
  have hpos : 0 ≤ (radius181 D : Real)+Real.log ((R D : Real)/radius181 D) :=
    add_nonneg (Nat.cast_nonneg _) hratio.1
  have hm := mul_le_mul_of_nonneg_right hc hpos
  have hsbound : (radius181 D : Real)+Real.log ((R D : Real)/radius181 D) ≤
      (8908/1000000 : Real)*R D := by linarith
  have he := mul_le_mul_of_nonneg_left hsbound hr.le
  have hdiv : 2*((Phase485.S28 D : Real)-1)*
      (radius181 D+Real.log ((R D : Real)/radius181 D))/(R D : Real)^2 ≤
      637/1000000 := by
    apply (div_le_iff₀ (sq_pos_of_pos hr)).2
    nlinarith only [hm,he,sq_nonneg (R D : Real)]
  convert hdiv using 1
  ring

theorem normalized_upper_181 (D : Nat) (hD : 1073283121 ≤ D) :
    enderUpperB (R D) (Phase485.S28 D) (Phase485.S28 D) (radius181 D)
      (4*(D : Real))/comparisonScale (R D) (Phase485.S28 D) ≤
      (89/112 : Real)*Real.log D-104608/100000 := by
  have hd := dimensions_181 D hD
  have hRn : 0 < R D := by omega
  have hSn : 1 ≤ Phase485.S28 D := by omega
  have hr : (0 : Real) < R D := by exact_mod_cast hRn
  have hs : (0 : Real) ≤ Phase485.S28 D := Nat.cast_nonneg _
  rw [upperB_normalized _ _ _ _ hRn hSn (by have h := (radius_guards_181 D hD).1; omega)]
  have hfirst := count_log_error_181 D hD
  have hend := endpoint_error_181 D hD
  have hu := log_floor_from_181 D hD
  have hlogR := (log_R_bounds_sharp_181 D hD).2
  have hlogrho := log_radius_upper_181 D hD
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
    (show 0 ≤ (5/4 : Real)*Real.log D-386366/100000 by linarith)
  nlinarith only [hfirst,hend,hrad,hRlog,hdrop,hmain]



open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

def table0 : List ℕ := [
  11724906, 16747341, 20529818, 23674320, 26409722, 28852615, 31072068, 33113040, 35006762,
  36775989, 38437916, 40005917, 41490642, 42900739, 44243343, 45524426, 46749047, 47921534,
  49045626, 50124579, 51161249, 52158157, 53117543, 54041404, 54931534, 55789545, 56616900,
  57414923, 58184821, 58927696, 59644559, 60336335, 61003880, 61647980, 62269361, 62868699,
  63446618, 64003698, 64540479, 65057462, 65555117, 66033880, 66494160, 66936338, 67360770,
  67767790, 68157710, 68530821, 68887396, 69227692, 69551947, 69860385, 70153214, 70430628,
  70692810, 70939928, 71172139, 71389589, 71592411, 71780731, 71954662, 72114308, 72259763,
  72391114, 72508437, 72611799, 72701261, 72776874, 72838680, 72886716, 72921008, 72941575,
  72948430, 72941575, 72921008, 72886716, 72838680, 72776874, 72701261, 72611799, 72508437,
  72391114, 72259763, 72114308, 71954662, 71780731, 71592411, 71389589, 71172139, 70939928,
  70692810, 70430628, 70153214, 69860385, 69551947, 69227692, 68887396, 68530821, 68157710,
  67767790, 67360770, 66936338, 66494160, 66033880, 65555117, 65057462, 64540479, 64003698,
  63446618, 62868699, 62269361, 61647980, 61003880, 60336335, 59644559, 58927696, 58184821,
  57414923, 56616900, 55789545, 54931534, 54041404, 53117543, 52158157, 51161249, 50124579,
  49045626, 47921534, 46749047, 45524426, 44243343, 42900739, 41490642, 40005917, 38437916,
  36775989, 35006762, 33113040, 31072068, 28852615, 26409722, 23674320, 20529818, 16747341,
  11724906]

def table1 : List ℕ := [
  15991397, 19968094, 23231977, 26052347, 28560896, 30833825, 32919975, 34852902, 36656851,
  38350029, 39946524, 41457505, 42892013, 44257482, 45560122, 46805179, 47997133, 49139849,
  50236687, 51290591, 52304156, 53279684, 54219229, 55124629, 55997542, 56839465, 57651754,
  58435646, 59192269, 59922656, 60627755, 61308439, 61965512, 62599718, 63211745, 63802231,
  64371770, 64920911, 65450170, 65960024, 66450920, 66923275, 67377479, 67813898, 68232871,
  68634720, 69019742, 69388217, 69740410, 70076563, 70396908, 70701660, 70991019, 71265172,
  71524295, 71768550, 71998088, 72213051, 72413567, 72599757, 72771730, 72929587, 73073420,
  73203311, 73319334, 73421555, 73510031, 73584813, 73645942, 73693451, 73727368, 73747710,
  73754490, 73747710, 73727368, 73693451, 73645942, 73584813, 73510031, 73421555, 73319334,
  73203311, 73073420, 72929587, 72771730, 72599757, 72413567, 72213051, 71998088, 71768550,
  71524295, 71265172, 70991019, 70701660, 70396908, 70076563, 69740410, 69388217, 69019742,
  68634720, 68232871, 67813898, 67377479, 66923275, 66450920, 65960024, 65450170, 64920911,
  64371770, 63802231, 63211745, 62599718, 61965512, 61308439, 60627755, 59922656, 59192269,
  58435646, 57651754, 56839465, 55997542, 55124629, 54219229, 53279684, 52304156, 51290591,
  50236687, 49139849, 47997133, 46805179, 45560122, 44257482, 42892013, 41457505, 39946524,
  38350029, 36656851, 34852902, 32919975, 30833825, 28560896, 26052347, 23231977, 19968094,
  15991397]

def width (v i : ℕ) : ℕ :=
  if v = 32761 then table0[i]?.getD 0 else table1[i]?.getD 0

theorem endpoints : (∑ i ∈ range 145, width 32761 i) = 8354818122 ∧
    (∑ i ∈ range 145, width 33489 i) = 8522444684 := by decide +kernel

theorem pointCheck : ∀ i ∈ range 145,
    ((width 32761 i : ℤ)^2 + 1000000000000*((i : ℤ)-72)^2 ≤ 403030^2*32761) ∧
    ((width 33489 i : ℤ)^2 + 1000000000000*((i : ℤ)-72)^2 ≤ 403030^2*33489) := by
  decide +kernel

def chord (v : ℝ) (i : ℕ) : ℝ :=
  ((33489-v)*width 32761 i+(v-32761)*width 33489 i)/728000000

theorem chord_bound (v : ℝ) (hl : 32761 ≤ v) (hu : v ≤ 33489)
    (i : ℕ) (hi : i ∈ range 145) :
    (chord v i)^2 + ((i : ℝ)-72)^2 ≤ (403030/1000000 : ℝ)^2*v := by
  obtain ⟨ha,hb⟩ := pointCheck i hi
  have ha' := (Int.cast_le (R := ℝ)).mpr ha
  have hb' := (Int.cast_le (R := ℝ)).mpr hb
  push_cast at ha' hb'
  have h1 := mul_le_mul_of_nonneg_left ha' (sub_nonneg.mpr hu)
  have h2 := mul_le_mul_of_nonneg_left hb' (sub_nonneg.mpr hl)
  have h3 := mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl))
    (sq_nonneg ((width 32761 i : ℝ)-width 33489 i))
  unfold chord
  ring_nf at h1 h2 h3 ⊢
  linarith only [h1,h2,h3]

theorem chord_total (v : ℝ) (hl : 32761 ≤ v) (hu : v ≤ 33489) :
    (508929/1000000 : ℝ)*v^2 + 40000 ≤ ∑ i ∈ range 145, (2*(v*chord v i)-1) := by
  have ha : (∑ i ∈ range 145, (width 32761 i : ℝ)) = 8354818122 := by
    exact_mod_cast endpoints.1
  have hb : (∑ i ∈ range 145, (width 33489 i : ℝ)) = 8522444684 := by
    exact_mod_cast endpoints.2
  simp only [chord, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
    ← Finset.mul_sum, ← Finset.sum_div, sum_add_distrib, ha, hb]
  push_cast
  nlinarith only [hl, hu, sq_nonneg (v-32761), mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]

def strip (v : ℝ) (i : ℕ) : Finset (ℤ × ℤ) :=
  let m : ℤ := ⌊v*chord v i⌋
  Icc (-m) m ×ˢ {((i : ℤ)-72)}

theorem strip_card (v : ℝ) (i : ℕ) :
    2*(v*chord v i)-1 ≤ ((strip v i).card : ℝ) := by
  simp only [strip, card_product, card_singleton, mul_one, Int.card_Icc]
  have h := Int.lt_floor_add_one (v*chord v i)
  have h' : ⌊v*chord v i⌋ + 1 - -⌊v*chord v i⌋ ≤ ((⌊v*chord v i⌋ + 1 - -⌊v*chord v i⌋).toNat : ℤ) := by omega
  have hh := (Int.cast_le (R := ℝ)).mpr h'
  push_cast at hh
  linarith

theorem count_lower_181 (D : Nat) (hD : 1073283121 ≤ D) (hmax : D < 1121513121) :
    (508929/1000000 : Real)*(D : Real) + 40000 ≤ ((ellipsePairs D (radius181 D)).card : Real) := by
  let t := fourthRoot D
  let v := t^2
  have ht : (1810/10 : Real) ≤ t := fourthRoot_ge_1810 D hD
  have hd : v^2 = (D : ℝ) := by
    change (fourthRoot D ^ 2)^2 = _
    rw [← pow_mul]
    exact (fourthRoot_identities D).2.2
  have hl : 32761 ≤ v := by
    have hh : (1073283121 : ℝ) ≤ D := by exact_mod_cast hD
    have hv : 0 ≤ v := sq_nonneg t
    by_contra! h
    have hp := mul_pos (sub_pos.mpr h) (show 0 < 32761 + v by linarith)
    nlinarith only [hh,hd,hp]
  have hu : v ≤ 33489 := by
    have hh : (D : ℝ) < 1121513121 := by exact_mod_cast (show D < 1121513121 by omega)
    nlinarith
  have hr : (403030/1000000 : ℝ)*t^3 ≤ radius181 D := by
    unfold radius181
    change (403030/1000000 : ℝ)*fourthRoot D^3 ≤ _
    exact Nat.le_ceil ((403030/1000000 : ℝ)*fourthRoot D^3)
  have hr2 := pow_le_pow_left₀ (show 0 ≤ (403030/1000000 : ℝ)*t^3 by
    have : 0 ≤ t := by linarith
    positivity) hr 2
  have hsub : (range 145).biUnion (strip v) ⊆ ellipsePairs D (radius181 D) := by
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
    have hrv : (403030/1000000 : ℝ)^2*v^3 ≤ (radius181 D : ℝ)^2 := by
      unfold v
      ring_nf at hr2 ⊢
      exact hr2
    ring_nf at hx2 hc hrv ⊢
    linarith only [hx2,hc,hrv]
  have hdis : Set.PairwiseDisjoint (↑(range 145) : Set ℕ) (strip v) := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro z hz hw
    simp only [strip,mem_product,mem_singleton] at hz hw
    omega
  have hh := card_le_card hsub
  rw [card_biUnion hdis] at hh
  calc
    _ = (508929/1000000 : ℝ)*v^2 + 40000 := by rw [hd]
    _ ≤ ∑ i ∈ range 145, (2*(v*chord v i)-1) := chord_total v hl hu
    _ ≤ ∑ i ∈ range 145, ((strip v i).card : ℝ) := sum_le_sum (fun i _ => strip_card v i)
    _ ≤ _ := by exact_mod_cast hh

theorem count_capacity_181 (D : Nat) (hD : 1073283121 ≤ D) (hmax : D < 1121513121) :
    2*R D+Phase485.S28 D < (ellipsePairs D (radius181 D)).card := by
  let C := (ellipsePairs D (radius181 D)).card
  have hD0 : 0 < D := by omega
  have hDp : (0 : Real) < D := by exact_mod_cast hD0
  have hlo := count_lower_181 D hD hmax
  have hrnat : 4*R D ≤ D := by unfold R envelopeR; omega
  have hsnat : 28*Phase485.S28 D ≤ R D := by unfold Phase485.S28; omega
  have hr : (4 : Real)*(R D : Real) ≤ D := by exact_mod_cast hrnat
  have hs : (28 : Real)*(Phase485.S28 D : Real) ≤ R D := by exact_mod_cast hsnat
  have hlt : (2 : Real)*(R D : Real)+(Phase485.S28 D : Real) < (C : Real) := by
    dsimp [C]
    linarith only [hlo,hr,hs,hDp]
  exact_mod_cast hlt

theorem gram_pos_181 (D : Nat) (hD : 1073283121 ≤ D) (hmax : D < 1121513121) :
    0 < (integerRectangularTraceGram
      (ellipsePairs D (radius181 D)) D (Phase485.S28 D) (R D) (Phase485.S28 D)).det := by
  have hc := count_capacity_181 D hD hmax
  exact ellipseIntegerTraceGram_det_pos_of_count
    D (radius181 D) (Phase485.S28 D) (R D) (Phase485.S28 D)
    (by omega)
    (by change 1 ≤ D/4; omega)
    (by change 1 ≤ D/4/28; omega)
    le_rfl
    (by omega)



end
end TenthDiscriminant.Phase507
