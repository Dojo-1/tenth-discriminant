import TenthDiscriminant.Phase485Aspect28Domain195

/-! Local aspect-28 estimates on the interval from 183^4 to 188^4. -/
namespace TenthDiscriminant.Phase506
open FirstCertificate FirstCertificate.Tuned Phase408 RadialCutoff
open scoped BigOperators Classical
set_option autoImplicit false
noncomputable section

theorem dimensions_183 (D : Nat) (hD : 1121513121 ≤ D) :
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


theorem log_R_bounds_sharp_183 (D : Nat) (hD : 1121513121 ≤ D) :
    Real.log D-13863/10000 ≤ Real.log (R D) ∧
    Real.log (R D) ≤ Real.log D-13862/10000 := by
  have hd := dimensions_183 D (by omega)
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

theorem fourthRoot_ge_1830 (D : Nat) (hD : 1121513121 ≤ D) :
    (1830/10 : Real) ≤ fourthRoot D := by
  unfold fourthRoot
  apply Real.le_sqrt_of_sq_le
  apply Real.le_sqrt_of_sq_le
  have hd : (1121513121 : Real) ≤ D := by exact_mod_cast hD
  linarith only [hd]

theorem R_ge_45749_cubes_183 (D : Nat) (hD : 1121513121 ≤ D) :
    (45749/1000 : Real)*fourthRoot D^3 ≤ R D := by
  have hi := fourthRoot_identities D
  have ht := fourthRoot_ge_1830 D (by omega)
  have hc : (1830/10 : Real)^3 ≤ fourthRoot D^3 :=
    pow_le_pow_left₀ (by norm_num) ht 3
  have hgap : (4/1000 : Real) ≤ fourthRoot D-4*(45749/1000 : Real) := by linarith
  have hm := mul_le_mul_of_nonneg_right hgap (pow_nonneg hi.1 3)
  have hfloor : D ≤ 4*R D+3 := by unfold R envelopeR; omega
  have hf : (D : Real) ≤ 4*(R D : Real)+3 := by exact_mod_cast hfloor
  rw [← hi.2.2] at hf
  nlinarith only [hf,hm,hc]

theorem log_over_R_sharp_183 (D : Nat) (hD : 1121513121 ≤ D) :
    Real.log D/(R D : Real) ≤ 1/1000000 := by
  have hi := fourthRoot_identities D
  have ht := fourthRoot_ge_1830 D (by omega)
  have htpos : 0 < fourthRoot D := by linarith
  have hR := R_ge_45749_cubes_183 D (by omega)
  have hRp : (0 : Real) < R D := by
    have hd := dimensions_183 D (by omega)
    exact_mod_cast (show 0 < R D by omega)
  have h2 : (1830/10 : Real)^2 ≤ fourthRoot D^2 :=
    pow_le_pow_left₀ (by norm_num) ht 2
  have hsq : (4/3 : Real) ≤ (45749/1000000000 : Real)*fourthRoot D^2 := by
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



theorem count_log_error_183 (D : Nat) (hD : 1121513121 ≤ D) :
    Real.log (2*(4*(D : Real))*Phase485.S28 D)/(R D : Real) ≤ 3/1000000 := by
  have hd := dimensions_183 D (by omega)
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
  have hlog := (div_le_iff₀ hr).mp (log_over_R_sharp_183 D (by omega))
  have hR : (100000000 : Real) ≤ R D := by exact_mod_cast hd.1
  apply (div_le_iff₀ hr).2
  norm_num only [Nat.cast_ofNat] at hl
  linarith only [hl,h8,hlog,hR]

theorem log_radius183_factor :
    Real.log (404101/1000000 : Real) ≤ -90600/100000 := by
  have hc : checkPositiveLogBounds 8 (1000000/404101) 1
      (90600/100000) (90620/100000) = true := by
    norm_num [checkPositiveLogBounds, binaryLogLowerRat,
      binaryLogUpperRat, oddLogPrefixRat, oddLogRemainderRat, Finset.sum_range_succ]
  have h := checkPositiveLogBounds_sound 8 (1000000/404101) 1
      (90600/100000) (90620/100000) hc
  push_cast at h
  have he : (404101/1000000 : Real) = (1000000/404101 : Real)⁻¹ := by norm_num
  rw [he, Real.log_inv]
  linarith [h.1]

theorem log_floor_from_183 (D : Nat) (hD : 1121513121 ≤ D) :
    (208379/10000 : Real) ≤ Real.log (D : Real) := by
  have hc : checkPositiveLogBounds 8 (1121513121 : Rat) 30
      (208379/10000) (208390/10000) = true := by
    norm_num [checkPositiveLogBounds,binaryLogLowerRat,binaryLogUpperRat,
      oddLogPrefixRat,oddLogRemainderRat,Finset.sum_range_succ]
  have h := checkPositiveLogBounds_sound 8 (1121513121 : Rat) 30
    (208379/10000) (208390/10000) hc
  norm_num at h
  have hn : (1121513121 : Nat) ≤ D := by omega
  have hR : (1121513121 : Real) ≤ D := by exact_mod_cast hn
  have hh := h.1.trans (Real.log_le_log (by norm_num) hR)
  linarith only [hh]


def radius183 (D : Nat) : Nat := ⌈(404100/1000000 : Real)*fourthRoot D^3⌉₊




theorem radius_upper_183 (D : Nat) (hD : 1121513121 ≤ D) :
    (radius183 D : Real) ≤ (404101/1000000 : Real)*fourthRoot D^3 := by
  have ht := fourthRoot_ge_1830 D hD
  have hc : (1830/10 : Real)^3 ≤ fourthRoot D^3 :=
    pow_le_pow_left₀ (by norm_num) ht 3
  have hceil : (radius183 D : Real) < (404100/1000000 : Real)*fourthRoot D^3+1 := by
    unfold radius183
    exact Nat.ceil_lt_add_one (by positivity)
  nlinarith only [hc,hceil]


theorem radius_guards_183 (D : Nat) (hD : 1121513121 ≤ D) :
    10 ≤ radius183 D ∧ radius183 D < R D := by
  have ht := fourthRoot_ge_1830 D hD
  have hc : (1830/10 : Real)^3 ≤ fourthRoot D^3 :=
    pow_le_pow_left₀ (by norm_num) ht 3
  have hlo : (404100/1000000 : Real)*fourthRoot D^3 ≤ (radius183 D : Real) := by
    unfold radius183
    exact Nat.le_ceil _
  have hu := radius_upper_183 D hD
  have hR := R_ge_45749_cubes_183 D hD
  have h10 : (10 : Real) ≤ radius183 D := by nlinarith only [hlo,hc]
  have hlt : (radius183 D : Real) < R D := by nlinarith only [hu,hR,hc]
  exact ⟨by exact_mod_cast h10, by exact_mod_cast hlt⟩

theorem log_radius_upper_183 (D : Nat) (hD : 1121513121 ≤ D) :
    Real.log (radius183 D) ≤ (3/4 : Real)*Real.log D-90600/100000 := by
  have hi := fourthRoot_identities D
  have ht := fourthRoot_ge_1830 D hD
  have htpos : 0 < fourthRoot D := by linarith
  have hthin : (0 : Real) < radius183 D := by
    exact_mod_cast (show 0 < radius183 D by
      have h := (radius_guards_183 D hD).1
      omega)
  have h := Real.log_le_log hthin (radius_upper_183 D hD)
  rw [Real.log_mul (by norm_num : (404101/1000000 : Real) ≠ 0)
      (pow_ne_zero _ htpos.ne'),Real.log_pow] at h
  have hroot : 4*Real.log (fourthRoot D) = Real.log D := by
    have hh := congrArg Real.log hi.2.2
    rw [Real.log_pow] at hh
    simpa only [Nat.cast_ofNat] using hh
  norm_num only [Nat.cast_ofNat] at h
  linarith [log_radius183_factor]


theorem stronger_dimensions_183 (D : Nat) (hD : 1121513121 ≤ D) :
    10000000 ≤ Phase485.S28 D ∧ 280000000 ≤ R D ∧
    28*Phase485.S28 D ≤ R D ∧ (R D : Real) ≤ (28000004/1000000 : Real)*Phase485.S28 D ∧
    1000 ≤ radius183 D ∧ radius183 D ≤ Phase485.S28 D := by
  have hs : 10000000 ≤ Phase485.S28 D := by unfold Phase485.S28 R envelopeR; omega
  have hr : 280000000 ≤ R D := by unfold R envelopeR; omega
  have h25 : 28*Phase485.S28 D ≤ R D := by unfold Phase485.S28; omega
  have hf : R D ≤ 28*Phase485.S28 D+27 := by unfold Phase485.S28; omega
  have hn : 1000000*R D ≤ 28000004*Phase485.S28 D := by omega
  have hnr : (1000000 : Real)*R D ≤ 28000004*Phase485.S28 D := by exact_mod_cast hn
  have hK : (R D : Real) ≤ (28000004/1000000 : Real)*Phase485.S28 D := by linarith
  let t := fourthRoot D
  have hi := fourthRoot_identities D
  have ht : (1830/10 : Real) ≤ t := fourthRoot_ge_1830 D hD
  have ht3 : (1830/10 : Real)^3 ≤ t^3 := pow_le_pow_left₀ (by norm_num) ht 3
  have hlo : (404100/1000000 : Real)*t^3 ≤ (radius183 D : Real) := by
    unfold radius183
    exact Nat.le_ceil _
  have h1000 : (1000 : Real) ≤ radius183 D := by nlinarith only [hlo,ht3]
  have hceil : (radius183 D : Real) ≤ (404101/1000000 : Real)*t^3 :=
    radius_upper_183 D hD
  have hfloor : D ≤ 112*Phase485.S28 D+111 := by unfold Phase485.S28 R envelopeR; omega
  have hfloorR : (D : Real) ≤ 112*(Phase485.S28 D : Real)+111 := by exact_mod_cast hfloor
  have hgap : (1/20 : Real) ≤ t/112-(404101/1000000 : Real) := by
    linarith only [ht]
  have hm := mul_le_mul_of_nonneg_right hgap (pow_nonneg (show 0 ≤ t by linarith) 3)
  have he : t^4 = (D : Real) := hi.2.2
  have hrad : (radius183 D : Real) ≤ Phase485.S28 D := by
    rw [← he] at hfloorR
    nlinarith only [hm,hceil,hfloorR,ht3]
  exact ⟨hs,hr,h25,hK,by exact_mod_cast h1000,by exact_mod_cast hrad⟩


theorem count_le_sharp_183 (D : Nat) (hD : 1121513121 ≤ D) :
    ellipsePaddedUpperCount D (radius183 D) (ellipseVerticalBound D (radius183 D)) ≤
      (530000/1000000 : Real)*(D : Real) := by
  let t := fourthRoot D
  let a : Real := 404101/1000000
  have hi := fourthRoot_identities D
  have ht : (1830/10 : Real) ≤ t := fourthRoot_ge_1830 D hD
  have htpos : 0 < t := by linarith
  have ht2 : 0 < t^2 := pow_pos htpos 2
  have hu : (radius183 D : Real) ≤ a*t^3 := radius_upper_183 D hD
  have hru : (radius183 D : Real)^2 ≤ (a*t^3)^2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hu 2
  have hpi : Real.pi ≤ (3141593/1000000 : Real) := by
    have h := Real.pi_lt_d20
    linarith
  have hp := mul_le_mul_of_nonneg_right hpi (sq_nonneg (radius183 D : Real))
  have hpi2 := mul_le_mul_of_nonneg_left hru (by norm_num : (0 : Real) ≤ 3141593/1000000)
  have hy : (ellipseVerticalBound D (radius183 D) : Real) ≤
      (radius183 D : Real)/Real.sqrt D := by
    unfold ellipseVerticalBound
    exact Nat.floor_le (by positivity)
  have hsqrt : Real.sqrt D = t^2 := hi.2.1.symm
  rw [hsqrt] at hy
  have hy2 := (le_div_iff₀ ht2).mp hy
  have ht6 : t^4*t^2=t^6 := by ring
  have hd : (D : Real)=t^4 := hi.2.2.symm
  have hsmall1 : (1830/10 : Real)*t^5 ≤ t^6 := by
    have h := mul_le_mul_of_nonneg_right ht (pow_nonneg htpos.le 5)
    nlinarith only [h]
  have hsmall3 : (1830/10 : Real)^3*t^3 ≤ t^6 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : Real) ≤ 1830/10) ht 3
    have hm := mul_le_mul_of_nonneg_right h (pow_nonneg htpos.le 3)
    nlinarith only [hm]
  have hsmall4 : (1830/10 : Real)^4*t^2 ≤ t^6 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : Real) ≤ 1830/10) ht 4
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

theorem count_le_183 (D : Nat) (hD : 1121513121 ≤ D) :
    ellipsePaddedUpperCount D (radius183 D) (ellipseVerticalBound D (radius183 D)) ≤
      4*(D : Real) := by
  have h := count_le_sharp_183 D hD
  have hD0 : (0 : Real) ≤ D := by exact_mod_cast Nat.zero_le D
  linarith only [h,hD0]

theorem log_ratio_bounds_183 (D : Nat) (hD : 1121513121 ≤ D) :
    0 ≤ Real.log ((R D : Real)/radius183 D) ∧
    Real.log ((R D : Real)/radius183 D) ≤ Real.log D := by
  have hthin : 0 < radius183 D := by
    have h := (radius_guards_183 D hD).1
    omega
  have hr := (radius_guards_183 D hD).2
  have hp : (0 : Real) < radius183 D := by exact_mod_cast hthin
  have hRp : (0 : Real) < R D := by exact_mod_cast (lt_trans hthin hr)
  have hlr := (log_R_bounds_sharp_183 D hD).2
  have hlp : 0 ≤ Real.log (radius183 D) :=
    Real.log_nonneg (by exact_mod_cast hthin)
  have hratio : (1 : Real) ≤ (R D : Real)/radius183 D := by
    apply (le_div_iff₀ hp).2
    simpa only [one_mul] using
      (show (radius183 D : Real) ≤ R D by exact_mod_cast hr.le)
  refine ⟨Real.log_nonneg hratio,?_⟩
  rw [Real.log_div hRp.ne' hp.ne']
  linarith


theorem endpoint_error_183 (D : Nat) (hD : 1121513121 ≤ D) :
    2*((Phase485.S28 D : Real)-1)/(R D : Real)^2*
      (radius183 D+Real.log ((R D : Real)/radius183 D)) ≤ 632/1000000 := by
  have hd := dimensions_183 D hD
  have hr : (0 : Real) < R D := by exact_mod_cast (show 0 < R D by omega)
  have hs : (0 : Real) ≤ (Phase485.S28 D : Real)-1 := by
    have h : (500000 : Real) ≤ Phase485.S28 D := by exact_mod_cast hd.2.1
    linarith
  have hratio := log_ratio_bounds_183 D hD
  have hu := radius_upper_183 D hD
  have hcube := R_ge_45749_cubes_183 D hD
  have hnonneg : 0 ≤ fourthRoot D^3 :=
    pow_nonneg (fourthRoot_identities D).1 3
  have hrad : (radius183 D : Real) ≤ (8834/1000000 : Real)*R D := by
    nlinarith only [hu,hcube,hnonneg]
  have hlog := (div_le_iff₀ hr).mp (log_over_R_sharp_183 D hD)
  have hc : 2*((Phase485.S28 D : Real)-1) ≤ (2/28 : Real)*R D := by
    linarith [hd.2.2.2.2.2.2]
  have hpos : 0 ≤ (radius183 D : Real)+Real.log ((R D : Real)/radius183 D) :=
    add_nonneg (Nat.cast_nonneg _) hratio.1
  have hm := mul_le_mul_of_nonneg_right hc hpos
  have hsbound : (radius183 D : Real)+Real.log ((R D : Real)/radius183 D) ≤
      (8835/1000000 : Real)*R D := by linarith
  have he := mul_le_mul_of_nonneg_left hsbound hr.le
  have hdiv : 2*((Phase485.S28 D : Real)-1)*
      (radius183 D+Real.log ((R D : Real)/radius183 D))/(R D : Real)^2 ≤
      632/1000000 := by
    apply (div_le_iff₀ (sq_pos_of_pos hr)).2
    nlinarith only [hm,he,sq_nonneg (R D : Real)]
  convert hdiv using 1
  ring

theorem normalized_upper_183 (D : Nat) (hD : 1121513121 ≤ D) :
    enderUpperB (R D) (Phase485.S28 D) (Phase485.S28 D) (radius183 D)
      (4*(D : Real))/comparisonScale (R D) (Phase485.S28 D) ≤
      (89/112 : Real)*Real.log D-104340/100000 := by
  have hd := dimensions_183 D hD
  have hRn : 0 < R D := by omega
  have hSn : 1 ≤ Phase485.S28 D := by omega
  have hr : (0 : Real) < R D := by exact_mod_cast hRn
  have hs : (0 : Real) ≤ Phase485.S28 D := Nat.cast_nonneg _
  rw [upperB_normalized _ _ _ _ hRn hSn (by have h := (radius_guards_183 D hD).1; omega)]
  have hfirst := count_log_error_183 D hD
  have hend := endpoint_error_183 D hD
  have hu := log_floor_from_183 D hD
  have hlogR := (log_R_bounds_sharp_183 D hD).2
  have hlogrho := log_radius_upper_183 D hD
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
    (show 0 ≤ (5/4 : Real)*Real.log D-386640/100000 by linarith)
  nlinarith only [hfirst,hend,hrad,hRlog,hdrop,hmain]



open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

def table0 : List ℕ := [
  11817227, 16871480, 20679624, 23846317, 26601632, 29062809, 31299311, 33356361, 35265377,
  37049249, 38725274, 40306908, 41804866, 43227848, 44583033, 45876430, 47113128, 48297483,
  49433256, 50523725, 51571764, 52579909, 53550414, 54485290, 55386341, 56255194, 57093317,
  57902045, 58682594, 59436073, 60163501, 60865810, 61543861, 62198447, 62830302, 63440104,
  64028484, 64596028, 65143279, 65670745, 66178900, 66668184, 67139011, 67591766, 68026809,
  68444480, 68845093, 69228945, 69596313, 69947457, 70282621, 70602031, 70905901, 71194430,
  71467803, 71726193, 71969763, 72198662, 72413029, 72612993, 72798673, 72970177, 73127606,
  73271050, 73400591, 73516303, 73618250, 73706491, 73781073, 73842039, 73889423, 73923249,
  73943538, 73950300, 73943538, 73923249, 73889423, 73842039, 73781073, 73706491, 73618250,
  73516303, 73400591, 73271050, 73127606, 72970177, 72798673, 72612993, 72413029, 72198662,
  71969763, 71726193, 71467803, 71194430, 70905901, 70602031, 70282621, 69947457, 69596313,
  69228945, 68845093, 68444480, 68026809, 67591766, 67139011, 66668184, 66178900, 65670745,
  65143279, 64596028, 64028484, 63440104, 62830302, 62198447, 61543861, 60865810, 60163501,
  59436073, 58682594, 57902045, 57093317, 56255194, 55386341, 54485290, 53550414, 52579909,
  51571764, 50523725, 49433256, 48297483, 47113128, 45876430, 44583033, 43227848, 41804866,
  40306908, 38725274, 37049249, 35265377, 33356361, 31299311, 29062809, 26601632, 23846317,
  20679624, 16871480, 11817227]

def table1 : List ℕ := [
  21037168, 24239687, 27028918, 29522236, 31789344, 33875691, 35812881, 37623961, 39326358,
  40933634, 42456594, 43904014, 45283136, 46600026, 47859820, 49066918, 50225117, 51337729,
  52407656, 53437463, 54429426, 55385579, 56307747, 57197573, 58056545, 58886012, 59687205,
  60461247, 61209169, 61931917, 62630363, 63305311, 63957505, 64587633, 65196337, 65784211,
  66351808, 66899644, 67428202, 67937930, 68429251, 68902557, 69358218, 69796579, 70217963,
  70622676, 71011002, 71383208, 71739545, 72080250, 72405541, 72715627, 73010700, 73290943,
  73556525, 73807604, 74044327, 74266832, 74475247, 74669688, 74850266, 75017081, 75170223,
  75309776, 75435816, 75548411, 75647620, 75733496, 75806084, 75865423, 75911543, 75944469,
  75964218, 75970800, 75964218, 75944469, 75911543, 75865423, 75806084, 75733496, 75647620,
  75548411, 75435816, 75309776, 75170223, 75017081, 74850266, 74669688, 74475247, 74266832,
  74044327, 73807604, 73556525, 73290943, 73010700, 72715627, 72405541, 72080250, 71739545,
  71383208, 71011002, 70622676, 70217963, 69796579, 69358218, 68902557, 68429251, 67937930,
  67428202, 66899644, 66351808, 65784211, 65196337, 64587633, 63957505, 63305311, 62630363,
  61931917, 61209169, 60461247, 59687205, 58886012, 58056545, 57197573, 56307747, 55385579,
  54429426, 53437463, 52407656, 51337729, 50225117, 49066918, 47859820, 46600026, 45283136,
  43904014, 42456594, 40933634, 39326358, 37623961, 35812881, 33875691, 31789344, 29522236,
  27028918, 24239687, 21037168]

def width (v i : ℕ) : ℕ :=
  if v = 33489 then table0[i]?.getD 0 else table1[i]?.getD 0

theorem endpoints : (∑ i ∈ range 147, width 33489 i) = 8585937674 ∧
    (∑ i ∈ range 147, width 35344 i) = 9002747648 := by decide +kernel

theorem pointCheck : ∀ i ∈ range 147,
    ((width 33489 i : ℤ)^2 + 1000000000000*((i : ℤ)-73)^2 ≤ 404100^2*33489) ∧
    ((width 35344 i : ℤ)^2 + 1000000000000*((i : ℤ)-73)^2 ≤ 404100^2*35344) := by
  decide +kernel

def chord (v : ℝ) (i : ℕ) : ℝ :=
  ((35344-v)*width 33489 i+(v-33489)*width 35344 i)/1855000000

theorem chord_bound (v : ℝ) (hl : 33489 ≤ v) (hu : v ≤ 35344)
    (i : ℕ) (hi : i ∈ range 147) :
    (chord v i)^2 + ((i : ℝ)-73)^2 ≤ (404100/1000000 : ℝ)^2*v := by
  obtain ⟨ha,hb⟩ := pointCheck i hi
  have ha' := (Int.cast_le (R := ℝ)).mpr ha
  have hb' := (Int.cast_le (R := ℝ)).mpr hb
  push_cast at ha' hb'
  have h1 := mul_le_mul_of_nonneg_left ha' (sub_nonneg.mpr hu)
  have h2 := mul_le_mul_of_nonneg_left hb' (sub_nonneg.mpr hl)
  have h3 := mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl))
    (sq_nonneg ((width 33489 i : ℝ)-width 35344 i))
  unfold chord
  ring_nf at h1 h2 h3 ⊢
  linarith only [h1,h2,h3]

theorem chord_total (v : ℝ) (hl : 33489 ≤ v) (hu : v ≤ 35344) :
    (508929/1000000 : ℝ)*v^2 + 600000 ≤ ∑ i ∈ range 147, (2*(v*chord v i)-1) := by
  have ha : (∑ i ∈ range 147, (width 33489 i : ℝ)) = 8585937674 := by
    exact_mod_cast endpoints.1
  have hb : (∑ i ∈ range 147, (width 35344 i : ℝ)) = 9002747648 := by
    exact_mod_cast endpoints.2
  simp only [chord, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
    ← Finset.mul_sum, ← Finset.sum_div, sum_add_distrib, ha, hb]
  push_cast
  nlinarith only [hl, hu, sq_nonneg (v-33489), mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]

def strip (v : ℝ) (i : ℕ) : Finset (ℤ × ℤ) :=
  let m : ℤ := ⌊v*chord v i⌋
  Icc (-m) m ×ˢ {((i : ℤ)-73)}

theorem strip_card (v : ℝ) (i : ℕ) :
    2*(v*chord v i)-1 ≤ ((strip v i).card : ℝ) := by
  simp only [strip, card_product, card_singleton, mul_one, Int.card_Icc]
  have h := Int.lt_floor_add_one (v*chord v i)
  have h' : ⌊v*chord v i⌋ + 1 - -⌊v*chord v i⌋ ≤ ((⌊v*chord v i⌋ + 1 - -⌊v*chord v i⌋).toNat : ℤ) := by omega
  have hh := (Int.cast_le (R := ℝ)).mpr h'
  push_cast at hh
  linarith

theorem count_lower_183 (D : Nat) (hD : 1121513121 ≤ D) (hmax : D < 1249198336) :
    (508929/1000000 : Real)*(D : Real) + 600000 ≤ ((ellipsePairs D (radius183 D)).card : Real) := by
  let t := fourthRoot D
  let v := t^2
  have ht : (1830/10 : Real) ≤ t := fourthRoot_ge_1830 D hD
  have hd : v^2 = (D : ℝ) := by
    change (fourthRoot D ^ 2)^2 = _
    rw [← pow_mul]
    exact (fourthRoot_identities D).2.2
  have hl : 33489 ≤ v := by
    have hh : (1121513121 : ℝ) ≤ D := by exact_mod_cast hD
    have hv : 0 ≤ v := sq_nonneg t
    by_contra! h
    have hp := mul_pos (sub_pos.mpr h) (show 0 < 33489 + v by linarith)
    nlinarith only [hh,hd,hp]
  have hu : v ≤ 35344 := by
    have hh : (D : ℝ) < 1249198336 := by exact_mod_cast (show D < 1249198336 by omega)
    nlinarith
  have hr : (404100/1000000 : ℝ)*t^3 ≤ radius183 D := by
    unfold radius183
    change (404100/1000000 : ℝ)*fourthRoot D^3 ≤ _
    exact Nat.le_ceil ((404100/1000000 : ℝ)*fourthRoot D^3)
  have hr2 := pow_le_pow_left₀ (show 0 ≤ (404100/1000000 : ℝ)*t^3 by
    have : 0 ≤ t := by linarith
    positivity) hr 2
  have hsub : (range 147).biUnion (strip v) ⊆ ellipsePairs D (radius183 D) := by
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
    have hrv : (404100/1000000 : ℝ)^2*v^3 ≤ (radius183 D : ℝ)^2 := by
      unfold v
      ring_nf at hr2 ⊢
      exact hr2
    ring_nf at hx2 hc hrv ⊢
    linarith only [hx2,hc,hrv]
  have hdis : Set.PairwiseDisjoint (↑(range 147) : Set ℕ) (strip v) := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro z hz hw
    simp only [strip,mem_product,mem_singleton] at hz hw
    omega
  have hh := card_le_card hsub
  rw [card_biUnion hdis] at hh
  calc
    _ = (508929/1000000 : ℝ)*v^2 + 600000 := by rw [hd]
    _ ≤ ∑ i ∈ range 147, (2*(v*chord v i)-1) := chord_total v hl hu
    _ ≤ ∑ i ∈ range 147, ((strip v i).card : ℝ) := sum_le_sum (fun i _ => strip_card v i)
    _ ≤ _ := by exact_mod_cast hh

theorem count_capacity_183 (D : Nat) (hD : 1121513121 ≤ D) (hmax : D < 1249198336) :
    2*R D+Phase485.S28 D < (ellipsePairs D (radius183 D)).card := by
  let C := (ellipsePairs D (radius183 D)).card
  have hD0 : 0 < D := by omega
  have hDp : (0 : Real) < D := by exact_mod_cast hD0
  have hlo := count_lower_183 D hD hmax
  have hrnat : 4*R D ≤ D := by unfold R envelopeR; omega
  have hsnat : 28*Phase485.S28 D ≤ R D := by unfold Phase485.S28; omega
  have hr : (4 : Real)*(R D : Real) ≤ D := by exact_mod_cast hrnat
  have hs : (28 : Real)*(Phase485.S28 D : Real) ≤ R D := by exact_mod_cast hsnat
  have hlt : (2 : Real)*(R D : Real)+(Phase485.S28 D : Real) < (C : Real) := by
    dsimp [C]
    linarith only [hlo,hr,hs,hDp]
  exact_mod_cast hlt

theorem gram_pos_183 (D : Nat) (hD : 1121513121 ≤ D) (hmax : D < 1249198336) :
    0 < (integerRectangularTraceGram
      (ellipsePairs D (radius183 D)) D (Phase485.S28 D) (R D) (Phase485.S28 D)).det := by
  have hc := count_capacity_183 D hD hmax
  exact ellipseIntegerTraceGram_det_pos_of_count
    D (radius183 D) (Phase485.S28 D) (R D) (Phase485.S28 D)
    (by omega)
    (by change 1 ≤ D/4; omega)
    (by change 1 ≤ D/4/28; omega)
    le_rfl
    (by omega)



end
end TenthDiscriminant.Phase506
