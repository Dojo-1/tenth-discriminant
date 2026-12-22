import TenthDiscriminant.Phase485Aspect28Domain195

/-! Local aspect-28 estimates on the interval from 190^4 to 191^4. -/
namespace TenthDiscriminant.Phase504
open FirstCertificate FirstCertificate.Tuned Phase408 RadialCutoff
open scoped BigOperators Classical
set_option autoImplicit false
noncomputable section

theorem dimensions_190 (D : Nat) (hD : 1303210000 ≤ D) :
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


theorem log_R_bounds_sharp_190 (D : Nat) (hD : 1303210000 ≤ D) :
    Real.log D-13863/10000 ≤ Real.log (R D) ∧
    Real.log (R D) ≤ Real.log D-13862/10000 := by
  have hd := dimensions_190 D (by omega)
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

theorem fourthRoot_ge_1900 (D : Nat) (hD : 1303210000 ≤ D) :
    (1900/10 : Real) ≤ fourthRoot D := by
  unfold fourthRoot
  apply Real.le_sqrt_of_sq_le
  apply Real.le_sqrt_of_sq_le
  have hd : (1303210000 : Real) ≤ D := by exact_mod_cast hD
  linarith only [hd]

theorem R_ge_47499_cubes_190 (D : Nat) (hD : 1303210000 ≤ D) :
    (47499/1000 : Real)*fourthRoot D^3 ≤ R D := by
  have hi := fourthRoot_identities D
  have ht := fourthRoot_ge_1900 D (by omega)
  have hc : (1900/10 : Real)^3 ≤ fourthRoot D^3 :=
    pow_le_pow_left₀ (by norm_num) ht 3
  have hgap : (4/1000 : Real) ≤ fourthRoot D-4*(47499/1000 : Real) := by linarith
  have hm := mul_le_mul_of_nonneg_right hgap (pow_nonneg hi.1 3)
  have hfloor : D ≤ 4*R D+3 := by unfold R envelopeR; omega
  have hf : (D : Real) ≤ 4*(R D : Real)+3 := by exact_mod_cast hfloor
  rw [← hi.2.2] at hf
  nlinarith only [hf,hm,hc]

theorem log_over_R_sharp_190 (D : Nat) (hD : 1303210000 ≤ D) :
    Real.log D/(R D : Real) ≤ 1/1000000 := by
  have hi := fourthRoot_identities D
  have ht := fourthRoot_ge_1900 D (by omega)
  have htpos : 0 < fourthRoot D := by linarith
  have hR := R_ge_47499_cubes_190 D (by omega)
  have hRp : (0 : Real) < R D := by
    have hd := dimensions_190 D (by omega)
    exact_mod_cast (show 0 < R D by omega)
  have h2 : (1900/10 : Real)^2 ≤ fourthRoot D^2 :=
    pow_le_pow_left₀ (by norm_num) ht 2
  have hsq : (4/3 : Real) ≤ (47499/1000000000 : Real)*fourthRoot D^2 := by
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



theorem count_log_error_190 (D : Nat) (hD : 1303210000 ≤ D) :
    Real.log (2*(4*(D : Real))*Phase485.S28 D)/(R D : Real) ≤ 3/1000000 := by
  have hd := dimensions_190 D (by omega)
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
  have hlog := (div_le_iff₀ hr).mp (log_over_R_sharp_190 D (by omega))
  have hR : (100000000 : Real) ≤ R D := by exact_mod_cast hd.1
  apply (div_le_iff₀ hr).2
  norm_num only [Nat.cast_ofNat] at hl
  linarith only [hl,h8,hlog,hR]

theorem log_radius190_factor :
    Real.log (403001/1000000 : Real) ≤ -90880/100000 := by
  have hc : checkPositiveLogBounds 8 (1000000/403001) 1
      (90880/100000) (90883/100000) = true := by
    norm_num [checkPositiveLogBounds, binaryLogLowerRat,
      binaryLogUpperRat, oddLogPrefixRat, oddLogRemainderRat, Finset.sum_range_succ]
  have h := checkPositiveLogBounds_sound 8 (1000000/403001) 1
      (90880/100000) (90883/100000) hc
  push_cast at h
  have he : (403001/1000000 : Real) = (1000000/403001 : Real)⁻¹ := by norm_num
  rw [he, Real.log_inv]
  linarith [h.1]

theorem log_floor_from_190 (D : Nat) (hD : 1303210000 ≤ D) :
    (209880/10000 : Real) ≤ Real.log (D : Real) := by
  have hc : checkPositiveLogBounds 8 (1303210000 : Rat) 30
      (209880/10000) (209890/10000) = true := by
    norm_num [checkPositiveLogBounds,binaryLogLowerRat,binaryLogUpperRat,
      oddLogPrefixRat,oddLogRemainderRat,Finset.sum_range_succ]
  have h := checkPositiveLogBounds_sound 8 (1303210000 : Rat) 30
    (209880/10000) (209890/10000) hc
  norm_num at h
  have hn : (1303210000 : Nat) ≤ D := by omega
  have hR : (1303210000 : Real) ≤ D := by exact_mod_cast hn
  have hh := h.1.trans (Real.log_le_log (by norm_num) hR)
  linarith only [hh]


def radius190 (D : Nat) : Nat := ⌈(403000/1000000 : Real)*fourthRoot D^3⌉₊




theorem radius_upper_190 (D : Nat) (hD : 1303210000 ≤ D) :
    (radius190 D : Real) ≤ (403001/1000000 : Real)*fourthRoot D^3 := by
  have ht := fourthRoot_ge_1900 D hD
  have hc : (1900/10 : Real)^3 ≤ fourthRoot D^3 :=
    pow_le_pow_left₀ (by norm_num) ht 3
  have hceil : (radius190 D : Real) < (403000/1000000 : Real)*fourthRoot D^3+1 := by
    unfold radius190
    exact Nat.ceil_lt_add_one (by positivity)
  nlinarith only [hc,hceil]


theorem radius_guards_190 (D : Nat) (hD : 1303210000 ≤ D) :
    10 ≤ radius190 D ∧ radius190 D < R D := by
  have ht := fourthRoot_ge_1900 D hD
  have hc : (1900/10 : Real)^3 ≤ fourthRoot D^3 :=
    pow_le_pow_left₀ (by norm_num) ht 3
  have hlo : (403000/1000000 : Real)*fourthRoot D^3 ≤ (radius190 D : Real) := by
    unfold radius190
    exact Nat.le_ceil _
  have hu := radius_upper_190 D hD
  have hR := R_ge_47499_cubes_190 D hD
  have h10 : (10 : Real) ≤ radius190 D := by nlinarith only [hlo,hc]
  have hlt : (radius190 D : Real) < R D := by nlinarith only [hu,hR,hc]
  exact ⟨by exact_mod_cast h10, by exact_mod_cast hlt⟩

theorem log_radius_upper_190 (D : Nat) (hD : 1303210000 ≤ D) :
    Real.log (radius190 D) ≤ (3/4 : Real)*Real.log D-90880/100000 := by
  have hi := fourthRoot_identities D
  have ht := fourthRoot_ge_1900 D hD
  have htpos : 0 < fourthRoot D := by linarith
  have hthin : (0 : Real) < radius190 D := by
    exact_mod_cast (show 0 < radius190 D by
      have h := (radius_guards_190 D hD).1
      omega)
  have h := Real.log_le_log hthin (radius_upper_190 D hD)
  rw [Real.log_mul (by norm_num : (403001/1000000 : Real) ≠ 0)
      (pow_ne_zero _ htpos.ne'),Real.log_pow] at h
  have hroot : 4*Real.log (fourthRoot D) = Real.log D := by
    have hh := congrArg Real.log hi.2.2
    rw [Real.log_pow] at hh
    simpa only [Nat.cast_ofNat] using hh
  norm_num only [Nat.cast_ofNat] at h
  linarith [log_radius190_factor]


theorem stronger_dimensions_190 (D : Nat) (hD : 1303210000 ≤ D) :
    10000000 ≤ Phase485.S28 D ∧ 325000000 ≤ R D ∧
    28*Phase485.S28 D ≤ R D ∧ (R D : Real) ≤ (28000004/1000000 : Real)*Phase485.S28 D ∧
    1000 ≤ radius190 D ∧ radius190 D ≤ Phase485.S28 D := by
  have hs : 10000000 ≤ Phase485.S28 D := by unfold Phase485.S28 R envelopeR; omega
  have hr : 325000000 ≤ R D := by unfold R envelopeR; omega
  have h25 : 28*Phase485.S28 D ≤ R D := by unfold Phase485.S28; omega
  have hf : R D ≤ 28*Phase485.S28 D+27 := by unfold Phase485.S28; omega
  have hn : 1000000*R D ≤ 28000004*Phase485.S28 D := by omega
  have hnr : (1000000 : Real)*R D ≤ 28000004*Phase485.S28 D := by exact_mod_cast hn
  have hK : (R D : Real) ≤ (28000004/1000000 : Real)*Phase485.S28 D := by linarith
  let t := fourthRoot D
  have hi := fourthRoot_identities D
  have ht : (1900/10 : Real) ≤ t := fourthRoot_ge_1900 D hD
  have ht3 : (1900/10 : Real)^3 ≤ t^3 := pow_le_pow_left₀ (by norm_num) ht 3
  have hlo : (403000/1000000 : Real)*t^3 ≤ (radius190 D : Real) := by
    unfold radius190
    exact Nat.le_ceil _
  have h1000 : (1000 : Real) ≤ radius190 D := by nlinarith only [hlo,ht3]
  have hceil : (radius190 D : Real) ≤ (403001/1000000 : Real)*t^3 :=
    radius_upper_190 D hD
  have hfloor : D ≤ 112*Phase485.S28 D+111 := by unfold Phase485.S28 R envelopeR; omega
  have hfloorR : (D : Real) ≤ 112*(Phase485.S28 D : Real)+111 := by exact_mod_cast hfloor
  have hgap : (1/20 : Real) ≤ t/112-(403001/1000000 : Real) := by
    linarith only [ht]
  have hm := mul_le_mul_of_nonneg_right hgap (pow_nonneg (show 0 ≤ t by linarith) 3)
  have he : t^4 = (D : Real) := hi.2.2
  have hrad : (radius190 D : Real) ≤ Phase485.S28 D := by
    rw [← he] at hfloorR
    nlinarith only [hm,hceil,hfloorR,ht3]
  exact ⟨hs,hr,h25,hK,by exact_mod_cast h1000,by exact_mod_cast hrad⟩


theorem count_le_sharp_190 (D : Nat) (hD : 1303210000 ≤ D) :
    ellipsePaddedUpperCount D (radius190 D) (ellipseVerticalBound D (radius190 D)) ≤
      (520000/1000000 : Real)*(D : Real) := by
  let t := fourthRoot D
  let a : Real := 403001/1000000
  have hi := fourthRoot_identities D
  have ht : (1900/10 : Real) ≤ t := fourthRoot_ge_1900 D hD
  have htpos : 0 < t := by linarith
  have ht2 : 0 < t^2 := pow_pos htpos 2
  have hu : (radius190 D : Real) ≤ a*t^3 := radius_upper_190 D hD
  have hru : (radius190 D : Real)^2 ≤ (a*t^3)^2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hu 2
  have hpi : Real.pi ≤ (3141593/1000000 : Real) := by
    have h := Real.pi_lt_d20
    linarith
  have hp := mul_le_mul_of_nonneg_right hpi (sq_nonneg (radius190 D : Real))
  have hpi2 := mul_le_mul_of_nonneg_left hru (by norm_num : (0 : Real) ≤ 3141593/1000000)
  have hy : (ellipseVerticalBound D (radius190 D) : Real) ≤
      (radius190 D : Real)/Real.sqrt D := by
    unfold ellipseVerticalBound
    exact Nat.floor_le (by positivity)
  have hsqrt : Real.sqrt D = t^2 := hi.2.1.symm
  rw [hsqrt] at hy
  have hy2 := (le_div_iff₀ ht2).mp hy
  have ht6 : t^4*t^2=t^6 := by ring
  have hd : (D : Real)=t^4 := hi.2.2.symm
  have hsmall1 : (1900/10 : Real)*t^5 ≤ t^6 := by
    have h := mul_le_mul_of_nonneg_right ht (pow_nonneg htpos.le 5)
    nlinarith only [h]
  have hsmall3 : (1900/10 : Real)^3*t^3 ≤ t^6 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : Real) ≤ 1900/10) ht 3
    have hm := mul_le_mul_of_nonneg_right h (pow_nonneg htpos.le 3)
    nlinarith only [hm]
  have hsmall4 : (1900/10 : Real)^4*t^2 ≤ t^6 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : Real) ≤ 1900/10) ht 4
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

theorem count_le_190 (D : Nat) (hD : 1303210000 ≤ D) :
    ellipsePaddedUpperCount D (radius190 D) (ellipseVerticalBound D (radius190 D)) ≤
      4*(D : Real) := by
  have h := count_le_sharp_190 D hD
  have hD0 : (0 : Real) ≤ D := by exact_mod_cast Nat.zero_le D
  linarith only [h,hD0]

theorem log_ratio_bounds_190 (D : Nat) (hD : 1303210000 ≤ D) :
    0 ≤ Real.log ((R D : Real)/radius190 D) ∧
    Real.log ((R D : Real)/radius190 D) ≤ Real.log D := by
  have hthin : 0 < radius190 D := by
    have h := (radius_guards_190 D hD).1
    omega
  have hr := (radius_guards_190 D hD).2
  have hp : (0 : Real) < radius190 D := by exact_mod_cast hthin
  have hRp : (0 : Real) < R D := by exact_mod_cast (lt_trans hthin hr)
  have hlr := (log_R_bounds_sharp_190 D hD).2
  have hlp : 0 ≤ Real.log (radius190 D) :=
    Real.log_nonneg (by exact_mod_cast hthin)
  have hratio : (1 : Real) ≤ (R D : Real)/radius190 D := by
    apply (le_div_iff₀ hp).2
    simpa only [one_mul] using
      (show (radius190 D : Real) ≤ R D by exact_mod_cast hr.le)
  refine ⟨Real.log_nonneg hratio,?_⟩
  rw [Real.log_div hRp.ne' hp.ne']
  linarith


theorem endpoint_error_190 (D : Nat) (hD : 1303210000 ≤ D) :
    2*((Phase485.S28 D : Real)-1)/(R D : Real)^2*
      (radius190 D+Real.log ((R D : Real)/radius190 D)) ≤ 607/1000000 := by
  have hd := dimensions_190 D hD
  have hr : (0 : Real) < R D := by exact_mod_cast (show 0 < R D by omega)
  have hs : (0 : Real) ≤ (Phase485.S28 D : Real)-1 := by
    have h : (500000 : Real) ≤ Phase485.S28 D := by exact_mod_cast hd.2.1
    linarith
  have hratio := log_ratio_bounds_190 D hD
  have hu := radius_upper_190 D hD
  have hcube := R_ge_47499_cubes_190 D hD
  have hnonneg : 0 ≤ fourthRoot D^3 :=
    pow_nonneg (fourthRoot_identities D).1 3
  have hrad : (radius190 D : Real) ≤ (8485/1000000 : Real)*R D := by
    nlinarith only [hu,hcube,hnonneg]
  have hlog := (div_le_iff₀ hr).mp (log_over_R_sharp_190 D hD)
  have hc : 2*((Phase485.S28 D : Real)-1) ≤ (2/28 : Real)*R D := by
    linarith [hd.2.2.2.2.2.2]
  have hpos : 0 ≤ (radius190 D : Real)+Real.log ((R D : Real)/radius190 D) :=
    add_nonneg (Nat.cast_nonneg _) hratio.1
  have hm := mul_le_mul_of_nonneg_right hc hpos
  have hsbound : (radius190 D : Real)+Real.log ((R D : Real)/radius190 D) ≤
      (8486/1000000 : Real)*R D := by linarith
  have he := mul_le_mul_of_nonneg_left hsbound hr.le
  have hdiv : 2*((Phase485.S28 D : Real)-1)*
      (radius190 D+Real.log ((R D : Real)/radius190 D))/(R D : Real)^2 ≤
      607/1000000 := by
    apply (div_le_iff₀ (sq_pos_of_pos hr)).2
    nlinarith only [hm,he,sq_nonneg (R D : Real)]
  convert hdiv using 1
  ring

theorem normalized_upper_190 (D : Nat) (hD : 1303210000 ≤ D) :
    enderUpperB (R D) (Phase485.S28 D) (Phase485.S28 D) (radius190 D)
      (4*(D : Real))/comparisonScale (R D) (Phase485.S28 D) ≤
      (89/112 : Real)*Real.log D-104500/100000 := by
  have hd := dimensions_190 D hD
  have hRn : 0 < R D := by omega
  have hSn : 1 ≤ Phase485.S28 D := by omega
  have hr : (0 : Real) < R D := by exact_mod_cast hRn
  have hs : (0 : Real) ≤ Phase485.S28 D := Nat.cast_nonneg _
  rw [upperB_normalized _ _ _ _ hRn hSn (by have h := (radius_guards_190 D hD).1; omega)]
  have hfirst := count_log_error_190 D hD
  have hend := endpoint_error_190 D hD
  have hu := log_floor_from_190 D hD
  have hlogR := (log_R_bounds_sharp_190 D hD).2
  have hlogrho := log_radius_upper_190 D hD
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
    (show 0 ≤ (5/4 : Real)*Real.log D-386360/100000 by linarith)
  nlinarith only [hfirst,hend,hrad,hRlog,hdrop,hmain]



open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

def table0 : List ℕ := [
  9325497, 15426110, 19671423, 23107680, 26056954, 28669930, 31031675, 33195856, 35198933,
  37067032, 38819645, 40471779, 42035281, 43519707, 44932893, 46281366, 47570630, 48805377,
  49989647, 51126948, 52220349, 53272552, 54285954, 55262689, 56204669, 57113613, 57991076,
  58838464, 59657060, 60448034, 61212457, 61951310, 62665500, 63355859, 64023159, 64668113,
  65291384, 65893587, 66475295, 67037041, 67579323, 68102605, 68607323, 69093884, 69562668,
  70014033, 70448313, 70865823, 71266856, 71651691, 72020586, 72373786, 72711518, 73033998,
  73341426, 73633992, 73911872, 74175231, 74424222, 74658990, 74879669, 75086382, 75279246,
  75458365, 75623838, 75775754, 75914194, 76039232, 76150934, 76249359, 76334559, 76406576,
  76465449, 76511207, 76543875, 76563469, 76570000, 76563469, 76543875, 76511207, 76465449,
  76406576, 76334559, 76249359, 76150934, 76039232, 75914194, 75775754, 75623838, 75458365,
  75279246, 75086382, 74879669, 74658990, 74424222, 74175231, 73911872, 73633992, 73341426,
  73033998, 72711518, 72373786, 72020586, 71651691, 71266856, 70865823, 70448313, 70014033,
  69562668, 69093884, 68607323, 68102605, 67579323, 67037041, 66475295, 65893587, 65291384,
  64668113, 64023159, 63355859, 62665500, 61951310, 61212457, 60448034, 59657060, 58838464,
  57991076, 57113613, 56204669, 55262689, 54285954, 53272552, 52220349, 51126948, 49989647,
  48805377, 47570630, 46281366, 44932893, 43519707, 42035281, 40471779, 38819645, 37067032,
  35198933, 33195856, 31031675, 28669930, 26056954, 23107680, 19671423, 15426110, 9325497]

def table1 : List ℕ := [
  12200111, 17315967, 21185908, 24409889, 27218426, 29729492, 32013164, 34115139, 36067197,
  37892515, 39608619, 41229149, 42764970, 44224910, 45616255, 46945103, 48216622, 49435237,
  50604769, 51728548, 52809494, 53850187, 54852919, 55819734, 56752468, 57652777, 58522155,
  59361963, 60173438, 60957712, 61715822, 62448720, 63157285, 63842327, 64504594, 65144782,
  65763536, 66361455, 66939097, 67496983, 68035598, 68555398, 69056807, 69540223, 70006019,
  70454543, 70886125, 71301071, 71699670, 72082194, 72448897, 72800018, 73135782, 73456400,
  73762068, 74052972, 74329285, 74591170, 74838778, 75072250, 75291717, 75497302, 75689118,
  75867270, 76031853, 76182955, 76320657, 76445030, 76556141, 76654045, 76738795, 76810433,
  76868997, 76914515, 76947012, 76966503, 76973000, 76966503, 76947012, 76914515, 76868997,
  76810433, 76738795, 76654045, 76556141, 76445030, 76320657, 76182955, 76031853, 75867270,
  75689118, 75497302, 75291717, 75072250, 74838778, 74591170, 74329285, 74052972, 73762068,
  73456400, 73135782, 72800018, 72448897, 72082194, 71699670, 71301071, 70886125, 70454543,
  70006019, 69540223, 69056807, 68555398, 68035598, 67496983, 66939097, 66361455, 65763536,
  65144782, 64504594, 63842327, 63157285, 62448720, 61715822, 60957712, 60173438, 59361963,
  58522155, 57652777, 56752468, 55819734, 54852919, 53850187, 52809494, 51728548, 50604769,
  49435237, 48216622, 46945103, 45616255, 44224910, 42764970, 41229149, 39608619, 37892515,
  36067197, 34115139, 32013164, 29729492, 27218426, 24409889, 21185908, 17315967, 12200111]

def width (v i : ℕ) : ℕ :=
  if v = 36100 then table0[i]?.getD 0 else table1[i]?.getD 0

theorem endpoints : (∑ i ∈ range 153, width 36100 i) = 9210435552 ∧
    (∑ i ∈ range 153, width 36481 i) = 9302047098 := by decide +kernel

theorem pointCheck : ∀ i ∈ range 153,
    ((width 36100 i : ℤ)^2 + 1000000000000*((i : ℤ)-76)^2 ≤ 403000^2*36100) ∧
    ((width 36481 i : ℤ)^2 + 1000000000000*((i : ℤ)-76)^2 ≤ 403000^2*36481) := by
  decide +kernel

def chord (v : ℝ) (i : ℕ) : ℝ :=
  ((36481-v)*width 36100 i+(v-36100)*width 36481 i)/381000000

theorem chord_bound (v : ℝ) (hl : 36100 ≤ v) (hu : v ≤ 36481)
    (i : ℕ) (hi : i ∈ range 153) :
    (chord v i)^2 + ((i : ℝ)-76)^2 ≤ (403000/1000000 : ℝ)^2*v := by
  obtain ⟨ha,hb⟩ := pointCheck i hi
  have ha' := (Int.cast_le (R := ℝ)).mpr ha
  have hb' := (Int.cast_le (R := ℝ)).mpr hb
  push_cast at ha' hb'
  have h1 := mul_le_mul_of_nonneg_left ha' (sub_nonneg.mpr hu)
  have h2 := mul_le_mul_of_nonneg_left hb' (sub_nonneg.mpr hl)
  have h3 := mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl))
    (sq_nonneg ((width 36100 i : ℝ)-width 36481 i))
  unfold chord
  ring_nf at h1 h2 h3 ⊢
  linarith only [h1,h2,h3]

theorem chord_total (v : ℝ) (hl : 36100 ≤ v) (hu : v ≤ 36481) :
    (508929/1000000 : ℝ)*v^2 ≤ ∑ i ∈ range 153, (2*(v*chord v i)-1) := by
  have ha : (∑ i ∈ range 153, (width 36100 i : ℝ)) = 9210435552 := by
    exact_mod_cast endpoints.1
  have hb : (∑ i ∈ range 153, (width 36481 i : ℝ)) = 9302047098 := by
    exact_mod_cast endpoints.2
  simp only [chord, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
    ← Finset.mul_sum, ← Finset.sum_div, sum_add_distrib, ha, hb]
  push_cast
  nlinarith only [hl, hu, sq_nonneg (v-36100), mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]

def strip (v : ℝ) (i : ℕ) : Finset (ℤ × ℤ) :=
  let m : ℤ := ⌊v*chord v i⌋
  Icc (-m) m ×ˢ {((i : ℤ)-76)}

theorem strip_card (v : ℝ) (i : ℕ) :
    2*(v*chord v i)-1 ≤ ((strip v i).card : ℝ) := by
  simp only [strip, card_product, card_singleton, mul_one, Int.card_Icc]
  have h := Int.lt_floor_add_one (v*chord v i)
  have h' : ⌊v*chord v i⌋ + 1 - -⌊v*chord v i⌋ ≤ ((⌊v*chord v i⌋ + 1 - -⌊v*chord v i⌋).toNat : ℤ) := by omega
  have hh := (Int.cast_le (R := ℝ)).mpr h'
  push_cast at hh
  linarith

theorem count_lower_190 (D : Nat) (hD : 1303210000 ≤ D) (hmax : D < 1330863361) :
    (508929/1000000 : Real)*(D : Real) ≤ ((ellipsePairs D (radius190 D)).card : Real) := by
  let t := fourthRoot D
  let v := t^2
  have ht : (1900/10 : Real) ≤ t := fourthRoot_ge_1900 D hD
  have hd : v^2 = (D : ℝ) := by
    change (fourthRoot D ^ 2)^2 = _
    rw [← pow_mul]
    exact (fourthRoot_identities D).2.2
  have hl : 36100 ≤ v := by
    have hh : (1303210000 : ℝ) ≤ D := by exact_mod_cast hD
    have hv : 0 ≤ v := sq_nonneg t
    by_contra! h
    have hp := mul_pos (sub_pos.mpr h) (show 0 < 36100 + v by linarith)
    nlinarith only [hh,hd,hp]
  have hu : v ≤ 36481 := by
    have hh : (D : ℝ) < 1330863361 := by exact_mod_cast (show D < 1330863361 by omega)
    nlinarith
  have hr : (403000/1000000 : ℝ)*t^3 ≤ radius190 D := by
    unfold radius190
    change (403000/1000000 : ℝ)*fourthRoot D^3 ≤ _
    exact Nat.le_ceil ((403000/1000000 : ℝ)*fourthRoot D^3)
  have hr2 := pow_le_pow_left₀ (show 0 ≤ (403000/1000000 : ℝ)*t^3 by
    have : 0 ≤ t := by linarith
    positivity) hr 2
  have hsub : (range 153).biUnion (strip v) ⊆ ellipsePairs D (radius190 D) := by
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
    have hrv : (403000/1000000 : ℝ)^2*v^3 ≤ (radius190 D : ℝ)^2 := by
      unfold v
      ring_nf at hr2 ⊢
      exact hr2
    ring_nf at hx2 hc hrv ⊢
    linarith only [hx2,hc,hrv]
  have hdis : Set.PairwiseDisjoint (↑(range 153) : Set ℕ) (strip v) := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro z hz hw
    simp only [strip,mem_product,mem_singleton] at hz hw
    omega
  have hh := card_le_card hsub
  rw [card_biUnion hdis] at hh
  calc
    _ = (508929/1000000 : ℝ)*v^2 := by rw [hd]
    _ ≤ ∑ i ∈ range 153, (2*(v*chord v i)-1) := chord_total v hl hu
    _ ≤ ∑ i ∈ range 153, ((strip v i).card : ℝ) := sum_le_sum (fun i _ => strip_card v i)
    _ ≤ _ := by exact_mod_cast hh

theorem count_capacity_190 (D : Nat) (hD : 1303210000 ≤ D) (hmax : D < 1330863361) :
    2*R D+Phase485.S28 D < (ellipsePairs D (radius190 D)).card := by
  let C := (ellipsePairs D (radius190 D)).card
  have hD0 : 0 < D := by omega
  have hDp : (0 : Real) < D := by exact_mod_cast hD0
  have hlo := count_lower_190 D hD hmax
  have hrnat : 4*R D ≤ D := by unfold R envelopeR; omega
  have hsnat : 28*Phase485.S28 D ≤ R D := by unfold Phase485.S28; omega
  have hr : (4 : Real)*(R D : Real) ≤ D := by exact_mod_cast hrnat
  have hs : (28 : Real)*(Phase485.S28 D : Real) ≤ R D := by exact_mod_cast hsnat
  have hlt : (2 : Real)*(R D : Real)+(Phase485.S28 D : Real) < (C : Real) := by
    dsimp [C]
    linarith only [hlo,hr,hs,hDp]
  exact_mod_cast hlt

theorem gram_pos_190 (D : Nat) (hD : 1303210000 ≤ D) (hmax : D < 1330863361) :
    0 < (integerRectangularTraceGram
      (ellipsePairs D (radius190 D)) D (Phase485.S28 D) (R D) (Phase485.S28 D)).det := by
  have hc := count_capacity_190 D hD hmax
  exact ellipseIntegerTraceGram_det_pos_of_count
    D (radius190 D) (Phase485.S28 D) (R D) (Phase485.S28 D)
    (by omega)
    (by change 1 ≤ D/4; omega)
    (by change 1 ≤ D/4/28; omega)
    le_rfl
    (by omega)



end
end TenthDiscriminant.Phase504
