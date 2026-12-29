import TenthDiscriminant.Phase485Aspect28Domain195

/-! Local aspect-28 estimates on the interval from 873600000 to 173^4. -/
namespace TenthDiscriminant.Phase516
open FirstCertificate FirstCertificate.Tuned Phase408 RadialCutoff
open scoped BigOperators Classical
set_option autoImplicit false
noncomputable section

theorem dimensions_873600000 (D : Nat) (hD : 873600000 ≤ D) :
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


theorem log_R_bounds_sharp_873600000 (D : Nat) (hD : 873600000 ≤ D) :
    Real.log D-13863/10000 ≤ Real.log (R D) ∧
    Real.log (R D) ≤ Real.log D-13862/10000 := by
  have hd := dimensions_873600000 D (by omega)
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

theorem fourthRoot_ge_17192 (D : Nat) (hD : 873600000 ≤ D) :
    (17192/100 : Real) ≤ fourthRoot D := by
  unfold fourthRoot
  apply Real.le_sqrt_of_sq_le
  apply Real.le_sqrt_of_sq_le
  have hd : (873600000 : Real) ≤ D := by exact_mod_cast hD
  linarith only [hd]

theorem R_ge_42979_cubes_873600000 (D : Nat) (hD : 873600000 ≤ D) :
    (42979/1000 : Real)*fourthRoot D^3 ≤ R D := by
  have hi := fourthRoot_identities D
  have ht := fourthRoot_ge_17192 D (by omega)
  have hc : (17192/100 : Real)^3 ≤ fourthRoot D^3 :=
    pow_le_pow_left₀ (by norm_num) ht 3
  have hgap : (4/1000 : Real) ≤ fourthRoot D-4*(42979/1000 : Real) := by linarith
  have hm := mul_le_mul_of_nonneg_right hgap (pow_nonneg hi.1 3)
  have hfloor : D ≤ 4*R D+3 := by unfold R envelopeR; omega
  have hf : (D : Real) ≤ 4*(R D : Real)+3 := by exact_mod_cast hfloor
  rw [← hi.2.2] at hf
  nlinarith only [hf,hm,hc]

theorem log_over_R_sharp_873600000 (D : Nat) (hD : 873600000 ≤ D) :
    Real.log D/(R D : Real) ≤ 1/1000000 := by
  have hi := fourthRoot_identities D
  have ht := fourthRoot_ge_17192 D (by omega)
  have htpos : 0 < fourthRoot D := by linarith
  have hR := R_ge_42979_cubes_873600000 D (by omega)
  have hRp : (0 : Real) < R D := by
    have hd := dimensions_873600000 D (by omega)
    exact_mod_cast (show 0 < R D by omega)
  have h2 : (17192/100 : Real)^2 ≤ fourthRoot D^2 :=
    pow_le_pow_left₀ (by norm_num) ht 2
  have hsq : (6/5 : Real) ≤ (42979/1000000000 : Real)*fourthRoot D^2 := by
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



theorem count_log_error_873600000 (D : Nat) (hD : 873600000 ≤ D) :
    Real.log (2*(4*(D : Real))*Phase485.S28 D)/(R D : Real) ≤ 3/1000000 := by
  have hd := dimensions_873600000 D (by omega)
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
  have hlog := (div_le_iff₀ hr).mp (log_over_R_sharp_873600000 D (by omega))
  have hR : (100000000 : Real) ≤ R D := by exact_mod_cast hd.1
  apply (div_le_iff₀ hr).2
  norm_num only [Nat.cast_ofNat] at hl
  linarith only [hl,h8,hlog,hR]

theorem log_radius516_factor :
    Real.log (402501/1000000 : Real) ≤ -910057/1000000 := by
  have hc : checkPositiveLogBounds 8 (1000000/402501) 1
      (910057/1000000) (91006/100000) = true := by
    norm_num [checkPositiveLogBounds, binaryLogLowerRat,
      binaryLogUpperRat, oddLogPrefixRat, oddLogRemainderRat, Finset.sum_range_succ]
  have h := checkPositiveLogBounds_sound 8 (1000000/402501) 1
      (910057/1000000) (91006/100000) hc
  push_cast at h
  have he : (402501/1000000 : Real) = (1000000/402501 : Real)⁻¹ := by norm_num
  rw [he, Real.log_inv]
  linarith [h.1]

theorem log_floor_from_873600000 (D : Nat) (hD : 873600000 ≤ D) :
    (2058813/100000 : Real) ≤ Real.log (D : Real) := by
  have hc : checkPositiveLogBounds 8 (873600000 : Rat) 29
      (2058813/100000) (205882/10000) = true := by
    norm_num [checkPositiveLogBounds,binaryLogLowerRat,binaryLogUpperRat,
      oddLogPrefixRat,oddLogRemainderRat,Finset.sum_range_succ]
  have h := checkPositiveLogBounds_sound 8 (873600000 : Rat) 29
    (2058813/100000) (205882/10000) hc
  norm_num at h
  have hn : (873600000 : Nat) ≤ D := by omega
  have hR : (873600000 : Real) ≤ D := by exact_mod_cast hn
  have hh := h.1.trans (Real.log_le_log (by norm_num) hR)
  linarith only [hh]


def radius516 (D : Nat) : Nat := ⌈(402500/1000000 : Real)*fourthRoot D^3⌉₊




theorem radius_upper_873600000 (D : Nat) (hD : 873600000 ≤ D) :
    (radius516 D : Real) ≤ (402501/1000000 : Real)*fourthRoot D^3 := by
  have ht := fourthRoot_ge_17192 D hD
  have hc : (17192/100 : Real)^3 ≤ fourthRoot D^3 :=
    pow_le_pow_left₀ (by norm_num) ht 3
  have hceil : (radius516 D : Real) < (402500/1000000 : Real)*fourthRoot D^3+1 := by
    unfold radius516
    exact Nat.ceil_lt_add_one (by positivity)
  nlinarith only [hc,hceil]


theorem radius_guards_873600000 (D : Nat) (hD : 873600000 ≤ D) :
    10 ≤ radius516 D ∧ radius516 D < R D := by
  have ht := fourthRoot_ge_17192 D hD
  have hc : (17192/100 : Real)^3 ≤ fourthRoot D^3 :=
    pow_le_pow_left₀ (by norm_num) ht 3
  have hlo : (402500/1000000 : Real)*fourthRoot D^3 ≤ (radius516 D : Real) := by
    unfold radius516
    exact Nat.le_ceil _
  have hu := radius_upper_873600000 D hD
  have hR := R_ge_42979_cubes_873600000 D hD
  have h10 : (10 : Real) ≤ radius516 D := by nlinarith only [hlo,hc]
  have hlt : (radius516 D : Real) < R D := by nlinarith only [hu,hR,hc]
  exact ⟨by exact_mod_cast h10, by exact_mod_cast hlt⟩

theorem log_radius_upper_873600000 (D : Nat) (hD : 873600000 ≤ D) :
    Real.log (radius516 D) ≤ (3/4 : Real)*Real.log D-910057/1000000 := by
  have hi := fourthRoot_identities D
  have ht := fourthRoot_ge_17192 D hD
  have htpos : 0 < fourthRoot D := by linarith
  have hthin : (0 : Real) < radius516 D := by
    exact_mod_cast (show 0 < radius516 D by
      have h := (radius_guards_873600000 D hD).1
      omega)
  have h := Real.log_le_log hthin (radius_upper_873600000 D hD)
  rw [Real.log_mul (by norm_num : (402501/1000000 : Real) ≠ 0)
      (pow_ne_zero _ htpos.ne'),Real.log_pow] at h
  have hroot : 4*Real.log (fourthRoot D) = Real.log D := by
    have hh := congrArg Real.log hi.2.2
    rw [Real.log_pow] at hh
    simpa only [Nat.cast_ofNat] using hh
  norm_num only [Nat.cast_ofNat] at h
  linarith [log_radius516_factor]


theorem stronger_dimensions_873600000 (D : Nat) (hD : 873600000 ≤ D) :
    7800000 ≤ Phase485.S28 D ∧ 218000000 ≤ R D ∧
    28*Phase485.S28 D ≤ R D ∧ (R D : Real) ≤ (28000004/1000000 : Real)*Phase485.S28 D ∧
    1000 ≤ radius516 D ∧ 64*radius516 D ≤ 17*Phase485.S28 D := by
  have hs : 7800000 ≤ Phase485.S28 D := by unfold Phase485.S28 R envelopeR; omega
  have hr : 218000000 ≤ R D := by unfold R envelopeR; omega
  have h25 : 28*Phase485.S28 D ≤ R D := by unfold Phase485.S28; omega
  have hf : R D ≤ 28*Phase485.S28 D+27 := by unfold Phase485.S28; omega
  have hn : 1000000*R D ≤ 28000004*Phase485.S28 D := by omega
  have hnr : (1000000 : Real)*R D ≤ 28000004*Phase485.S28 D := by exact_mod_cast hn
  have hK : (R D : Real) ≤ (28000004/1000000 : Real)*Phase485.S28 D := by linarith
  let t := fourthRoot D
  have hi := fourthRoot_identities D
  have ht : (17192/100 : Real) ≤ t := fourthRoot_ge_17192 D hD
  have ht3 : (17192/100 : Real)^3 ≤ t^3 := pow_le_pow_left₀ (by norm_num) ht 3
  have hlo : (402500/1000000 : Real)*t^3 ≤ (radius516 D : Real) := by
    unfold radius516
    exact Nat.le_ceil _
  have h1000 : (1000 : Real) ≤ radius516 D := by nlinarith only [hlo,ht3]
  have hceil : (radius516 D : Real) ≤ (402501/1000000 : Real)*t^3 :=
    radius_upper_873600000 D hD
  have hfloor : D ≤ 112*Phase485.S28 D+111 := by unfold Phase485.S28 R envelopeR; omega
  have hfloorR : (D : Real) ≤ 112*(Phase485.S28 D : Real)+111 := by exact_mod_cast hfloor
  have hgap : (1/20 : Real) ≤ 17*t/112-64*(402501/1000000 : Real) := by
    linarith only [ht]
  have hm := mul_le_mul_of_nonneg_right hgap (pow_nonneg (show 0 ≤ t by linarith) 3)
  have he : t^4 = (D : Real) := hi.2.2
  have hrad : 64*(radius516 D : Real) ≤ 17*Phase485.S28 D := by
    rw [← he] at hfloorR
    nlinarith only [hm,hceil,hfloorR,ht3]
  exact ⟨hs,hr,h25,hK,by exact_mod_cast h1000,by exact_mod_cast hrad⟩


theorem count_le_sharp_873600000 (D : Nat) (hD : 873600000 ≤ D) :
    ellipsePaddedUpperCount D (radius516 D) (ellipseVerticalBound D (radius516 D)) ≤
      (517000/1000000 : Real)*(D : Real) := by
  let t := fourthRoot D
  let a : Real := 402501/1000000
  have hi := fourthRoot_identities D
  have ht : (17192/100 : Real) ≤ t := fourthRoot_ge_17192 D hD
  have htpos : 0 < t := by linarith
  have ht2 : 0 < t^2 := pow_pos htpos 2
  have hu : (radius516 D : Real) ≤ a*t^3 := radius_upper_873600000 D hD
  have hru : (radius516 D : Real)^2 ≤ (a*t^3)^2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hu 2
  have hpi : Real.pi ≤ (3141593/1000000 : Real) := by
    have h := Real.pi_lt_d20
    linarith
  have hp := mul_le_mul_of_nonneg_right hpi (sq_nonneg (radius516 D : Real))
  have hpi2 := mul_le_mul_of_nonneg_left hru (by norm_num : (0 : Real) ≤ 3141593/1000000)
  have hy : (ellipseVerticalBound D (radius516 D) : Real) ≤
      (radius516 D : Real)/Real.sqrt D := by
    unfold ellipseVerticalBound
    exact Nat.floor_le (by positivity)
  have hsqrt : Real.sqrt D = t^2 := hi.2.1.symm
  rw [hsqrt] at hy
  have hy2 := (le_div_iff₀ ht2).mp hy
  have ht6 : t^4*t^2=t^6 := by ring
  have hd : (D : Real)=t^4 := hi.2.2.symm
  have hsmall1 : (17192/100 : Real)*t^5 ≤ t^6 := by
    have h := mul_le_mul_of_nonneg_right ht (pow_nonneg htpos.le 5)
    nlinarith only [h]
  have hsmall3 : (17192/100 : Real)^3*t^3 ≤ t^6 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : Real) ≤ 17192/100) ht 3
    have hm := mul_le_mul_of_nonneg_right h (pow_nonneg htpos.le 3)
    nlinarith only [hm]
  have hsmall4 : (17192/100 : Real)^4*t^2 ≤ t^6 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : Real) ≤ 17192/100) ht 4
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

theorem count_le_873600000 (D : Nat) (hD : 873600000 ≤ D) :
    ellipsePaddedUpperCount D (radius516 D) (ellipseVerticalBound D (radius516 D)) ≤
      4*(D : Real) := by
  have h := count_le_sharp_873600000 D hD
  have hD0 : (0 : Real) ≤ D := by exact_mod_cast Nat.zero_le D
  linarith only [h,hD0]

theorem log_ratio_bounds_873600000 (D : Nat) (hD : 873600000 ≤ D) :
    0 ≤ Real.log ((R D : Real)/radius516 D) ∧
    Real.log ((R D : Real)/radius516 D) ≤ Real.log D := by
  have hthin : 0 < radius516 D := by
    have h := (radius_guards_873600000 D hD).1
    omega
  have hr := (radius_guards_873600000 D hD).2
  have hp : (0 : Real) < radius516 D := by exact_mod_cast hthin
  have hRp : (0 : Real) < R D := by exact_mod_cast (lt_trans hthin hr)
  have hlr := (log_R_bounds_sharp_873600000 D hD).2
  have hlp : 0 ≤ Real.log (radius516 D) :=
    Real.log_nonneg (by exact_mod_cast hthin)
  have hratio : (1 : Real) ≤ (R D : Real)/radius516 D := by
    apply (le_div_iff₀ hp).2
    simpa only [one_mul] using
      (show (radius516 D : Real) ≤ R D by exact_mod_cast hr.le)
  refine ⟨Real.log_nonneg hratio,?_⟩
  rw [Real.log_div hRp.ne' hp.ne']
  linarith


theorem endpoint_error_873600000 (D : Nat) (hD : 873600000 ≤ D) :
    2*((Phase485.S28 D : Real)-1)/(R D : Real)^2*
      (radius516 D+Real.log ((R D : Real)/radius516 D)) ≤ 670/1000000 := by
  have hd := dimensions_873600000 D hD
  have hr : (0 : Real) < R D := by exact_mod_cast (show 0 < R D by omega)
  have hs : (0 : Real) ≤ (Phase485.S28 D : Real)-1 := by
    have h : (500000 : Real) ≤ Phase485.S28 D := by exact_mod_cast hd.2.1
    linarith
  have hratio := log_ratio_bounds_873600000 D hD
  have hu := radius_upper_873600000 D hD
  have hcube := R_ge_42979_cubes_873600000 D hD
  have hnonneg : 0 ≤ fourthRoot D^3 :=
    pow_nonneg (fourthRoot_identities D).1 3
  have hrad : (radius516 D : Real) ≤ (9366/1000000 : Real)*R D := by
    nlinarith only [hu,hcube,hnonneg]
  have hlog := (div_le_iff₀ hr).mp (log_over_R_sharp_873600000 D hD)
  have hc : 2*((Phase485.S28 D : Real)-1) ≤ (2/28 : Real)*R D := by
    linarith [hd.2.2.2.2.2.2]
  have hpos : 0 ≤ (radius516 D : Real)+Real.log ((R D : Real)/radius516 D) :=
    add_nonneg (Nat.cast_nonneg _) hratio.1
  have hm := mul_le_mul_of_nonneg_right hc hpos
  have hsbound : (radius516 D : Real)+Real.log ((R D : Real)/radius516 D) ≤
      (9367/1000000 : Real)*R D := by linarith
  have he := mul_le_mul_of_nonneg_left hsbound hr.le
  have hdiv : 2*((Phase485.S28 D : Real)-1)*
      (radius516 D+Real.log ((R D : Real)/radius516 D))/(R D : Real)^2 ≤
      670/1000000 := by
    apply (div_le_iff₀ (sq_pos_of_pos hr)).2
    nlinarith only [hm,he,sq_nonneg (R D : Real)]
  convert hdiv using 1
  ring

theorem normalized_upper_873600000 (D : Nat) (hD : 873600000 ≤ D) :
    enderUpperB (R D) (Phase485.S28 D) (Phase485.S28 D) (radius516 D)
      (4*(D : Real))/comparisonScale (R D) (Phase485.S28 D) ≤
      (89/112 : Real)*Real.log D-104732/100000 := by
  have hd := dimensions_873600000 D hD
  have hRn : 0 < R D := by omega
  have hSn : 1 ≤ Phase485.S28 D := by omega
  have hr : (0 : Real) < R D := by exact_mod_cast hRn
  have hs : (0 : Real) ≤ Phase485.S28 D := Nat.cast_nonneg _
  rw [upperB_normalized _ _ _ _ hRn hSn (by have h := (radius_guards_873600000 D hD).1; omega)]
  have hfirst := count_log_error_873600000 D hD
  have hend := endpoint_error_873600000 D hD
  have hu := log_floor_from_873600000 D hD
  have hlogR := (log_R_bounds_sharp_873600000 D hD).2
  have hlogrho := log_radius_upper_873600000 D hD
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
    (show 0 ≤ (5/4 : Real)*Real.log D-3862343/1000000 by linarith)
  nlinarith only [hfirst,hend,hrad,hRlog,hdrop,hmain]



open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

def table0 : List ℕ := [
  5220797, 12816267, 17299038, 20790784, 23733030, 26310772, 28622661, 30728760, 32668895,
  34471099, 36156005, 37739325, 39233362, 40647960, 41991150, 43269581, 44488838, 45653660,
  46768116, 47835726, 48859561, 49842318, 50786383, 51693875, 52566688, 53406523, 54214912,
  54993242, 55742772, 56464650, 57159922, 57829548, 58474410, 59095318, 59693020, 60268206,
  60821515, 61353538, 61864826, 62355887, 62827197, 63279196, 63712296, 64126879, 64523303,
  64901900, 65262981, 65606834, 65933729, 66243918, 66537633, 66815093, 67076499, 67322037,
  67551881, 67766191, 67965114, 68148783, 68317323, 68470845, 68609450, 68733228, 68842259,
  68936613, 69016351, 69081522, 69132168, 69168321, 69190004, 69197230, 69190004, 69168321,
  69132168, 69081522, 69016351, 68936613, 68842259, 68733228, 68609450, 68470845, 68317323,
  68148783, 67965114, 67766191, 67551881, 67322037, 67076499, 66815093, 66537633, 66243918,
  65933729, 65606834, 65262981, 64901900, 64523303, 64126879, 63712296, 63279196, 62827197,
  62355887, 61864826, 61353538, 60821515, 60268206, 59693020, 59095318, 58474410, 57829548,
  57159922, 56464650, 55742772, 54993242, 54214912, 53406523, 52566688, 51693875, 50786383,
  49842318, 48859561, 47835726, 46768116, 45653660, 44488838, 43269581, 41991150, 40647960,
  39233362, 37739325, 36156005, 34471099, 32668895, 30728760, 28622661, 26310772, 23733030,
  20790784, 17299038, 12816267, 5220797]

def table1 : List ℕ := [
  9364029, 14989498, 18965364, 22196510, 24973687, 27435106, 29659485, 31696767, 33581022,
  35336738, 36982226, 38531611, 39996063, 41384599, 42704625, 43962314, 45162872, 46310744,
  47409756, 48463234, 49474084, 50444871, 51377865, 52275090, 53138357, 53969297, 54769380,
  55539941, 56282191, 56997237, 57686090, 58349679, 58988855, 59604404, 60197051, 60767467,
  61316270, 61844038, 62351303, 62838563, 63306279, 63754882, 64184772, 64596323, 64989884,
  65365778, 65724310, 66065763, 66390398, 66698463, 66990186, 67265779, 67525440, 67769351,
  67997684, 68210593, 68408223, 68590706, 68758163, 68910703, 69048425, 69171417, 69279759,
  69373518, 69452754, 69517516, 69567844, 69603771, 69625319, 69632500, 69625319, 69603771,
  69567844, 69517516, 69452754, 69373518, 69279759, 69171417, 69048425, 68910703, 68758163,
  68590706, 68408223, 68210593, 67997684, 67769351, 67525440, 67265779, 66990186, 66698463,
  66390398, 66065763, 65724310, 65365778, 64989884, 64596323, 64184772, 63754882, 63306279,
  62838563, 62351303, 61844038, 61316270, 60767467, 60197051, 59604404, 58988855, 58349679,
  57686090, 56997237, 56282191, 55539941, 54769380, 53969297, 53138357, 52275090, 51377865,
  50444871, 49474084, 48463234, 47409756, 46310744, 45162872, 43962314, 42704625, 41384599,
  39996063, 38531611, 36982226, 35336738, 33581022, 31696767, 29659485, 27435106, 24973687,
  22196510, 18965364, 14989498, 9364029]

def width (v i : ℕ) : ℕ :=
  if v = 29556 then table0[i]?.getD 0 else table1[i]?.getD 0

theorem endpoints : (∑ i ∈ range 139, width 29556 i) = 7523262206 ∧
    (∑ i ∈ range 139, width 29929 i) = 7616557072 := by decide +kernel

theorem pointCheck : ∀ i ∈ range 139,
    ((width 29556 i : ℤ)^2 + 1000000000000*((i : ℤ)-69)^2 ≤ 402500^2*29556) ∧
    ((width 29929 i : ℤ)^2 + 1000000000000*((i : ℤ)-69)^2 ≤ 402500^2*29929) := by
  decide +kernel

def chord (v : ℝ) (i : ℕ) : ℝ :=
  ((29929-v)*width 29556 i+(v-29556)*width 29929 i)/373000000

/-- For a fixed row the allowed half-width is a square root of an
affine function of v = √D. The chord between certified endpoint widths
therefore fits throughout the interval. We verify this by squaring. -/
theorem chord_bound (v : ℝ) (hl : 29556 ≤ v) (hu : v ≤ 29929)
    (i : ℕ) (hi : i ∈ range 139) :
    (chord v i)^2 + ((i : ℝ)-69)^2 ≤ (402500/1000000 : ℝ)^2*v := by
  obtain ⟨ha,hb⟩ := pointCheck i hi
  have ha' := (Int.cast_le (R := ℝ)).mpr ha
  have hb' := (Int.cast_le (R := ℝ)).mpr hb
  push_cast at ha' hb'
  have h1 := mul_le_mul_of_nonneg_left ha' (sub_nonneg.mpr hu)
  have h2 := mul_le_mul_of_nonneg_left hb' (sub_nonneg.mpr hl)
  have h3 := mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl))
    (sq_nonneg ((width 29556 i : ℝ)-width 29929 i))
  unfold chord
  ring_nf at h1 h2 h3 ⊢
  linarith only [h1,h2,h3]

/-- Each symmetric integer row contributes at least twice its real
half-width minus one. Sum those rounding losses before comparing densities. -/
theorem chord_total (v : ℝ) (hl : 29556 ≤ v) (hu : v ≤ 29929) :
    (508929/1000000 : ℝ)*v^2 + 30000 ≤ ∑ i ∈ range 139, (2*(v*chord v i)-1) := by
  have ha : (∑ i ∈ range 139, (width 29556 i : ℝ)) = 7523262206 := by
    exact_mod_cast endpoints.1
  have hb : (∑ i ∈ range 139, (width 29929 i : ℝ)) = 7616557072 := by
    exact_mod_cast endpoints.2
  simp only [chord, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
    ← Finset.mul_sum, ← Finset.sum_div, sum_add_distrib, ha, hb]
  push_cast
  nlinarith only [hl, hu, sq_nonneg (v-29556), mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]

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

theorem count_lower_873600000 (D : Nat) (hD : 873600000 ≤ D) (hmax : D < 895745041) :
    (508929/1000000 : Real)*(D : Real) + 30000 ≤ ((ellipsePairs D (radius516 D)).card : Real) := by
  let t := fourthRoot D
  let v := t^2
  have ht : (17192/100 : Real) ≤ t := fourthRoot_ge_17192 D hD
  have hd : v^2 = (D : ℝ) := by
    change (fourthRoot D ^ 2)^2 = _
    rw [← pow_mul]
    exact (fourthRoot_identities D).2.2
  have hl : 29556 ≤ v := by
    have hh : (873600000 : ℝ) ≤ D := by exact_mod_cast hD
    have hv : 0 ≤ v := sq_nonneg t
    by_contra! h
    have hp := mul_pos (sub_pos.mpr h) (show 0 < 29556 + v by linarith)
    nlinarith only [hh,hd,hp]
  have hu : v ≤ 29929 := by
    have hh : (D : ℝ) < 895745041 := by exact_mod_cast (show D < 895745041 by omega)
    nlinarith
  have hr : (402500/1000000 : ℝ)*t^3 ≤ radius516 D := by
    unfold radius516
    change (402500/1000000 : ℝ)*fourthRoot D^3 ≤ _
    exact Nat.le_ceil ((402500/1000000 : ℝ)*fourthRoot D^3)
  have hr2 := pow_le_pow_left₀ (show 0 ≤ (402500/1000000 : ℝ)*t^3 by
    have : 0 ≤ t := by linarith
    positivity) hr 2
  have hsub : (range 139).biUnion (strip v) ⊆ ellipsePairs D (radius516 D) := by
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
    have hrv : (402500/1000000 : ℝ)^2*v^3 ≤ (radius516 D : ℝ)^2 := by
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

theorem count_capacity_873600000 (D : Nat) (hD : 873600000 ≤ D) (hmax : D < 895745041) :
    2*R D+Phase485.S28 D < (ellipsePairs D (radius516 D)).card := by
  let C := (ellipsePairs D (radius516 D)).card
  have hD0 : 0 < D := by omega
  have hDp : (0 : Real) < D := by exact_mod_cast hD0
  have hlo := count_lower_873600000 D hD hmax
  have hrnat : 4*R D ≤ D := by unfold R envelopeR; omega
  have hsnat : 28*Phase485.S28 D ≤ R D := by unfold Phase485.S28; omega
  have hr : (4 : Real)*(R D : Real) ≤ D := by exact_mod_cast hrnat
  have hs : (28 : Real)*(Phase485.S28 D : Real) ≤ R D := by exact_mod_cast hsnat
  have hlt : (2 : Real)*(R D : Real)+(Phase485.S28 D : Real) < (C : Real) := by
    dsimp [C]
    linarith only [hlo,hr,hs,hDp]
  exact_mod_cast hlt

theorem gram_pos_873600000 (D : Nat) (hD : 873600000 ≤ D) (hmax : D < 895745041) :
    0 < (integerRectangularTraceGram
      (ellipsePairs D (radius516 D)) D (Phase485.S28 D) (R D) (Phase485.S28 D)).det := by
  have hc := count_capacity_873600000 D hD hmax
  exact ellipseIntegerTraceGram_det_pos_of_count
    D (radius516 D) (Phase485.S28 D) (R D) (Phase485.S28 D)
    (by omega)
    (by change 1 ≤ D/4; omega)
    (by change 1 ≤ D/4/28; omega)
    le_rfl
    (by omega)



end
end TenthDiscriminant.Phase516
