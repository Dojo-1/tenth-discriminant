import TenthDiscriminant.Phase458OutwardCells
import TenthDiscriminant.Phase456Domain200

/-! Phase489 revisits Phase485 with 10⁻⁵ strip precision and D ≥ 37770².
Uniform domain transport for the selected aspect-28 chart.
The lower count interpolates 157 explicit strips on the interval below 196^4. No global class-number theorem. -/
namespace TenthDiscriminant.Phase485
open FirstCertificate FirstCertificate.Tuned Phase408 RadialCutoff
open scoped BigOperators Classical
set_option autoImplicit false
noncomputable section

theorem log_radius195_factor :
    Real.log (402571/1000000 : Real) ≤ -90988/100000 := by
  have hc : checkPositiveLogBounds 8 (1000000/402571) 1
      (90988/100000) (90990/100000) = true := by
    norm_num [checkPositiveLogBounds, binaryLogLowerRat,
      binaryLogUpperRat, oddLogPrefixRat, oddLogRemainderRat, Finset.sum_range_succ]
  have h := checkPositiveLogBounds_sound 8 (1000000/402571) 1
      (90988/100000) (90990/100000) hc
  push_cast at h
  have he : (402571/1000000 : Real) = (1000000/402571 : Real)⁻¹ := by norm_num
  rw [he, Real.log_inv]
  linarith [h.1]

theorem log_floor_from_195 (D : Nat) (hD : 1426572900 ≤ D) :
    (210785/10000 : Real) ≤ Real.log (D : Real) := by
  have hc : checkPositiveLogBounds 8 (1426572900 : Rat) 30
      (210785/10000) (210787/10000) = true := by
    norm_num [checkPositiveLogBounds,binaryLogLowerRat,binaryLogUpperRat,
      oddLogPrefixRat,oddLogRemainderRat,Finset.sum_range_succ]
  have h := checkPositiveLogBounds_sound 8 (1426572900 : Rat) 30
    (210785/10000) (210787/10000) hc
  norm_num at h
  have hn : (1426572900 : Nat) ≤ D := by omega
  have hR : (1426572900 : Real) ≤ D := by exact_mod_cast hn
  have hh := h.1.trans (Real.log_le_log (by norm_num) hR)
  linarith only [hh]


/-- New row inventory, not Tuned.S (which uses aspect 25). -/
def S28 (D : Nat) : Nat := R D/28

/-- The selected radius is shared by both source envelopes. -/
def radius195 (D : Nat) : Nat := ⌈(40257/100000 : Real)*fourthRoot D^3⌉₊

theorem dimensions_195 (D : Nat) (hD : 1415264400 ≤ D) :
    100000000 ≤ R D ∧ 500000 ≤ S28 D ∧ 10*R D ≤ 281*S28 D ∧
    R D ≤ 10000*S28 D ∧ (D : Real)/5 ≤ R D ∧
    (R D : Real) ≤ (D : Real)/4 ∧ (S28 D : Real) ≤ (R D : Real)/28 := by
  have hlo : D ≤ 5*(D/4) := by omega
  have hhi : 4*(D/4) ≤ D := by omega
  have hs : 28*((D/4)/28) ≤ D/4 := by omega
  refine ⟨by unfold R envelopeR; omega, by unfold S28 R envelopeR; omega,
    by unfold S28 R envelopeR; omega, by unfold S28 R envelopeR; omega, ?_, ?_, ?_⟩
  · have h : (D : Real) ≤ 5*(D/4 : Nat) := by exact_mod_cast hlo
    change (D : Real)/5 ≤ (D/4 : Nat)
    linarith
  · have h : 4*((D/4 : Nat) : Real) ≤ D := by exact_mod_cast hhi
    change ((D/4 : Nat) : Real) ≤ (D : Real)/4
    linarith
  · have h : 28*(((D/4)/28 : Nat) : Real) ≤ (D/4 : Nat) := by exact_mod_cast hs
    change (((D/4)/28 : Nat) : Real) ≤ ((D/4 : Nat) : Real)/28
    linarith


theorem log_R_bounds_sharp_195 (D : Nat) (hD : 1415264400 ≤ D) :
    Real.log D-13863/10000 ≤ Real.log (R D) ∧
    Real.log (R D) ≤ Real.log D-13862/10000 := by
  have hd := dimensions_195 D (by omega)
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

theorem fourthRoot_ge_1939 (D : Nat) (hD : 1415264400 ≤ D) :
    (1939/10 : Real) ≤ fourthRoot D := by
  unfold fourthRoot
  apply Real.le_sqrt_of_sq_le
  apply Real.le_sqrt_of_sq_le
  have hd : (1415264400 : Real) ≤ D := by exact_mod_cast hD
  linarith only [hd]

theorem radius_upper_195 (D : Nat) (hD : 1426572900 ≤ D) :
    (radius195 D : Real) ≤ (402571/1000000 : Real)*fourthRoot D^3 := by
  have ht := fourthRoot_ge_1939 D (by omega)
  have hc : (1939/10 : Real)^3 ≤ fourthRoot D^3 :=
    pow_le_pow_left₀ (by norm_num) ht 3
  have hceil : (radius195 D : Real) < (40257/100000 : Real)*fourthRoot D^3+1 := by
    unfold radius195
    exact Nat.ceil_lt_add_one (by positivity)
  nlinarith only [hc,hceil]

theorem R_ge_48474_cubes_195 (D : Nat) (hD : 1415264400 ≤ D) :
    (48474/1000 : Real)*fourthRoot D^3 ≤ R D := by
  have hi := fourthRoot_identities D
  have ht := fourthRoot_ge_1939 D (by omega)
  have hc : (1939/10 : Real)^3 ≤ fourthRoot D^3 :=
    pow_le_pow_left₀ (by norm_num) ht 3
  have hgap : (4/1000 : Real) ≤ fourthRoot D-4*(48474/1000 : Real) := by linarith
  have hm := mul_le_mul_of_nonneg_right hgap (pow_nonneg hi.1 3)
  have hfloor : D ≤ 4*R D+3 := by unfold R envelopeR; omega
  have hf : (D : Real) ≤ 4*(R D : Real)+3 := by exact_mod_cast hfloor
  rw [← hi.2.2] at hf
  nlinarith only [hf,hm,hc]

theorem radius_guards_195 (D : Nat) (hD : 1426572900 ≤ D) :
    10 ≤ radius195 D ∧ radius195 D < R D := by
  have ht := fourthRoot_ge_1939 D (by omega)
  have hc : (1939/10 : Real)^3 ≤ fourthRoot D^3 :=
    pow_le_pow_left₀ (by norm_num) ht 3
  have hlo : (40257/100000 : Real)*fourthRoot D^3 ≤ (radius195 D : Real) := by
    unfold radius195
    exact Nat.le_ceil _
  have hu := radius_upper_195 D hD
  have hR := R_ge_48474_cubes_195 D (by omega)
  have h10 : (10 : Real) ≤ radius195 D := by nlinarith only [hlo,hc]
  have hlt : (radius195 D : Real) < R D := by nlinarith only [hu,hR,hc]
  exact ⟨by exact_mod_cast h10, by exact_mod_cast hlt⟩

theorem log_radius_upper_195 (D : Nat) (hD : 1426572900 ≤ D) :
    Real.log (radius195 D) ≤ (3/4 : Real)*Real.log D-90988/100000 := by
  have hi := fourthRoot_identities D
  have ht := fourthRoot_ge_1939 D (by omega)
  have htpos : 0 < fourthRoot D := by linarith
  have hthin : (0 : Real) < radius195 D := by
    exact_mod_cast (show 0 < radius195 D by
      have h := (radius_guards_195 D hD).1
      omega)
  have h := Real.log_le_log hthin (radius_upper_195 D hD)
  rw [Real.log_mul (by norm_num : (402571/1000000 : Real) ≠ 0)
      (pow_ne_zero _ htpos.ne'),Real.log_pow] at h
  have hroot : 4*Real.log (fourthRoot D) = Real.log D := by
    have hh := congrArg Real.log hi.2.2
    rw [Real.log_pow] at hh
    simpa only [Nat.cast_ofNat] using hh
  norm_num only [Nat.cast_ofNat] at h
  linarith [log_radius195_factor]

theorem log_over_R_sharp_195 (D : Nat) (hD : 1415264400 ≤ D) :
    Real.log D/(R D : Real) ≤ 1/1000000 := by
  have hi := fourthRoot_identities D
  have ht := fourthRoot_ge_1939 D (by omega)
  have htpos : 0 < fourthRoot D := by linarith
  have hR := R_ge_48474_cubes_195 D (by omega)
  have hRp : (0 : Real) < R D := by
    have hd := dimensions_195 D (by omega)
    exact_mod_cast (show 0 < R D by omega)
  have h2 : (1939/10 : Real)^2 ≤ fourthRoot D^2 :=
    pow_le_pow_left₀ (by norm_num) ht 2
  have hsq : (4/3 : Real) ≤ (48474/1000000000 : Real)*fourthRoot D^2 := by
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



theorem stronger_dimensions_195 (D : Nat) (hD : 1426572900 ≤ D) :
    12636289 ≤ S28 D ∧ 353816100 ≤ R D ∧
    28*S28 D ≤ R D ∧ (R D : Real) ≤ (28000004/1000000 : Real)*S28 D ∧
    1000 ≤ radius195 D ∧ 64*radius195 D ≤ 15*S28 D := by
  have hs : 12636289 ≤ S28 D := by unfold S28 R envelopeR; omega
  have hr : 353816100 ≤ R D := by unfold R envelopeR; omega
  have h25 : 28*S28 D ≤ R D := by unfold S28; omega
  have hf : R D ≤ 28*S28 D+27 := by unfold S28; omega
  have hn : 1000000*R D ≤ 28000004*S28 D := by omega
  have hnr : (1000000 : Real)*R D ≤ 28000004*S28 D := by exact_mod_cast hn
  have hK : (R D : Real) ≤ (28000004/1000000 : Real)*S28 D := by linarith
  let t := fourthRoot D
  have hi := fourthRoot_identities D
  have ht : (1939/10 : Real) ≤ t := fourthRoot_ge_1939 D (by omega)
  have ht3 : (1939/10 : Real)^3 ≤ t^3 := pow_le_pow_left₀ (by norm_num) ht 3
  have hlo : (40257/100000 : Real)*t^3 ≤ (radius195 D : Real) := by
    unfold radius195
    exact Nat.le_ceil _
  have h1000 : (1000 : Real) ≤ radius195 D := by nlinarith only [hlo,ht3]
  have hceil : (radius195 D : Real) ≤ (402571/1000000 : Real)*t^3 :=
    radius_upper_195 D hD
  have hfloor : D ≤ 112*S28 D+111 := by unfold S28 R envelopeR; omega
  have hfloorR : (D : Real) ≤ 112*(S28 D : Real)+111 := by exact_mod_cast hfloor
  have hgap : (1/5 : Real) ≤ 15*t/112-64*(402571/1000000 : Real) := by
    linarith only [ht]
  have hm := mul_le_mul_of_nonneg_right hgap (pow_nonneg (show 0 ≤ t by linarith) 3)
  have he : t^4 = (D : Real) := hi.2.2
  have hrad : (64 : Real)*radius195 D ≤ 15*S28 D := by
    rw [← he] at hfloorR
    nlinarith only [hm,hceil,hfloorR,ht3]
  exact ⟨hs,hr,h25,hK,by exact_mod_cast h1000,by exact_mod_cast hrad⟩


theorem count_le_sharp_195 (D : Nat) (hD : 1426572900 ≤ D) :
    ellipsePaddedUpperCount D (radius195 D) (ellipseVerticalBound D (radius195 D)) ≤
      (513300/1000000 : Real)*(D : Real) := by
  let t := fourthRoot D
  let a : Real := 402571/1000000
  have hi := fourthRoot_identities D
  have ht : (1939/10 : Real) ≤ t := fourthRoot_ge_1939 D (by omega)
  have htpos : 0 < t := by linarith
  have ht2 : 0 < t^2 := pow_pos htpos 2
  have hu : (radius195 D : Real) ≤ a*t^3 := radius_upper_195 D hD
  have hru : (radius195 D : Real)^2 ≤ (a*t^3)^2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hu 2
  have hpi : Real.pi ≤ (3141593/1000000 : Real) := by
    have h := Real.pi_lt_d20
    linarith
  have hp := mul_le_mul_of_nonneg_right hpi (sq_nonneg (radius195 D : Real))
  have hpi2 := mul_le_mul_of_nonneg_left hru (by norm_num : (0 : Real) ≤ 3141593/1000000)
  have hy : (ellipseVerticalBound D (radius195 D) : Real) ≤
      (radius195 D : Real)/Real.sqrt D := by
    unfold ellipseVerticalBound
    exact Nat.floor_le (by positivity)
  have hsqrt : Real.sqrt D = t^2 := hi.2.1.symm
  rw [hsqrt] at hy
  have hy2 := (le_div_iff₀ ht2).mp hy
  have ht6 : t^4*t^2=t^6 := by ring
  have hd : (D : Real)=t^4 := hi.2.2.symm
  have hsmall1 : (1939/10 : Real)*t^5 ≤ t^6 := by
    have h := mul_le_mul_of_nonneg_right ht (pow_nonneg htpos.le 5)
    nlinarith only [h]
  have hsmall3 : (1939/10 : Real)^3*t^3 ≤ t^6 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : Real) ≤ 1939/10) ht 3
    have hm := mul_le_mul_of_nonneg_right h (pow_nonneg htpos.le 3)
    nlinarith only [hm]
  have hsmall4 : (1939/10 : Real)^4*t^2 ≤ t^6 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : Real) ≤ 1939/10) ht 4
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

theorem count_le_195 (D : Nat) (hD : 1426572900 ≤ D) :
    ellipsePaddedUpperCount D (radius195 D) (ellipseVerticalBound D (radius195 D)) ≤
      4*(D : Real) := by
  have h := count_le_sharp_195 D hD
  have hD0 : (0 : Real) ≤ D := by exact_mod_cast Nat.zero_le D
  linarith only [h,hD0]

theorem log_ratio_bounds_195 (D : Nat) (hD : 1426572900 ≤ D) :
    0 ≤ Real.log ((R D : Real)/radius195 D) ∧
    Real.log ((R D : Real)/radius195 D) ≤ Real.log D := by
  have hthin : 0 < radius195 D := by
    have h := (radius_guards_195 D hD).1
    omega
  have hr := (radius_guards_195 D hD).2
  have hp : (0 : Real) < radius195 D := by exact_mod_cast hthin
  have hRp : (0 : Real) < R D := by exact_mod_cast (lt_trans hthin hr)
  have hlr := (log_R_bounds_sharp_195 D (by omega)).2
  have hlp : 0 ≤ Real.log (radius195 D) :=
    Real.log_nonneg (by exact_mod_cast hthin)
  have hratio : (1 : Real) ≤ (R D : Real)/radius195 D := by
    apply (le_div_iff₀ hp).2
    simpa only [one_mul] using
      (show (radius195 D : Real) ≤ R D by exact_mod_cast hr.le)
  refine ⟨Real.log_nonneg hratio,?_⟩
  rw [Real.log_div hRp.ne' hp.ne']
  linarith

theorem count_log_error_195 (D : Nat) (hD : 1415264400 ≤ D) :
    Real.log (2*(4*(D : Real))*S28 D)/(R D : Real) ≤ 3/1000000 := by
  have hd := dimensions_195 D (by omega)
  have hr : (0 : Real) < R D := by
    exact_mod_cast (show 0 < R D by omega)
  have hs : (0 : Real) < S28 D := by
    exact_mod_cast (show 0 < S28 D by omega)
  have hdp : (0 : Real) < D := by exact_mod_cast (show 0 < D by omega)
  have hS : (S28 D : Real) ≤ D := by
    linarith [hd.2.2.2.2.2.1,hd.2.2.2.2.2.2]
  have harg : 2*(4*(D : Real))*S28 D ≤ 8*(D : Real)^2 := by
    nlinarith [mul_le_mul_of_nonneg_left hS hdp.le]
  have hl := Real.log_le_log
    (by positivity : 0 < 2*(4*(D : Real))*S28 D) harg
  rw [Real.log_mul (by norm_num : (8 : Real) ≠ 0)
    (pow_ne_zero _ hdp.ne'),Real.log_pow] at hl
  have h8 : Real.log (8 : Real) ≤ 3 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : Real) < 2)
    have he : (8 : Real)=2^3 := by norm_num
    rw [he,Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith
  have hlog := (div_le_iff₀ hr).mp (log_over_R_sharp_195 D (by omega))
  have hR : (100000000 : Real) ≤ R D := by exact_mod_cast hd.1
  apply (div_le_iff₀ hr).2
  norm_num only [Nat.cast_ofNat] at hl
  linarith only [hl,h8,hlog,hR]

theorem endpoint_error_195 (D : Nat) (hD : 1426572900 ≤ D) :
    2*((S28 D : Real)-1)/(R D : Real)^2*
      (radius195 D+Real.log ((R D : Real)/radius195 D)) ≤ 594/1000000 := by
  have hd := dimensions_195 D (by omega)
  have hr : (0 : Real) < R D := by exact_mod_cast (show 0 < R D by omega)
  have hs : (0 : Real) ≤ (S28 D : Real)-1 := by
    have h : (500000 : Real) ≤ S28 D := by exact_mod_cast hd.2.1
    linarith
  have hratio := log_ratio_bounds_195 D hD
  have hu := radius_upper_195 D hD
  have hcube := R_ge_48474_cubes_195 D (by omega)
  have hnonneg : 0 ≤ fourthRoot D^3 :=
    pow_nonneg (fourthRoot_identities D).1 3
  have hrad : (radius195 D : Real) ≤ (8307/1000000 : Real)*R D := by
    nlinarith only [hu,hcube,hnonneg]
  have hlog := (div_le_iff₀ hr).mp (log_over_R_sharp_195 D (by omega))
  have hc : 2*((S28 D : Real)-1) ≤ (2/28 : Real)*R D := by
    linarith [hd.2.2.2.2.2.2]
  have hpos : 0 ≤ (radius195 D : Real)+Real.log ((R D : Real)/radius195 D) :=
    add_nonneg (Nat.cast_nonneg _) hratio.1
  have hm := mul_le_mul_of_nonneg_right hc hpos
  have hsbound : (radius195 D : Real)+Real.log ((R D : Real)/radius195 D) ≤
      (8308/1000000 : Real)*R D := by linarith
  have he := mul_le_mul_of_nonneg_left hsbound hr.le
  have hdiv : 2*((S28 D : Real)-1)*
      (radius195 D+Real.log ((R D : Real)/radius195 D))/(R D : Real)^2 ≤
      594/1000000 := by
    apply (div_le_iff₀ (sq_pos_of_pos hr)).2
    nlinarith only [hm,he,sq_nonneg (R D : Real)]
  convert hdiv using 1
  ring

theorem normalized_upper_195 (D : Nat) (hD : 1426572900 ≤ D) :
    enderUpperB (R D) (S28 D) (S28 D) (radius195 D)
      (4*(D : Real))/comparisonScale (R D) (S28 D) ≤
      (89/112 : Real)*Real.log D-104722/100000 := by
  have hd := dimensions_195 D (by omega)
  have hRn : 0 < R D := by omega
  have hSn : 1 ≤ S28 D := by omega
  have hr : (0 : Real) < R D := by exact_mod_cast hRn
  have hs : (0 : Real) ≤ S28 D := Nat.cast_nonneg _
  rw [upperB_normalized _ _ _ _ hRn hSn (by have h := (radius_guards_195 D hD).1; omega)]
  have hfirst := count_log_error_195 D (by omega)
  have hend := endpoint_error_195 D hD
  have hu := Phase485.log_floor_from_195 D hD
  have hlogR := (log_R_bounds_sharp_195 D (by omega)).2
  have hlogrho := log_radius_upper_195 D hD
  have hx : (S28 D : Real)/R D ≤ 1/28 :=
    (div_le_iff₀ hr).2 (by linarith [hd.2.2.2.2.2.2])
  have hx0 : (0 : Real) ≤ (S28 D : Real)/R D := by positivity
  have ha : 0 ≤ 1-(S28 D : Real)/R D := by linarith
  have hrad := mul_le_mul_of_nonneg_left hlogrho ha
  have hcoef : (0 : Real) ≤ 2*((S28 D : Real)-1)/R D := by
    apply div_nonneg _ hr.le
    have h : (1 : Real) ≤ S28 D := by exact_mod_cast hSn
    linarith
  have hRlog := mul_le_mul_of_nonneg_left
    (sub_le_sub_right hlogR 1) hcoef
  have hdrop : 2*((S28 D : Real)-1)/R D*
      (Real.log D-13862/10000-1) ≤
      2*((S28 D : Real)/R D)*(Real.log D-23862/10000) := by
    have he : 2*((S28 D : Real)-1)/R D ≤
        2*((S28 D : Real)/R D) := by
      apply (div_le_iff₀ hr).2
      field_simp
    have hm := mul_le_mul_of_nonneg_right he
      (show 0 ≤ Real.log D-23862/10000 by linarith)
    convert hm using 1
    ring
  have hmain := mul_le_mul_of_nonneg_right hx
      /- Direct thin-radius logarithm, rather than a padded radius saving. -/
    (show 0 ≤ (5/4 : Real)*Real.log D-386252/100000 by linarith)
  nlinarith only [hfirst,hend,hrad,hRlog,hdrop,hmain]



open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

def table0 : List ℕ := [
  609135, 1386017, 1857699, 2227340, 2539890, 2814435, 3061216, 3286494, 3494430, 3687959, 3869243, 4039931, 4201314, 4354428, 4500116, 4639078, 4771901, 4899086, 5021060, 5138194, 5250813, 5359201, 5463611, 5564265, 5661364, 5755088, 5845600, 5933046, 6017561, 6099266, 6178272, 6254681, 6328589, 6400081, 6469238, 6536133, 6600836, 6663410, 6723915, 6782407, 6838936, 6893551, 6946297, 6997217, 7046349, 7093732, 7139400, 7183386, 7225721, 7266432, 7305548, 7343095, 7379095, 7413571, 7446545, 7478037, 7508065, 7536646, 7563798, 7589535, 7613871, 7636821, 7658397, 7678609, 7697470, 7714988, 7731173, 7746034, 7759577, 7771810, 7782740, 7792371, 7800708, 7807755, 7813516, 7817995, 7821192, 7823109, 7823748, 7823109, 7821192, 7817995, 7813516, 7807755, 7800708, 7792371, 7782740, 7771810, 7759577, 7746034, 7731173, 7714988, 7697470, 7678609, 7658397, 7636821, 7613871, 7589535, 7563798, 7536646, 7508065, 7478037, 7446545, 7413571, 7379095, 7343095, 7305548, 7266432, 7225721, 7183386, 7139400, 7093732, 7046349, 6997217, 6946297, 6893551, 6838936, 6782407, 6723915, 6663410, 6600836, 6536133, 6469238, 6400081, 6328589, 6254681, 6178272, 6099266, 6017561, 5933046, 5845600, 5755088, 5661364, 5564265, 5463611, 5359201, 5250813, 5138194, 5021060, 4899086, 4771901, 4639078, 4500116, 4354428, 4201314, 4039931, 3869243, 3687959, 3494430, 3286494, 3061216, 2814435, 2539890, 2227340, 1857699, 1386017, 609135]

def table1 : List ℕ := [
  1190785, 1722779, 2120841, 2451116, 2738242, 2994656, 3227688, 3442088, 3641149, 3827266, 4002245, 4167489, 4324114, 4473026, 4614972, 4750575, 4880365, 5004794, 5124253, 5239081, 5349576, 5456003, 5558594, 5657558, 5753083, 5845337, 5934473, 6020628, 6103930, 6184494, 6262425, 6337820, 6410769, 6481355, 6549654, 6615736, 6679668, 6741510, 6801321, 6859152, 6915053, 6969072, 7021251, 7071631, 7120250, 7167145, 7212348, 7255892, 7297805, 7338117, 7376853, 7414038, 7449695, 7483847, 7516513, 7547712, 7577464, 7605785, 7632690, 7658196, 7682315, 7705061, 7726446, 7746481, 7765176, 7782542, 7798587, 7813320, 7826747, 7838875, 7849711, 7859260, 7867526, 7874513, 7880226, 7884666, 7887836, 7889738, 7890372, 7889738, 7887836, 7884666, 7880226, 7874513, 7867526, 7859260, 7849711, 7838875, 7826747, 7813320, 7798587, 7782542, 7765176, 7746481, 7726446, 7705061, 7682315, 7658196, 7632690, 7605785, 7577464, 7547712, 7516513, 7483847, 7449695, 7414038, 7376853, 7338117, 7297805, 7255892, 7212348, 7167145, 7120250, 7071631, 7021251, 6969072, 6915053, 6859152, 6801321, 6741510, 6679668, 6615736, 6549654, 6481355, 6410769, 6337820, 6262425, 6184494, 6103930, 6020628, 5934473, 5845337, 5753083, 5657558, 5558594, 5456003, 5349576, 5239081, 5124253, 5004794, 4880365, 4750575, 4614972, 4473026, 4324114, 4167489, 4002245, 3827266, 3641149, 3442088, 3227688, 2994656, 2738242, 2451116, 2120841, 1722779, 1190785]

def width (v i : ℕ) : ℕ :=
  if v = 37770 then table0[i]?.getD 0 else table1[i]?.getD 0

theorem endpoints : (∑ i ∈ range 157, width 37770 i) = 961722618 ∧
    (∑ i ∈ range 157, width 38416 i) = 977592358 := by decide +kernel

theorem pointCheck : ∀ i ∈ range 157,
    ((width 37770 i : ℤ)^2 + 10000000000*((i : ℤ)-78)^2 ≤ 40257^2*37770) ∧
    ((width 38416 i : ℤ)^2 + 10000000000*((i : ℤ)-78)^2 ≤ 40257^2*38416) := by
  decide +kernel

def chord (v : ℝ) (i : ℕ) : ℝ :=
  ((38416-v)*width 37770 i+(v-37770)*width 38416 i)/64600000

theorem chord_bound (v : ℝ) (hl : 37770 ≤ v) (hu : v ≤ 38416)
    (i : ℕ) (hi : i ∈ range 157) :
    (chord v i)^2 + ((i : ℝ)-78)^2 ≤ (40257/100000 : ℝ)^2*v := by
  obtain ⟨ha,hb⟩ := pointCheck i hi
  have ha' := (Int.cast_le (R := ℝ)).mpr ha
  have hb' := (Int.cast_le (R := ℝ)).mpr hb
  push_cast at ha' hb'
  have h1 := mul_le_mul_of_nonneg_left ha' (sub_nonneg.mpr hu)
  have h2 := mul_le_mul_of_nonneg_left hb' (sub_nonneg.mpr hl)
  have h3 := mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl))
    (sq_nonneg ((width 37770 i : ℝ)-width 38416 i))
  unfold chord
  ring_nf at h1 h2 h3 ⊢
  linarith only [h1,h2,h3]

theorem chord_total (v : ℝ) (hl : 37770 ≤ v) (hu : v ≤ 38416) :
    (508929/1000000 : ℝ)*v^2 ≤ ∑ i ∈ range 157, (2*(v*chord v i)-1) := by
  have ha : (∑ i ∈ range 157, (width 37770 i : ℝ)) = 961722618 := by
    exact_mod_cast endpoints.1
  have hb : (∑ i ∈ range 157, (width 38416 i : ℝ)) = 977592358 := by
    exact_mod_cast endpoints.2
  simp only [chord, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
    ← Finset.mul_sum, ← Finset.sum_div, sum_add_distrib, ha, hb]
  push_cast
  nlinarith only [hl,hu,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]

def strip (v : ℝ) (i : ℕ) : Finset (ℤ × ℤ) :=
  let m : ℤ := ⌊v*chord v i⌋
  Icc (-m) m ×ˢ {((i : ℤ)-78)}

theorem strip_card (v : ℝ) (i : ℕ) :
    2*(v*chord v i)-1 ≤ ((strip v i).card : ℝ) := by
  simp only [strip, card_product, card_singleton, mul_one, Int.card_Icc]
  have h := Int.lt_floor_add_one (v*chord v i)
  have h' : ⌊v*chord v i⌋ + 1 - -⌊v*chord v i⌋ ≤ ((⌊v*chord v i⌋ + 1 - -⌊v*chord v i⌋).toNat : ℤ) := by omega
  have hh := (Int.cast_le (R := ℝ)).mpr h'
  push_cast at hh
  linarith

theorem count_lower_195 (D : Nat) (hD : 1426572900 ≤ D) (hmax : D < 196^4) :
    (508929/1000000 : Real)*(D : Real) ≤ ((ellipsePairs D (radius195 D)).card : Real) := by
  let t := fourthRoot D
  let v := t^2
  have ht : (1939/10 : Real) ≤ t := fourthRoot_ge_1939 D (by omega)
  have hd : v^2 = (D : ℝ) := by
    change (fourthRoot D ^ 2)^2 = _
    rw [← pow_mul]
    exact (fourthRoot_identities D).2.2
  have hl : 37770 ≤ v := by
    have hh : (1426572900 : ℝ) ≤ D := by exact_mod_cast hD
    have hv : 0 ≤ v := sq_nonneg t
    by_contra! h
    have hp := mul_pos (sub_pos.mpr h) (show 0 < 37770 + v by linarith)
    nlinarith only [hh,hd,hp]
  have hu : v ≤ 38416 := by
    have hh : (D : ℝ) < 1475789056 := by exact_mod_cast (show D < 1475789056 by omega)
    nlinarith
  have hr : (40257/100000 : ℝ)*t^3 ≤ radius195 D := by
    unfold radius195
    change (40257/100000 : ℝ)*fourthRoot D^3 ≤ _
    exact Nat.le_ceil ((40257/100000 : ℝ)*fourthRoot D^3)
  have hr2 := pow_le_pow_left₀ (show 0 ≤ (40257/100000 : ℝ)*t^3 by
    have : 0 ≤ t := by linarith
    positivity) hr 2
  have hsub : (range 157).biUnion (strip v) ⊆ ellipsePairs D (radius195 D) := by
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
    have hrv : (40257/100000 : ℝ)^2*v^3 ≤ (radius195 D : ℝ)^2 := by
      unfold v
      ring_nf at hr2 ⊢
      exact hr2
    ring_nf at hx2 hc hrv ⊢
    linarith only [hx2,hc,hrv]
  have hdis : Set.PairwiseDisjoint (↑(range 157) : Set ℕ) (strip v) := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro z hz hw
    simp only [strip,mem_product,mem_singleton] at hz hw
    omega
  have hh := card_le_card hsub
  rw [card_biUnion hdis] at hh
  calc
    _ = (508929/1000000 : ℝ)*v^2 := by rw [hd]
    _ ≤ ∑ i ∈ range 157, (2*(v*chord v i)-1) := chord_total v hl hu
    _ ≤ ∑ i ∈ range 157, ((strip v i).card : ℝ) := sum_le_sum (fun i _ => strip_card v i)
    _ ≤ _ := by exact_mod_cast hh

/-- Both genuine source-count obligations, with a stricter lower than
the interpolation theorem requires. The padded upper remains sufficient. -/
theorem count_capacity_195 (D : Nat) (hD : 1426572900 ≤ D) (hmax : D < 196^4) :
    2*R D+S28 D < (ellipsePairs D (radius195 D)).card ∧
    2*(ellipsePairs D (radius195 D)).card ≤ 115*S28 D := by
  let C := (ellipsePairs D (radius195 D)).card
  have hD0 : 0 < D := by omega
  have hDp : (0 : Real) < D := by exact_mod_cast hD0
  have hlo := count_lower_195 D hD hmax
  have hupper := (ellipsePairs_card_le_padded_upper_count D D (radius195 D)
    (ellipseVerticalBound D (radius195 D)) hD0 le_rfl le_rfl).trans
      (count_le_sharp_195 D hD)
  have hrnat : 4*R D ≤ D := by unfold R envelopeR; omega
  have hsnat : 28*S28 D ≤ R D := by unfold S28; omega
  have hr : (4 : Real)*(R D : Real) ≤ D := by exact_mod_cast hrnat
  have hs : (28 : Real)*(S28 D : Real) ≤ R D := by exact_mod_cast hsnat
  have hfloor : D ≤ 112*S28 D+111 := by unfold S28 R envelopeR; omega
  have hf : (D : Real) ≤ 112*(S28 D : Real)+111 := by exact_mod_cast hfloor
  have hS0 := (stronger_dimensions_195 D (by omega)).1
  have hS : (12636289 : Real) ≤ S28 D := by exact_mod_cast hS0
  have hlt : (2 : Real)*(R D : Real)+(S28 D : Real) < (C : Real) := by
    dsimp [C]
    linarith only [hlo,hr,hs,hDp]
  have hle : 2*(C : Real) ≤ 115*(S28 D : Real) := by
    dsimp [C]
    linarith only [hupper,hf,hS]
  exact ⟨by exact_mod_cast hlt,by exact_mod_cast hle⟩

/-- The actual aspect-28 integer trace Gram is positive on the wider
geometry domain, with no class-number-one assumption. -/
theorem gram_pos_195 (D : Nat) (hD : 1426572900 ≤ D) (hmax : D < 196^4) :
    0 < (integerRectangularTraceGram
      (ellipsePairs D (radius195 D)) D (S28 D) (R D) (S28 D)).det := by
  have hc := (count_capacity_195 D hD hmax).1
  exact ellipseIntegerTraceGram_det_pos_of_count
    D (radius195 D) (S28 D) (R D) (S28 D)
    (by omega)
    (by change 1 ≤ D/4; omega)
    (by change 1 ≤ D/4/28; omega)
    le_rfl
    (by omega)



end
end TenthDiscriminant.Phase485

#print axioms TenthDiscriminant.Phase485.stronger_dimensions_195
#print axioms TenthDiscriminant.Phase485.count_lower_195
#print axioms TenthDiscriminant.Phase485.count_capacity_195
#print axioms TenthDiscriminant.Phase485.gram_pos_195
#print axioms TenthDiscriminant.Phase485.normalized_upper_195
#audit_namespace TenthDiscriminant.Phase485
