import TenthDiscriminant.Phase458OutwardCells
import TenthDiscriminant.Phase456Domain200

/-! Phase485: uniform domain transport for the selected aspect-28 chart.
The lower count interpolates 157 explicit strips on the interval below 196^4. No global class-number theorem. -/
namespace TenthDiscriminant.Phase485
open FirstCertificate FirstCertificate.Tuned Phase408 RadialCutoff
open scoped BigOperators Classical
set_option autoImplicit false
noncomputable section

theorem log_radius195_factor :
    Real.log (402601/1000000 : Real) ≤ -90980/100000 := by
  have hc : checkPositiveLogBounds 8 (1000000/402601) 1
      (90980/100000) (90982/100000) = true := by
    norm_num [checkPositiveLogBounds, binaryLogLowerRat,
      binaryLogUpperRat, oddLogPrefixRat, oddLogRemainderRat, Finset.sum_range_succ]
  have h := checkPositiveLogBounds_sound 8 (1000000/402601) 1
      (90980/100000) (90982/100000) hc
  push_cast at h
  have he : (402601/1000000 : Real) = (1000000/402601 : Real)⁻¹ := by norm_num
  rw [he, Real.log_inv]
  linarith [h.1]

theorem log_floor_from_195 (D : Nat) (hD : (195 : Nat)^4 ≤ D) :
    (210919/10000 : Real) ≤ Real.log (D : Real) := by
  have hc : checkPositiveLogBounds 8 (1445900625 : Rat) 30
      (210919/10000) (210921/10000) = true := by
    norm_num [checkPositiveLogBounds,binaryLogLowerRat,binaryLogUpperRat,
      oddLogPrefixRat,oddLogRemainderRat,Finset.sum_range_succ]
  have h := checkPositiveLogBounds_sound 8 (1445900625 : Rat) 30
    (210919/10000) (210921/10000) hc
  norm_num at h
  have hn : (1445900625 : Nat) ≤ D := by omega
  have hR : (1445900625 : Real) ≤ D := by exact_mod_cast hn
  have hh := h.1.trans (Real.log_le_log (by norm_num) hR)
  linarith only [hh]


/-- New row inventory, not Tuned.S (which uses aspect 25). -/
def S28 (D : Nat) : Nat := R D/28

/-- The selected radius is shared by both source envelopes. -/
def radius195 (D : Nat) : Nat := ⌈(40260/100000 : Real)*fourthRoot D^3⌉₊

theorem dimensions_195 (D : Nat) (hD : (195 : Nat)^4 ≤ D) :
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


theorem log_R_bounds_sharp_195 (D : Nat) (hD : (195 : Nat)^4 ≤ D) :
    Real.log D-13863/10000 ≤ Real.log (R D) ∧
    Real.log (R D) ≤ Real.log D-13862/10000 := by
  have hd := dimensions_195 D hD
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

theorem fourthRoot_ge_195 (D : Nat) (hD : (195 : Nat)^4 ≤ D) :
    (195 : Real) ≤ fourthRoot D := by
  unfold fourthRoot
  apply Real.le_sqrt_of_sq_le
  apply Real.le_sqrt_of_sq_le
  exact_mod_cast (show (195 : Nat)^2^2 ≤ D by omega)

theorem radius_upper_195 (D : Nat) (hD : (195 : Nat)^4 ≤ D) :
    (radius195 D : Real) ≤ (402601/1000000 : Real)*fourthRoot D^3 := by
  have ht := fourthRoot_ge_195 D hD
  have hc : (195 : Real)^3 ≤ fourthRoot D^3 :=
    pow_le_pow_left₀ (by norm_num) ht 3
  have hceil : (radius195 D : Real) < (40260/100000 : Real)*fourthRoot D^3+1 := by
    unfold radius195
    exact Nat.ceil_lt_add_one (by positivity)
  nlinarith only [hc,hceil]

theorem R_ge_48749_cubes_195 (D : Nat) (hD : (195 : Nat)^4 ≤ D) :
    (48749/1000 : Real)*fourthRoot D^3 ≤ R D := by
  have hi := fourthRoot_identities D
  have ht := fourthRoot_ge_195 D hD
  have hc : (195 : Real)^3 ≤ fourthRoot D^3 :=
    pow_le_pow_left₀ (by norm_num) ht 3
  have hgap : (4/1000 : Real) ≤ fourthRoot D-4*(48749/1000 : Real) := by linarith
  have hm := mul_le_mul_of_nonneg_right hgap (pow_nonneg hi.1 3)
  have hfloor : D ≤ 4*R D+3 := by unfold R envelopeR; omega
  have hf : (D : Real) ≤ 4*(R D : Real)+3 := by exact_mod_cast hfloor
  rw [← hi.2.2] at hf
  nlinarith only [hf,hm,hc]

theorem radius_guards_195 (D : Nat) (hD : (195 : Nat)^4 ≤ D) :
    10 ≤ radius195 D ∧ radius195 D < R D := by
  have ht := fourthRoot_ge_195 D hD
  have hc : (195 : Real)^3 ≤ fourthRoot D^3 :=
    pow_le_pow_left₀ (by norm_num) ht 3
  have hlo : (40260/100000 : Real)*fourthRoot D^3 ≤ (radius195 D : Real) := by
    unfold radius195
    exact Nat.le_ceil _
  have hu := radius_upper_195 D hD
  have hR := R_ge_48749_cubes_195 D hD
  have h10 : (10 : Real) ≤ radius195 D := by nlinarith only [hlo,hc]
  have hlt : (radius195 D : Real) < R D := by nlinarith only [hu,hR,hc]
  exact ⟨by exact_mod_cast h10, by exact_mod_cast hlt⟩

theorem log_radius_upper_195 (D : Nat) (hD : (195 : Nat)^4 ≤ D) :
    Real.log (radius195 D) ≤ (3/4 : Real)*Real.log D-90980/100000 := by
  have hi := fourthRoot_identities D
  have ht := fourthRoot_ge_195 D hD
  have htpos : 0 < fourthRoot D := by linarith
  have hthin : (0 : Real) < radius195 D := by
    exact_mod_cast (show 0 < radius195 D by
      have h := (radius_guards_195 D hD).1
      omega)
  have h := Real.log_le_log hthin (radius_upper_195 D hD)
  rw [Real.log_mul (by norm_num : (402601/1000000 : Real) ≠ 0)
      (pow_ne_zero _ htpos.ne'),Real.log_pow] at h
  have hroot : 4*Real.log (fourthRoot D) = Real.log D := by
    have hh := congrArg Real.log hi.2.2
    rw [Real.log_pow] at hh
    simpa only [Nat.cast_ofNat] using hh
  norm_num only [Nat.cast_ofNat] at h
  linarith [log_radius195_factor]

theorem log_over_R_sharp_195 (D : Nat) (hD : (195 : Nat)^4 ≤ D) :
    Real.log D/(R D : Real) ≤ 1/1000000 := by
  have hi := fourthRoot_identities D
  have ht := fourthRoot_ge_195 D hD
  have htpos : 0 < fourthRoot D := by linarith
  have hR := R_ge_48749_cubes_195 D hD
  have hRp : (0 : Real) < R D := by
    have hd := dimensions_195 D hD
    exact_mod_cast (show 0 < R D by omega)
  have h2 : (195 : Real)^2 ≤ fourthRoot D^2 :=
    pow_le_pow_left₀ (by norm_num) ht 2
  have hsq : (4/3 : Real) ≤ (48749/1000000000 : Real)*fourthRoot D^2 := by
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



theorem stronger_dimensions_195 (D : Nat) (hD : (195 : Nat)^4 ≤ D) :
    12909827 ≤ S28 D ∧ 361475156 ≤ R D ∧
    28*S28 D ≤ R D ∧ (R D : Real) ≤ (28000004/1000000 : Real)*S28 D ∧
    1000 ≤ radius195 D ∧ 64*radius195 D ≤ 15*S28 D := by
  have hs : 12909827 ≤ S28 D := by unfold S28 R envelopeR; omega
  have hr : 361475156 ≤ R D := by unfold R envelopeR; omega
  have h25 : 28*S28 D ≤ R D := by unfold S28; omega
  have hf : R D ≤ 28*S28 D+27 := by unfold S28; omega
  have hn : 1000000*R D ≤ 28000004*S28 D := by omega
  have hnr : (1000000 : Real)*R D ≤ 28000004*S28 D := by exact_mod_cast hn
  have hK : (R D : Real) ≤ (28000004/1000000 : Real)*S28 D := by linarith
  let t := fourthRoot D
  have hi := fourthRoot_identities D
  have ht : (195 : Real) ≤ t := fourthRoot_ge_195 D hD
  have ht3 : (195 : Real)^3 ≤ t^3 := pow_le_pow_left₀ (by norm_num) ht 3
  have hlo : (40260/100000 : Real)*t^3 ≤ (radius195 D : Real) := by
    unfold radius195
    exact Nat.le_ceil _
  have h1000 : (1000 : Real) ≤ radius195 D := by nlinarith only [hlo,ht3]
  have hceil : (radius195 D : Real) ≤ (402601/1000000 : Real)*t^3 :=
    radius_upper_195 D hD
  have hfloor : D ≤ 112*S28 D+111 := by unfold S28 R envelopeR; omega
  have hfloorR : (D : Real) ≤ 112*(S28 D : Real)+111 := by exact_mod_cast hfloor
  have hgap : (1/3 : Real) ≤ 15*t/112-64*(402601/1000000 : Real) := by
    linarith only [ht]
  have hm := mul_le_mul_of_nonneg_right hgap (pow_nonneg (show 0 ≤ t by linarith) 3)
  have he : t^4 = (D : Real) := hi.2.2
  have hrad : (64 : Real)*radius195 D ≤ 15*S28 D := by
    rw [← he] at hfloorR
    nlinarith only [hm,hceil,hfloorR,ht3]
  exact ⟨hs,hr,h25,hK,by exact_mod_cast h1000,by exact_mod_cast hrad⟩


theorem count_le_sharp_195 (D : Nat) (hD : (195 : Nat)^4 ≤ D) :
    ellipsePaddedUpperCount D (radius195 D) (ellipseVerticalBound D (radius195 D)) ≤
      (517304/1000000 : Real)*(D : Real) := by
  let t := fourthRoot D
  let a : Real := 402601/1000000
  have hi := fourthRoot_identities D
  have ht : (195 : Real) ≤ t := fourthRoot_ge_195 D hD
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
  have hsmall1 : 195*t^5 ≤ t^6 := by
    have h := mul_le_mul_of_nonneg_right ht (pow_nonneg htpos.le 5)
    nlinarith only [h]
  have hsmall3 : (195 : Real)^3*t^3 ≤ t^6 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : Real) ≤ 195) ht 3
    have hm := mul_le_mul_of_nonneg_right h (pow_nonneg htpos.le 3)
    nlinarith only [hm]
  have hsmall4 : (195 : Real)^4*t^2 ≤ t^6 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : Real) ≤ 195) ht 4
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

theorem count_le_195 (D : Nat) (hD : (195 : Nat)^4 ≤ D) :
    ellipsePaddedUpperCount D (radius195 D) (ellipseVerticalBound D (radius195 D)) ≤
      4*(D : Real) := by
  have h := count_le_sharp_195 D hD
  have hD0 : (0 : Real) ≤ D := by exact_mod_cast Nat.zero_le D
  linarith only [h,hD0]

theorem log_ratio_bounds_195 (D : Nat) (hD : (195 : Nat)^4 ≤ D) :
    0 ≤ Real.log ((R D : Real)/radius195 D) ∧
    Real.log ((R D : Real)/radius195 D) ≤ Real.log D := by
  have hthin : 0 < radius195 D := by
    have h := (radius_guards_195 D hD).1
    omega
  have hr := (radius_guards_195 D hD).2
  have hp : (0 : Real) < radius195 D := by exact_mod_cast hthin
  have hRp : (0 : Real) < R D := by exact_mod_cast (lt_trans hthin hr)
  have hlr := (log_R_bounds_sharp_195 D hD).2
  have hlp : 0 ≤ Real.log (radius195 D) :=
    Real.log_nonneg (by exact_mod_cast hthin)
  have hratio : (1 : Real) ≤ (R D : Real)/radius195 D := by
    apply (le_div_iff₀ hp).2
    simpa only [one_mul] using
      (show (radius195 D : Real) ≤ R D by exact_mod_cast hr.le)
  refine ⟨Real.log_nonneg hratio,?_⟩
  rw [Real.log_div hRp.ne' hp.ne']
  linarith

theorem count_log_error_195 (D : Nat) (hD : (195 : Nat)^4 ≤ D) :
    Real.log (2*(4*(D : Real))*S28 D)/(R D : Real) ≤ 3/1000000 := by
  have hd := dimensions_195 D hD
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
  have hlog := (div_le_iff₀ hr).mp (log_over_R_sharp_195 D hD)
  have hR : (100000000 : Real) ≤ R D := by exact_mod_cast hd.1
  apply (div_le_iff₀ hr).2
  norm_num only [Nat.cast_ofNat] at hl
  linarith only [hl,h8,hlog,hR]

theorem endpoint_error_195 (D : Nat) (hD : (195 : Nat)^4 ≤ D) :
    2*((S28 D : Real)-1)/(R D : Real)^2*
      (radius195 D+Real.log ((R D : Real)/radius195 D)) ≤ 591/1000000 := by
  have hd := dimensions_195 D hD
  have hr : (0 : Real) < R D := by exact_mod_cast (show 0 < R D by omega)
  have hs : (0 : Real) ≤ (S28 D : Real)-1 := by
    have h : (500000 : Real) ≤ S28 D := by exact_mod_cast hd.2.1
    linarith
  have hratio := log_ratio_bounds_195 D hD
  have hu := radius_upper_195 D hD
  have hcube := R_ge_48749_cubes_195 D hD
  have hnonneg : 0 ≤ fourthRoot D^3 :=
    pow_nonneg (fourthRoot_identities D).1 3
  have hrad : (radius195 D : Real) ≤ (8259/1000000 : Real)*R D := by
    nlinarith only [hu,hcube,hnonneg]
  have hlog := (div_le_iff₀ hr).mp (log_over_R_sharp_195 D hD)
  have hc : 2*((S28 D : Real)-1) ≤ (2/28 : Real)*R D := by
    linarith [hd.2.2.2.2.2.2]
  have hpos : 0 ≤ (radius195 D : Real)+Real.log ((R D : Real)/radius195 D) :=
    add_nonneg (Nat.cast_nonneg _) hratio.1
  have hm := mul_le_mul_of_nonneg_right hc hpos
  have hsbound : (radius195 D : Real)+Real.log ((R D : Real)/radius195 D) ≤
      (8260/1000000 : Real)*R D := by linarith
  have he := mul_le_mul_of_nonneg_left hsbound hr.le
  have hdiv : 2*((S28 D : Real)-1)*
      (radius195 D+Real.log ((R D : Real)/radius195 D))/(R D : Real)^2 ≤
      591/1000000 := by
    apply (div_le_iff₀ (sq_pos_of_pos hr)).2
    nlinarith only [hm,he,sq_nonneg (R D : Real)]
  convert hdiv using 1
  ring

theorem normalized_upper_195 (D : Nat) (hD : (195 : Nat)^4 ≤ D) :
    enderUpperB (R D) (S28 D) (S28 D) (radius195 D)
      (4*(D : Real))/comparisonScale (R D) (S28 D) ≤
      (89/112 : Real)*Real.log D-10471/10000 := by
  have hd := dimensions_195 D hD
  have hRn : 0 < R D := by omega
  have hSn : 1 ≤ S28 D := by omega
  have hr : (0 : Real) < R D := by exact_mod_cast hRn
  have hs : (0 : Real) ≤ S28 D := Nat.cast_nonneg _
  rw [upperB_normalized _ _ _ _ hRn hSn (by have h := (radius_guards_195 D hD).1; omega)]
  have hfirst := count_log_error_195 D hD
  have hend := endpoint_error_195 D hD
  have hu := Phase485.log_floor_from_195 D hD
  have hlogR := (log_R_bounds_sharp_195 D hD).2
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
    (show 0 ≤ (5/4 : Real)*Real.log D-386260/100000 by linarith)
  nlinarith only [hfirst,hend,hrad,hRlog,hdrop,hmain]



open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

def table0 : List ℕ := [
  89078, 153084, 196811, 232023, 262173, 288851, 312945, 335014, 355436, 374479, 392345, 409188, 425129, 440266, 454681, 468438, 481596, 494201, 506295, 517913, 529088, 539847, 550213, 560209, 569855, 579167, 588162, 596854, 605256, 613379, 621236, 628836, 636187, 643300, 650180, 656837, 663275, 669503, 675525, 681347, 686975, 692412, 697663, 702733, 707626, 712344, 716892, 721273, 725489, 729544, 733440, 737180, 740766, 744200, 747485, 750623, 753614, 756462, 759167, 761731, 764156, 766443, 768592, 770606, 772486, 774231, 775844, 777325, 778675, 779894, 780983, 781943, 782773, 783476, 784050, 784496, 784815, 785006, 785070, 785006, 784815, 784496, 784050, 783476, 782773, 781943, 780983, 779894, 778675, 777325, 775844, 774231, 772486, 770606, 768592, 766443, 764156, 761731, 759167, 756462, 753614, 750623, 747485, 744200, 740766, 737180, 733440, 729544, 725489, 721273, 716892, 712344, 707626, 702733, 697663, 692412, 686975, 681347, 675525, 669503, 663275, 656837, 650180, 643300, 636187, 628836, 621236, 613379, 605256, 596854, 588162, 579167, 569855, 560209, 550213, 539847, 529088, 517913, 506295, 494201, 481596, 468438, 454681, 440266, 425129, 409188, 392345, 374479, 355436, 335014, 312945, 288851, 262173, 232023, 196811, 153084, 89078]

def table1 : List ℕ := [
  119467, 172547, 212302, 245300, 273993, 299620, 322912, 344343, 364242, 382847, 400340, 416860, 432518, 447406, 461597, 475155, 488131, 500572, 512515, 523996, 535044, 545685, 555942, 565837, 575388, 584613, 593525, 602139, 610469, 618524, 626316, 633855, 641149, 648207, 655036, 661643, 668036, 674219, 680200, 685982, 691572, 696973, 702191, 707228, 712090, 716779, 721299, 725653, 729844, 733874, 737748, 741466, 745031, 748446, 751713, 754832, 757807, 760639, 763329, 765880, 768291, 770566, 772704, 774708, 776577, 778313, 779918, 781391, 782733, 783946, 785030, 785985, 786811, 787510, 788081, 788525, 788842, 789032, 789096, 789032, 788842, 788525, 788081, 787510, 786811, 785985, 785030, 783946, 782733, 781391, 779918, 778313, 776577, 774708, 772704, 770566, 768291, 765880, 763329, 760639, 757807, 754832, 751713, 748446, 745031, 741466, 737748, 733874, 729844, 725653, 721299, 716779, 712090, 707228, 702191, 696973, 691572, 685982, 680200, 674219, 668036, 661643, 655036, 648207, 641149, 633855, 626316, 618524, 610469, 602139, 593525, 584613, 575388, 565837, 555942, 545685, 535044, 523996, 512515, 500572, 488131, 475155, 461597, 447406, 432518, 416860, 400340, 382847, 364242, 344343, 322912, 299620, 273993, 245300, 212302, 172547, 119467]

def width (v i : ℕ) : ℕ :=
  if v = 38025 then table0[i]?.getD 0 else table1[i]?.getD 0

theorem endpoints : (∑ i ∈ range 157, width 38025 i) = 96828300 ∧
    (∑ i ∈ range 157, width 38416 i) = 97772754 := by decide +kernel

theorem pointCheck : ∀ i ∈ range 157,
    ((width 38025 i : ℤ)^2 + 100000000*((i : ℤ)-78)^2 ≤ 4026^2*38025) ∧
    ((width 38416 i : ℤ)^2 + 100000000*((i : ℤ)-78)^2 ≤ 4026^2*38416) := by
  decide +kernel

def chord (v : ℝ) (i : ℕ) : ℝ :=
  ((38416-v)*width 38025 i+(v-38025)*width 38416 i)/3910000

theorem chord_bound (v : ℝ) (hl : 38025 ≤ v) (hu : v ≤ 38416)
    (i : ℕ) (hi : i ∈ range 157) :
    (chord v i)^2 + ((i : ℝ)-78)^2 ≤ (4026/10000 : ℝ)^2*v := by
  obtain ⟨ha,hb⟩ := pointCheck i hi
  have ha' := (Int.cast_le (R := ℝ)).mpr ha
  have hb' := (Int.cast_le (R := ℝ)).mpr hb
  push_cast at ha' hb'
  have h1 := mul_le_mul_of_nonneg_left ha' (sub_nonneg.mpr hu)
  have h2 := mul_le_mul_of_nonneg_left hb' (sub_nonneg.mpr hl)
  have h3 := mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl))
    (sq_nonneg ((width 38025 i : ℝ)-width 38416 i))
  unfold chord
  ring_nf at h1 h2 h3 ⊢
  linarith only [h1,h2,h3]

theorem chord_total (v : ℝ) (hl : 38025 ≤ v) (hu : v ≤ 38416) :
    (508929/1000000 : ℝ)*v^2 ≤ ∑ i ∈ range 157, (2*(v*chord v i)-1) := by
  have ha : (∑ i ∈ range 157, (width 38025 i : ℝ)) = 96828300 := by
    exact_mod_cast endpoints.1
  have hb : (∑ i ∈ range 157, (width 38416 i : ℝ)) = 97772754 := by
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

theorem count_lower_195 (D : Nat) (hD : (195 : Nat)^4 ≤ D) (hmax : D < 196^4) :
    (508929/1000000 : Real)*(D : Real) ≤ ((ellipsePairs D (radius195 D)).card : Real) := by
  let t := fourthRoot D
  let v := t^2
  have ht : 195 ≤ t := fourthRoot_ge_195 D hD
  have hl : 38025 ≤ v := by unfold v; nlinarith
  have hd : v^2 = (D : ℝ) := by
    change (fourthRoot D ^ 2)^2 = _
    rw [← pow_mul]
    exact (fourthRoot_identities D).2.2
  have hu : v ≤ 38416 := by
    have hh : (D : ℝ) < 1475789056 := by exact_mod_cast (show D < 1475789056 by omega)
    nlinarith
  have hr : (4026/10000 : ℝ)*t^3 ≤ radius195 D := by
    unfold radius195
    change (4026/10000 : ℝ)*fourthRoot D^3 ≤ _
    convert Nat.le_ceil ((40260/100000 : ℝ)*fourthRoot D^3) using 1 <;> ring
  have hr2 := pow_le_pow_left₀ (show 0 ≤ (4026/10000 : ℝ)*t^3 by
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
    have hrv : (4026/10000 : ℝ)^2*v^3 ≤ (radius195 D : ℝ)^2 := by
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
theorem count_capacity_195 (D : Nat) (hD : (195 : Nat)^4 ≤ D) (hmax : D < 196^4) :
    2*R D+S28 D < (ellipsePairs D (radius195 D)).card ∧
    (ellipsePairs D (radius195 D)).card ≤ 58*S28 D := by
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
  have hS0 := (stronger_dimensions_195 D hD).1
  have hS : (12909827 : Real) ≤ S28 D := by exact_mod_cast hS0
  have hlt : (2 : Real)*(R D : Real)+(S28 D : Real) < (C : Real) := by
    dsimp [C]
    linarith only [hlo,hr,hs,hDp]
  have hle : (C : Real) ≤ 58*(S28 D : Real) := by
    dsimp [C]
    linarith only [hupper,hf,hS]
  exact ⟨by exact_mod_cast hlt,by exact_mod_cast hle⟩

/-- The actual aspect-28 integer trace Gram is positive on the wider
geometry domain, with no class-number-one assumption. -/
theorem gram_pos_195 (D : Nat) (hD : (195 : Nat)^4 ≤ D) (hmax : D < 196^4) :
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
