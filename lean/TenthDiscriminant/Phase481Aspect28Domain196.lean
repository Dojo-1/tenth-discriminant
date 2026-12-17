import TenthDiscriminant.Phase458OutwardCells
import TenthDiscriminant.Phase456Domain200

/-! Phase481: uniform domain transport for the selected aspect-28 chart.
The new row count and radius are explicitly named. The outward-cell
lower count remains a dependency gate. No global class-number theorem. -/
namespace TenthDiscriminant.Phase481
open FirstCertificate FirstCertificate.Tuned Phase408 RadialCutoff
open scoped BigOperators Classical
set_option autoImplicit false
noncomputable section

theorem log_radius196_factor :
    Real.log (404121/1000000 : Real) ≤ -90604/100000 := by
  have hc : checkPositiveLogBounds 8 (1000000/404121) 1
      (90604/100000) (90605/100000) = true := by
    norm_num [checkPositiveLogBounds, binaryLogLowerRat,
      binaryLogUpperRat, oddLogPrefixRat, oddLogRemainderRat, Finset.sum_range_succ]
  have h := checkPositiveLogBounds_sound 8 (1000000/404121) 1
      (90604/100000) (90605/100000) hc
  push_cast at h
  have he : (404121/1000000 : Real) = (1000000/404121 : Real)⁻¹ := by norm_num
  rw [he, Real.log_inv]
  linarith [h.1]

theorem log_floor_from_196 (D : Nat) (hD : (196 : Nat)^4 ≤ D) :
    (21112/1000 : Real) ≤ Real.log (D : Real) := by
  have hc : checkPositiveLogBounds 8 (1475789056 : Rat) 30
      (21112/1000) (21113/1000) = true := by
    norm_num [checkPositiveLogBounds,binaryLogLowerRat,binaryLogUpperRat,
      oddLogPrefixRat,oddLogRemainderRat,Finset.sum_range_succ]
  have h := checkPositiveLogBounds_sound 8 (1475789056 : Rat) 30
    (21112/1000) (21113/1000) hc
  norm_num at h
  have hn : (1475789056 : Nat) ≤ D := by omega
  have hR : (1475789056 : Real) ≤ D := by exact_mod_cast hn
  have hh := h.1.trans (Real.log_le_log (by norm_num) hR)
  linarith only [hh]


/-- New row inventory, not Tuned.S (which uses aspect 25). -/
def S28 (D : Nat) : Nat := R D/28

/-- The selected radius is shared by both source envelopes. -/
def radius196 (D : Nat) : Nat := ⌈(40412/100000 : Real)*fourthRoot D^3⌉₊

theorem dimensions_196 (D : Nat) (hD : (196 : Nat)^4 ≤ D) :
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


theorem log_R_bounds_sharp_196 (D : Nat) (hD : (196 : Nat)^4 ≤ D) :
    Real.log D-13863/10000 ≤ Real.log (R D) ∧
    Real.log (R D) ≤ Real.log D-13862/10000 := by
  have hd := dimensions_196 D hD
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

theorem fourthRoot_ge_196 (D : Nat) (hD : (196 : Nat)^4 ≤ D) :
    (196 : Real) ≤ fourthRoot D := by
  unfold fourthRoot
  apply Real.le_sqrt_of_sq_le
  apply Real.le_sqrt_of_sq_le
  exact_mod_cast (show (196 : Nat)^2^2 ≤ D by omega)

theorem radius_upper_196 (D : Nat) (hD : (196 : Nat)^4 ≤ D) :
    (radius196 D : Real) ≤ (404121/1000000 : Real)*fourthRoot D^3 := by
  have ht := fourthRoot_ge_196 D hD
  have hc : (196 : Real)^3 ≤ fourthRoot D^3 :=
    pow_le_pow_left₀ (by norm_num) ht 3
  have hceil : (radius196 D : Real) < (40412/100000 : Real)*fourthRoot D^3+1 := by
    unfold radius196
    exact Nat.ceil_lt_add_one (by positivity)
  nlinarith only [hc,hceil]

theorem R_ge_48999_cubes_196 (D : Nat) (hD : (196 : Nat)^4 ≤ D) :
    (48999/1000 : Real)*fourthRoot D^3 ≤ R D := by
  have hi := fourthRoot_identities D
  have ht := fourthRoot_ge_196 D hD
  have hc : (196 : Real)^3 ≤ fourthRoot D^3 :=
    pow_le_pow_left₀ (by norm_num) ht 3
  have hgap : (4/1000 : Real) ≤ fourthRoot D-4*(48999/1000 : Real) := by linarith
  have hm := mul_le_mul_of_nonneg_right hgap (pow_nonneg hi.1 3)
  have hfloor : D ≤ 4*R D+3 := by unfold R envelopeR; omega
  have hf : (D : Real) ≤ 4*(R D : Real)+3 := by exact_mod_cast hfloor
  rw [← hi.2.2] at hf
  nlinarith only [hf,hm,hc]

theorem radius_guards_196 (D : Nat) (hD : (196 : Nat)^4 ≤ D) :
    10 ≤ radius196 D ∧ radius196 D < R D := by
  have ht := fourthRoot_ge_196 D hD
  have hc : (196 : Real)^3 ≤ fourthRoot D^3 :=
    pow_le_pow_left₀ (by norm_num) ht 3
  have hlo : (40412/100000 : Real)*fourthRoot D^3 ≤ (radius196 D : Real) := by
    unfold radius196
    exact Nat.le_ceil _
  have hu := radius_upper_196 D hD
  have hR := R_ge_48999_cubes_196 D hD
  have h10 : (10 : Real) ≤ radius196 D := by nlinarith only [hlo,hc]
  have hlt : (radius196 D : Real) < R D := by nlinarith only [hu,hR,hc]
  exact ⟨by exact_mod_cast h10, by exact_mod_cast hlt⟩

theorem log_radius_upper_196 (D : Nat) (hD : (196 : Nat)^4 ≤ D) :
    Real.log (radius196 D) ≤ (3/4 : Real)*Real.log D-90604/100000 := by
  have hi := fourthRoot_identities D
  have ht := fourthRoot_ge_196 D hD
  have htpos : 0 < fourthRoot D := by linarith
  have hthin : (0 : Real) < radius196 D := by
    exact_mod_cast (show 0 < radius196 D by
      have h := (radius_guards_196 D hD).1
      omega)
  have h := Real.log_le_log hthin (radius_upper_196 D hD)
  rw [Real.log_mul (by norm_num : (404121/1000000 : Real) ≠ 0)
      (pow_ne_zero _ htpos.ne'),Real.log_pow] at h
  have hroot : 4*Real.log (fourthRoot D) = Real.log D := by
    have hh := congrArg Real.log hi.2.2
    rw [Real.log_pow] at hh
    simpa only [Nat.cast_ofNat] using hh
  norm_num only [Nat.cast_ofNat] at h
  linarith [log_radius196_factor]

theorem log_over_R_sharp_196 (D : Nat) (hD : (196 : Nat)^4 ≤ D) :
    Real.log D/(R D : Real) ≤ 1/1000000 := by
  have hi := fourthRoot_identities D
  have ht := fourthRoot_ge_196 D hD
  have htpos : 0 < fourthRoot D := by linarith
  have hR := R_ge_48999_cubes_196 D hD
  have hRp : (0 : Real) < R D := by
    have hd := dimensions_196 D hD
    exact_mod_cast (show 0 < R D by omega)
  have h2 : (196 : Real)^2 ≤ fourthRoot D^2 :=
    pow_le_pow_left₀ (by norm_num) ht 2
  have hsq : (4/3 : Real) ≤ (48999/1000000000 : Real)*fourthRoot D^2 := by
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



theorem stronger_dimensions_196 (D : Nat) (hD : (196 : Nat)^4 ≤ D) :
    13176688 ≤ S28 D ∧ 368947264 ≤ R D ∧
    28*S28 D ≤ R D ∧ (R D : Real) ≤ (28000004/1000000 : Real)*S28 D ∧
    1000 ≤ radius196 D ∧ 64*radius196 D ≤ 15*S28 D := by
  have hs : 13176688 ≤ S28 D := by unfold S28 R envelopeR; omega
  have hr : 368947264 ≤ R D := by unfold R envelopeR; omega
  have h25 : 28*S28 D ≤ R D := by unfold S28; omega
  have hf : R D ≤ 28*S28 D+27 := by unfold S28; omega
  have hn : 1000000*R D ≤ 28000004*S28 D := by omega
  have hnr : (1000000 : Real)*R D ≤ 28000004*S28 D := by exact_mod_cast hn
  have hK : (R D : Real) ≤ (28000004/1000000 : Real)*S28 D := by linarith
  let t := fourthRoot D
  have hi := fourthRoot_identities D
  have ht : (196 : Real) ≤ t := fourthRoot_ge_196 D hD
  have ht3 : (196 : Real)^3 ≤ t^3 := pow_le_pow_left₀ (by norm_num) ht 3
  have hlo : (40412/100000 : Real)*t^3 ≤ (radius196 D : Real) := by
    unfold radius196
    exact Nat.le_ceil _
  have h1000 : (1000 : Real) ≤ radius196 D := by nlinarith only [hlo,ht3]
  have hceil : (radius196 D : Real) ≤ (404121/1000000 : Real)*t^3 :=
    radius_upper_196 D hD
  have hfloor : D ≤ 112*S28 D+111 := by unfold S28 R envelopeR; omega
  have hfloorR : (D : Real) ≤ 112*(S28 D : Real)+111 := by exact_mod_cast hfloor
  have hgap : (1/3 : Real) ≤ 15*t/112-64*(404121/1000000 : Real) := by
    linarith only [ht]
  have hm := mul_le_mul_of_nonneg_right hgap (pow_nonneg (show 0 ≤ t by linarith) 3)
  have he : t^4 = (D : Real) := hi.2.2
  have hrad : (64 : Real)*radius196 D ≤ 15*S28 D := by
    rw [← he] at hfloorR
    nlinarith only [hm,hceil,hfloorR,ht3]
  exact ⟨hs,hr,h25,hK,by exact_mod_cast h1000,by exact_mod_cast hrad⟩


theorem count_le_sharp_196 (D : Nat) (hD : (196 : Nat)^4 ≤ D) :
    ellipsePaddedUpperCount D (radius196 D) (ellipseVerticalBound D (radius196 D)) ≤
      (517304/1000000 : Real)*(D : Real) := by
  let t := fourthRoot D
  let a : Real := 404121/1000000
  have hi := fourthRoot_identities D
  have ht : (196 : Real) ≤ t := fourthRoot_ge_196 D hD
  have htpos : 0 < t := by linarith
  have ht2 : 0 < t^2 := pow_pos htpos 2
  have hu : (radius196 D : Real) ≤ a*t^3 := radius_upper_196 D hD
  have hru : (radius196 D : Real)^2 ≤ (a*t^3)^2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hu 2
  have hpi : Real.pi ≤ (3141593/1000000 : Real) := by
    have h := Real.pi_lt_d20
    linarith
  have hp := mul_le_mul_of_nonneg_right hpi (sq_nonneg (radius196 D : Real))
  have hpi2 := mul_le_mul_of_nonneg_left hru (by norm_num : (0 : Real) ≤ 3141593/1000000)
  have hy : (ellipseVerticalBound D (radius196 D) : Real) ≤
      (radius196 D : Real)/Real.sqrt D := by
    unfold ellipseVerticalBound
    exact Nat.floor_le (by positivity)
  have hsqrt : Real.sqrt D = t^2 := hi.2.1.symm
  rw [hsqrt] at hy
  have hy2 := (le_div_iff₀ ht2).mp hy
  have ht6 : t^4*t^2=t^6 := by ring
  have hd : (D : Real)=t^4 := hi.2.2.symm
  have hsmall1 : 196*t^5 ≤ t^6 := by
    have h := mul_le_mul_of_nonneg_right ht (pow_nonneg htpos.le 5)
    nlinarith only [h]
  have hsmall3 : (196 : Real)^3*t^3 ≤ t^6 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : Real) ≤ 196) ht 3
    have hm := mul_le_mul_of_nonneg_right h (pow_nonneg htpos.le 3)
    nlinarith only [hm]
  have hsmall4 : (196 : Real)^4*t^2 ≤ t^6 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : Real) ≤ 196) ht 4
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

theorem count_le_196 (D : Nat) (hD : (196 : Nat)^4 ≤ D) :
    ellipsePaddedUpperCount D (radius196 D) (ellipseVerticalBound D (radius196 D)) ≤
      4*(D : Real) := by
  have h := count_le_sharp_196 D hD
  have hD0 : (0 : Real) ≤ D := by exact_mod_cast Nat.zero_le D
  linarith only [h,hD0]

theorem log_ratio_bounds_196 (D : Nat) (hD : (196 : Nat)^4 ≤ D) :
    0 ≤ Real.log ((R D : Real)/radius196 D) ∧
    Real.log ((R D : Real)/radius196 D) ≤ Real.log D := by
  have hthin : 0 < radius196 D := by
    have h := (radius_guards_196 D hD).1
    omega
  have hr := (radius_guards_196 D hD).2
  have hp : (0 : Real) < radius196 D := by exact_mod_cast hthin
  have hRp : (0 : Real) < R D := by exact_mod_cast (lt_trans hthin hr)
  have hlr := (log_R_bounds_sharp_196 D hD).2
  have hlp : 0 ≤ Real.log (radius196 D) :=
    Real.log_nonneg (by exact_mod_cast hthin)
  have hratio : (1 : Real) ≤ (R D : Real)/radius196 D := by
    apply (le_div_iff₀ hp).2
    simpa only [one_mul] using
      (show (radius196 D : Real) ≤ R D by exact_mod_cast hr.le)
  refine ⟨Real.log_nonneg hratio,?_⟩
  rw [Real.log_div hRp.ne' hp.ne']
  linarith

theorem count_log_error_196 (D : Nat) (hD : (196 : Nat)^4 ≤ D) :
    Real.log (2*(4*(D : Real))*S28 D)/(R D : Real) ≤ 3/1000000 := by
  have hd := dimensions_196 D hD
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
  have hlog := (div_le_iff₀ hr).mp (log_over_R_sharp_196 D hD)
  have hR : (100000000 : Real) ≤ R D := by exact_mod_cast hd.1
  apply (div_le_iff₀ hr).2
  norm_num only [Nat.cast_ofNat] at hl
  linarith only [hl,h8,hlog,hR]

theorem endpoint_error_196 (D : Nat) (hD : (196 : Nat)^4 ≤ D) :
    2*((S28 D : Real)-1)/(R D : Real)^2*
      (radius196 D+Real.log ((R D : Real)/radius196 D)) ≤ 590/1000000 := by
  have hd := dimensions_196 D hD
  have hr : (0 : Real) < R D := by exact_mod_cast (show 0 < R D by omega)
  have hs : (0 : Real) ≤ (S28 D : Real)-1 := by
    have h : (500000 : Real) ≤ S28 D := by exact_mod_cast hd.2.1
    linarith
  have hratio := log_ratio_bounds_196 D hD
  have hu := radius_upper_196 D hD
  have hcube := R_ge_48999_cubes_196 D hD
  have hnonneg : 0 ≤ fourthRoot D^3 :=
    pow_nonneg (fourthRoot_identities D).1 3
  have hrad : (radius196 D : Real) ≤ (8249/1000000 : Real)*R D := by
    nlinarith only [hu,hcube,hnonneg]
  have hlog := (div_le_iff₀ hr).mp (log_over_R_sharp_196 D hD)
  have hc : 2*((S28 D : Real)-1) ≤ (2/28 : Real)*R D := by
    linarith [hd.2.2.2.2.2.2]
  have hpos : 0 ≤ (radius196 D : Real)+Real.log ((R D : Real)/radius196 D) :=
    add_nonneg (Nat.cast_nonneg _) hratio.1
  have hm := mul_le_mul_of_nonneg_right hc hpos
  have hsbound : (radius196 D : Real)+Real.log ((R D : Real)/radius196 D) ≤
      (8250/1000000 : Real)*R D := by linarith
  have he := mul_le_mul_of_nonneg_left hsbound hr.le
  have hdiv : 2*((S28 D : Real)-1)*
      (radius196 D+Real.log ((R D : Real)/radius196 D))/(R D : Real)^2 ≤
      590/1000000 := by
    apply (div_le_iff₀ (sq_pos_of_pos hr)).2
    nlinarith only [hm,he,sq_nonneg (R D : Real)]
  convert hdiv using 1
  ring

theorem normalized_upper_196 (D : Nat) (hD : (196 : Nat)^4 ≤ D) :
    enderUpperB (R D) (S28 D) (S28 D) (radius196 D)
      (4*(D : Real))/comparisonScale (R D) (S28 D) ≤
      (89/112 : Real)*Real.log D-10435/10000 := by
  have hd := dimensions_196 D hD
  have hRn : 0 < R D := by omega
  have hSn : 1 ≤ S28 D := by omega
  have hr : (0 : Real) < R D := by exact_mod_cast hRn
  have hs : (0 : Real) ≤ S28 D := Nat.cast_nonneg _
  rw [upperB_normalized _ _ _ _ hRn hSn (by have h := (radius_guards_196 D hD).1; omega)]
  have hfirst := count_log_error_196 D hD
  have hend := endpoint_error_196 D hD
  have hu := Phase481.log_floor_from_196 D hD
  have hlogR := (log_R_bounds_sharp_196 D hD).2
  have hlogrho := log_radius_upper_196 D hD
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
    (show 0 ≤ (5/4 : Real)*Real.log D-386636/100000 by linarith)
  nlinarith only [hfirst,hend,hrad,hRlog,hdrop,hmain]



theorem count_lower_196 (D : Nat) (hD : (196 : Nat)^4 ≤ D) :
    (508929/1000000 : Real)*(D : Real) ≤ ((ellipsePairs D (radius196 D)).card : Real) := by
  let t := fourthRoot D
  let rho := radius196 D
  let Y := ellipseVerticalBound D rho
  let C := (ellipsePairs D rho).card
  have hi := fourthRoot_identities D
  have ht : (196 : Real) ≤ t := fourthRoot_ge_196 D hD
  have htpos : 0 < t := by linarith
  have ht2 : 0 < t^2 := pow_pos htpos 2
  have hD0 : 0 < D := by omega
  have hrlo : (40412/100000 : Real)*t^3 ≤ (rho : Real) := by
    change (40412/100000 : Real)*fourthRoot D^3 ≤ (radius196 D : Real)
    unfold radius196
    exact Nat.le_ceil _
  have hrhi : (rho : Real) ≤ (404121/1000000 : Real)*t^3 :=
    radius_upper_196 D hD
  have hrr := pow_le_pow_left₀ (show 0 ≤ (40412/100000 : Real)*t^3 by positivity) hrlo 2
  have hpi : (314159/100000 : Real) ≤ Real.pi := by
    linarith only [Real.pi_gt_d20]
  have hp := mul_le_mul_of_nonneg_right hpi (sq_nonneg (rho : Real))
  have hp2 := mul_le_mul_of_nonneg_left hrr (by norm_num : (0 : Real) ≤ 314159/100000)
  have hmain : (314159/100000 : Real)*(40412/100000)^2*t^6 ≤ Real.pi*(rho : Real)^2 := by
    nlinarith only [hp,hp2]
  have hy : (Y : Real) ≤ (rho : Real)/Real.sqrt D := by
    unfold Y ellipseVerticalBound
    exact Nat.floor_le (by positivity)
  have hsqrt : Real.sqrt D = t^2 := hi.2.1.symm
  rw [hsqrt] at hy
  have hy2 := (le_div_iff₀ ht2).mp hy
  have haxis := mul_le_mul_of_nonneg_right hrhi (sq_nonneg t)
  have hsmall1 : 196*t^5 ≤ t^6 := by
    have h := mul_le_mul_of_nonneg_right ht (pow_nonneg htpos.le 5)
    nlinarith only [h]
  have hsmall3 : (196 : Real)^3*t^3 ≤ t^6 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : Real) ≤ 196) ht 3
    have hm := mul_le_mul_of_nonneg_right h (pow_nonneg htpos.le 3)
    nlinarith only [hm]
  have hsmall4 : (196 : Real)^4*t^2 ≤ t^6 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : Real) ≤ 196) ht 4
    have hm := mul_le_mul_of_nonneg_right h (pow_nonneg htpos.le 2)
    nlinarith only [hm]
  have harea := Phase458.outward_area_lower D rho hD0
  push_cast at harea
  rw [hsqrt] at harea
  change Real.pi*(rho : Real)^2 ≤
    ((C : Real)+2*(rho : Real)+2*(Y : Real)+3)*t^2 at harea
  have hnum : (508929/1000000 : Real)*t^6 ≤ (C : Real)*t^2 := by
    nlinarith only [hmain,harea,haxis,hy2,hrhi,hsmall1,hsmall3,hsmall4]
  have hd : (D : Real)=t^4 := hi.2.2.symm
  change (508929/1000000 : Real)*(D : Real) ≤ (C : Real)
  rw [hd]
  apply (mul_le_mul_iff_of_pos_right ht2).mp
  convert hnum using 1 <;> ring

/-- Both genuine source-count obligations, with a stricter lower than
the interpolation theorem requires. The padded upper remains sufficient. -/
theorem count_capacity_196 (D : Nat) (hD : (196 : Nat)^4 ≤ D) :
    2*R D+S28 D < (ellipsePairs D (radius196 D)).card ∧
    (ellipsePairs D (radius196 D)).card ≤ 58*S28 D := by
  let C := (ellipsePairs D (radius196 D)).card
  have hD0 : 0 < D := by omega
  have hDp : (0 : Real) < D := by exact_mod_cast hD0
  have hlo := count_lower_196 D hD
  have hupper := (ellipsePairs_card_le_padded_upper_count D D (radius196 D)
    (ellipseVerticalBound D (radius196 D)) hD0 le_rfl le_rfl).trans
      (count_le_sharp_196 D hD)
  have hrnat : 4*R D ≤ D := by unfold R envelopeR; omega
  have hsnat : 28*S28 D ≤ R D := by unfold S28; omega
  have hr : (4 : Real)*(R D : Real) ≤ D := by exact_mod_cast hrnat
  have hs : (28 : Real)*(S28 D : Real) ≤ R D := by exact_mod_cast hsnat
  have hfloor : D ≤ 112*S28 D+111 := by unfold S28 R envelopeR; omega
  have hf : (D : Real) ≤ 112*(S28 D : Real)+111 := by exact_mod_cast hfloor
  have hS0 := (stronger_dimensions_196 D hD).1
  have hS : (13176688 : Real) ≤ S28 D := by exact_mod_cast hS0
  have hlt : (2 : Real)*(R D : Real)+(S28 D : Real) < (C : Real) := by
    dsimp [C]
    linarith only [hlo,hr,hs,hDp]
  have hle : (C : Real) ≤ 58*(S28 D : Real) := by
    dsimp [C]
    linarith only [hupper,hf,hS]
  exact ⟨by exact_mod_cast hlt,by exact_mod_cast hle⟩

/-- The actual aspect-28 integer trace Gram is positive on the wider
geometry domain, with no class-number-one assumption. -/
theorem gram_pos_196 (D : Nat) (hD : (196 : Nat)^4 ≤ D) :
    0 < (integerRectangularTraceGram
      (ellipsePairs D (radius196 D)) D (S28 D) (R D) (S28 D)).det := by
  have hc := (count_capacity_196 D hD).1
  exact ellipseIntegerTraceGram_det_pos_of_count
    D (radius196 D) (S28 D) (R D) (S28 D)
    (by omega)
    (by change 1 ≤ D/4; omega)
    (by change 1 ≤ D/4/28; omega)
    le_rfl
    (by omega)



end
end TenthDiscriminant.Phase481

#print axioms TenthDiscriminant.Phase481.stronger_dimensions_196
#print axioms TenthDiscriminant.Phase481.count_lower_196
#print axioms TenthDiscriminant.Phase481.count_capacity_196
#print axioms TenthDiscriminant.Phase481.gram_pos_196
#print axioms TenthDiscriminant.Phase481.normalized_upper_196
#audit_namespace TenthDiscriminant.Phase481
