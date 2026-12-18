import TenthDiscriminant.Phase483Aspect28Lower
import TenthDiscriminant.Phase484Aspect28Geometry
import TenthDiscriminant.Phase485Aspect28Domain195

/-! Phase490. The narrower radius is used only on 37744² ≤ D < 195⁴.
The two endpoint tables certify a chord on that interval. The old
radius remains in use for larger D. Both charts share the same R and S. -/
namespace TenthDiscriminant.Phase490
open FirstCertificate FirstCertificate.Tuned Phase408 RadialCutoff
open scoped BigOperators Classical
set_option autoImplicit false
noncomputable section

theorem log_radius195_factor :
    Real.log (402461/1000000 : Real) ≤ -91015/100000 := by
  have hc : checkPositiveLogBounds 8 (1000000/402461) 1
      (91015/100000) (91017/100000) = true := by
    norm_num [checkPositiveLogBounds, binaryLogLowerRat,
      binaryLogUpperRat, oddLogPrefixRat, oddLogRemainderRat, Finset.sum_range_succ]
  have h := checkPositiveLogBounds_sound 8 (1000000/402461) 1
      (91015/100000) (91017/100000) hc
  push_cast at h
  have he : (402461/1000000 : Real) = (1000000/402461 : Real)⁻¹ := by norm_num
  rw [he, Real.log_inv]
  linarith [h.1]

theorem log_floor_from_195 (D : Nat) (hD : 1424609536 ≤ D) :
    (210771/10000 : Real) ≤ Real.log (D : Real) := by
  have hc : checkPositiveLogBounds 8 (1424609536 : Rat) 30
      (210771/10000) (210773/10000) = true := by
    norm_num [checkPositiveLogBounds,binaryLogLowerRat,binaryLogUpperRat,
      oddLogPrefixRat,oddLogRemainderRat,Finset.sum_range_succ]
  have h := checkPositiveLogBounds_sound 8 (1424609536 : Rat) 30
    (210771/10000) (210773/10000) hc
  norm_num at h
  have hn : (1424609536 : Nat) ≤ D := by omega
  have hR : (1424609536 : Real) ≤ D := by exact_mod_cast hn
  have hh := h.1.trans (Real.log_le_log (by norm_num) hR)
  linarith only [hh]


def radius195 (D : Nat) : Nat := ⌈(40246/100000 : Real)*fourthRoot D^3⌉₊




theorem radius_upper_195 (D : Nat) (hD : 1424609536 ≤ D) :
    (radius195 D : Real) ≤ (402461/1000000 : Real)*fourthRoot D^3 := by
  have ht := Phase485.fourthRoot_ge_194 D hD
  have hc : (194 : Real)^3 ≤ fourthRoot D^3 :=
    pow_le_pow_left₀ (by norm_num) ht 3
  have hceil : (radius195 D : Real) < (40246/100000 : Real)*fourthRoot D^3+1 := by
    unfold radius195
    exact Nat.ceil_lt_add_one (by positivity)
  nlinarith only [hc,hceil]


theorem radius_guards_195 (D : Nat) (hD : 1424609536 ≤ D) :
    10 ≤ radius195 D ∧ radius195 D < R D := by
  have ht := Phase485.fourthRoot_ge_194 D hD
  have hc : (194 : Real)^3 ≤ fourthRoot D^3 :=
    pow_le_pow_left₀ (by norm_num) ht 3
  have hlo : (40246/100000 : Real)*fourthRoot D^3 ≤ (radius195 D : Real) := by
    unfold radius195
    exact Nat.le_ceil _
  have hu := radius_upper_195 D hD
  have hR := Phase485.R_ge_48499_cubes_195 D hD
  have h10 : (10 : Real) ≤ radius195 D := by nlinarith only [hlo,hc]
  have hlt : (radius195 D : Real) < R D := by nlinarith only [hu,hR,hc]
  exact ⟨by exact_mod_cast h10, by exact_mod_cast hlt⟩

theorem log_radius_upper_195 (D : Nat) (hD : 1424609536 ≤ D) :
    Real.log (radius195 D) ≤ (3/4 : Real)*Real.log D-91015/100000 := by
  have hi := fourthRoot_identities D
  have ht := Phase485.fourthRoot_ge_194 D hD
  have htpos : 0 < fourthRoot D := by linarith
  have hthin : (0 : Real) < radius195 D := by
    exact_mod_cast (show 0 < radius195 D by
      have h := (radius_guards_195 D hD).1
      omega)
  have h := Real.log_le_log hthin (radius_upper_195 D hD)
  rw [Real.log_mul (by norm_num : (402461/1000000 : Real) ≠ 0)
      (pow_ne_zero _ htpos.ne'),Real.log_pow] at h
  have hroot : 4*Real.log (fourthRoot D) = Real.log D := by
    have hh := congrArg Real.log hi.2.2
    rw [Real.log_pow] at hh
    simpa only [Nat.cast_ofNat] using hh
  norm_num only [Nat.cast_ofNat] at h
  linarith [log_radius195_factor]


theorem stronger_dimensions_195 (D : Nat) (hD : 1424609536 ≤ D) :
    12719728 ≤ Phase485.S28 D ∧ 356152384 ≤ R D ∧
    28*Phase485.S28 D ≤ R D ∧ (R D : Real) ≤ (28000004/1000000 : Real)*Phase485.S28 D ∧
    1000 ≤ radius195 D ∧ 64*radius195 D ≤ 15*Phase485.S28 D := by
  have hs : 12719728 ≤ Phase485.S28 D := by unfold Phase485.S28 R envelopeR; omega
  have hr : 356152384 ≤ R D := by unfold R envelopeR; omega
  have h25 : 28*Phase485.S28 D ≤ R D := by unfold Phase485.S28; omega
  have hf : R D ≤ 28*Phase485.S28 D+27 := by unfold Phase485.S28; omega
  have hn : 1000000*R D ≤ 28000004*Phase485.S28 D := by omega
  have hnr : (1000000 : Real)*R D ≤ 28000004*Phase485.S28 D := by exact_mod_cast hn
  have hK : (R D : Real) ≤ (28000004/1000000 : Real)*Phase485.S28 D := by linarith
  let t := fourthRoot D
  have hi := fourthRoot_identities D
  have ht : (194 : Real) ≤ t := Phase485.fourthRoot_ge_194 D hD
  have ht3 : (194 : Real)^3 ≤ t^3 := pow_le_pow_left₀ (by norm_num) ht 3
  have hlo : (40246/100000 : Real)*t^3 ≤ (radius195 D : Real) := by
    unfold radius195
    exact Nat.le_ceil _
  have h1000 : (1000 : Real) ≤ radius195 D := by nlinarith only [hlo,ht3]
  have hceil : (radius195 D : Real) ≤ (402461/1000000 : Real)*t^3 :=
    radius_upper_195 D hD
  have hfloor : D ≤ 112*Phase485.S28 D+111 := by unfold Phase485.S28 R envelopeR; omega
  have hfloorR : (D : Real) ≤ 112*(Phase485.S28 D : Real)+111 := by exact_mod_cast hfloor
  have hgap : (1/5 : Real) ≤ 15*t/112-64*(402461/1000000 : Real) := by
    linarith only [ht]
  have hm := mul_le_mul_of_nonneg_right hgap (pow_nonneg (show 0 ≤ t by linarith) 3)
  have he : t^4 = (D : Real) := hi.2.2
  have hrad : (64 : Real)*radius195 D ≤ 15*Phase485.S28 D := by
    rw [← he] at hfloorR
    nlinarith only [hm,hceil,hfloorR,ht3]
  exact ⟨hs,hr,h25,hK,by exact_mod_cast h1000,by exact_mod_cast hrad⟩


theorem count_le_sharp_195 (D : Nat) (hD : 1424609536 ≤ D) :
    ellipsePaddedUpperCount D (radius195 D) (ellipseVerticalBound D (radius195 D)) ≤
      (517600/1000000 : Real)*(D : Real) := by
  let t := fourthRoot D
  let a : Real := 402461/1000000
  have hi := fourthRoot_identities D
  have ht : (194 : Real) ≤ t := Phase485.fourthRoot_ge_194 D hD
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
  have hsmall1 : 194*t^5 ≤ t^6 := by
    have h := mul_le_mul_of_nonneg_right ht (pow_nonneg htpos.le 5)
    nlinarith only [h]
  have hsmall3 : (194 : Real)^3*t^3 ≤ t^6 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : Real) ≤ 194) ht 3
    have hm := mul_le_mul_of_nonneg_right h (pow_nonneg htpos.le 3)
    nlinarith only [hm]
  have hsmall4 : (194 : Real)^4*t^2 ≤ t^6 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : Real) ≤ 194) ht 4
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

theorem count_le_195 (D : Nat) (hD : 1424609536 ≤ D) :
    ellipsePaddedUpperCount D (radius195 D) (ellipseVerticalBound D (radius195 D)) ≤
      4*(D : Real) := by
  have h := count_le_sharp_195 D hD
  have hD0 : (0 : Real) ≤ D := by exact_mod_cast Nat.zero_le D
  linarith only [h,hD0]

theorem log_ratio_bounds_195 (D : Nat) (hD : 1424609536 ≤ D) :
    0 ≤ Real.log ((R D : Real)/radius195 D) ∧
    Real.log ((R D : Real)/radius195 D) ≤ Real.log D := by
  have hthin : 0 < radius195 D := by
    have h := (radius_guards_195 D hD).1
    omega
  have hr := (radius_guards_195 D hD).2
  have hp : (0 : Real) < radius195 D := by exact_mod_cast hthin
  have hRp : (0 : Real) < R D := by exact_mod_cast (lt_trans hthin hr)
  have hlr := (Phase485.log_R_bounds_sharp_195 D hD).2
  have hlp : 0 ≤ Real.log (radius195 D) :=
    Real.log_nonneg (by exact_mod_cast hthin)
  have hratio : (1 : Real) ≤ (R D : Real)/radius195 D := by
    apply (le_div_iff₀ hp).2
    simpa only [one_mul] using
      (show (radius195 D : Real) ≤ R D by exact_mod_cast hr.le)
  refine ⟨Real.log_nonneg hratio,?_⟩
  rw [Real.log_div hRp.ne' hp.ne']
  linarith


theorem endpoint_error_195 (D : Nat) (hD : 1424609536 ≤ D) :
    2*((Phase485.S28 D : Real)-1)/(R D : Real)^2*
      (radius195 D+Real.log ((R D : Real)/radius195 D)) ≤ 594/1000000 := by
  have hd := Phase485.dimensions_195 D hD
  have hr : (0 : Real) < R D := by exact_mod_cast (show 0 < R D by omega)
  have hs : (0 : Real) ≤ (Phase485.S28 D : Real)-1 := by
    have h : (500000 : Real) ≤ Phase485.S28 D := by exact_mod_cast hd.2.1
    linarith
  have hratio := log_ratio_bounds_195 D hD
  have hu := radius_upper_195 D hD
  have hcube := Phase485.R_ge_48499_cubes_195 D hD
  have hnonneg : 0 ≤ fourthRoot D^3 :=
    pow_nonneg (fourthRoot_identities D).1 3
  have hrad : (radius195 D : Real) ≤ (8302/1000000 : Real)*R D := by
    nlinarith only [hu,hcube,hnonneg]
  have hlog := (div_le_iff₀ hr).mp (Phase485.log_over_R_sharp_195 D hD)
  have hc : 2*((Phase485.S28 D : Real)-1) ≤ (2/28 : Real)*R D := by
    linarith [hd.2.2.2.2.2.2]
  have hpos : 0 ≤ (radius195 D : Real)+Real.log ((R D : Real)/radius195 D) :=
    add_nonneg (Nat.cast_nonneg _) hratio.1
  have hm := mul_le_mul_of_nonneg_right hc hpos
  have hsbound : (radius195 D : Real)+Real.log ((R D : Real)/radius195 D) ≤
      (8303/1000000 : Real)*R D := by linarith
  have he := mul_le_mul_of_nonneg_left hsbound hr.le
  have hdiv : 2*((Phase485.S28 D : Real)-1)*
      (radius195 D+Real.log ((R D : Real)/radius195 D))/(R D : Real)^2 ≤
      594/1000000 := by
    apply (div_le_iff₀ (sq_pos_of_pos hr)).2
    nlinarith only [hm,he,sq_nonneg (R D : Real)]
  convert hdiv using 1
  ring

theorem normalized_upper_195 (D : Nat) (hD : 1424609536 ≤ D) :
    enderUpperB (R D) (Phase485.S28 D) (Phase485.S28 D) (radius195 D)
      (4*(D : Real))/comparisonScale (R D) (Phase485.S28 D) ≤
      (89/112 : Real)*Real.log D-104748/100000 := by
  have hd := Phase485.dimensions_195 D hD
  have hRn : 0 < R D := by omega
  have hSn : 1 ≤ Phase485.S28 D := by omega
  have hr : (0 : Real) < R D := by exact_mod_cast hRn
  have hs : (0 : Real) ≤ Phase485.S28 D := Nat.cast_nonneg _
  rw [upperB_normalized _ _ _ _ hRn hSn (by have h := (radius_guards_195 D hD).1; omega)]
  have hfirst := Phase485.count_log_error_195 D hD
  have hend := endpoint_error_195 D hD
  have hu := Phase490.log_floor_from_195 D hD
  have hlogR := (Phase485.log_R_bounds_sharp_195 D hD).2
  have hlogrho := log_radius_upper_195 D hD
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
    (show 0 ≤ (5/4 : Real)*Real.log D-386225/100000 by linarith)
  nlinarith only [hfirst,hend,hrad,hRlog,hdrop,hmain]



open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

def table0 : List ℕ := [
  543586, 1358486, 1837249, 2210313, 2524972, 2800979, 3048849, 3274978, 3483602, 3677701, 3859467, 4030568, 4192312, 4345743, 4491713, 4630927, 4763977, 4891368, 5013530, 5130836, 5243613, 5352147, 5456691, 5557471, 5654687, 5748520, 5839134, 5926675, 6011279, 6093068, 6172154, 6248638, 6322617, 6394175, 6463395, 6530351, 6595110, 6657738, 6718294, 6776834, 6833409, 6888068, 6940856, 6991815, 7040986, 7088405, 7134107, 7178125, 7220490, 7261231, 7300375, 7337948, 7373973, 7408473, 7441470, 7472983, 7503031, 7531632, 7558801, 7584555, 7608908, 7631873, 7653462, 7673687, 7692560, 7710089, 7726285, 7741155, 7754707, 7766948, 7777884, 7787521, 7795863, 7802915, 7808680, 7813161, 7816360, 7818278, 7818918, 7818278, 7816360, 7813161, 7808680, 7802915, 7795863, 7787521, 7777884, 7766948, 7754707, 7741155, 7726285, 7710089, 7692560, 7673687, 7653462, 7631873, 7608908, 7584555, 7558801, 7531632, 7503031, 7472983, 7441470, 7408473, 7373973, 7337948, 7300375, 7261231, 7220490, 7178125, 7134107, 7088405, 7040986, 6991815, 6940856, 6888068, 6833409, 6776834, 6718294, 6657738, 6595110, 6530351, 6463395, 6394175, 6322617, 6248638, 6172154, 6093068, 6011279, 5926675, 5839134, 5748520, 5654687, 5557471, 5456691, 5352147, 5243613, 5130836, 5013530, 4891368, 4763977, 4630927, 4491713, 4345743, 4192312, 4030568, 3859467, 3677701, 3483602, 3274978, 3048849, 2800979, 2524972, 2210313, 1837249, 1358486, 543586]

def table1 : List ℕ := [
  866390, 1516783, 1957200, 2310980, 2613547, 2881081, 3122600, 3343745, 3548328, 3739068, 3917988, 4086640, 4246249, 4397798, 4542095, 4679811, 4811510, 4937674, 5058718, 5175000, 5286835, 5394500, 5498239, 5598270, 5694789, 5787973, 5877978, 5964950, 6049019, 6130304, 6208915, 6284952, 6358508, 6429668, 6498510, 6565107, 6629527, 6691833, 6752083, 6810332, 6866631, 6921028, 6973566, 7024288, 7073233, 7120437, 7165935, 7209759, 7251939, 7292505, 7331482, 7368896, 7404770, 7439128, 7471989, 7503374, 7533301, 7561787, 7588849, 7614501, 7638758, 7661633, 7683139, 7703287, 7722087, 7739549, 7755683, 7770497, 7783998, 7796193, 7807088, 7816689, 7825000, 7832026, 7837769, 7842233, 7845421, 7847332, 7847970, 7847332, 7845421, 7842233, 7837769, 7832026, 7825000, 7816689, 7807088, 7796193, 7783998, 7770497, 7755683, 7739549, 7722087, 7703287, 7683139, 7661633, 7638758, 7614501, 7588849, 7561787, 7533301, 7503374, 7471989, 7439128, 7404770, 7368896, 7331482, 7292505, 7251939, 7209759, 7165935, 7120437, 7073233, 7024288, 6973566, 6921028, 6866631, 6810332, 6752083, 6691833, 6629527, 6565107, 6498510, 6429668, 6358508, 6284952, 6208915, 6130304, 6049019, 5964950, 5877978, 5787973, 5694789, 5598270, 5498239, 5394500, 5286835, 5175000, 5058718, 4937674, 4811510, 4679811, 4542095, 4397798, 4246249, 4086640, 3917988, 3739068, 3548328, 3343745, 3122600, 2881081, 2613547, 2310980, 1957200, 1516783, 866390]

def width (v i : ℕ) : ℕ :=
  if v = 37744 then table0[i]?.getD 0 else table1[i]?.getD 0

theorem endpoints : (∑ i ∈ range 157, width 37744 i) = 960508550 ∧
    (∑ i ∈ range 157, width 38025 i) = 967630524 := by decide +kernel

theorem pointCheck : ∀ i ∈ range 157,
    ((width 37744 i : ℤ)^2 + 10000000000*((i : ℤ)-78)^2 ≤ 40246^2*37744) ∧
    ((width 38025 i : ℤ)^2 + 10000000000*((i : ℤ)-78)^2 ≤ 40246^2*38025) := by
  decide +kernel

def chord (v : ℝ) (i : ℕ) : ℝ :=
  ((38025-v)*width 37744 i+(v-37744)*width 38025 i)/28100000

theorem chord_bound (v : ℝ) (hl : 37744 ≤ v) (hu : v ≤ 38025)
    (i : ℕ) (hi : i ∈ range 157) :
    (chord v i)^2 + ((i : ℝ)-78)^2 ≤ (40246/100000 : ℝ)^2*v := by
  obtain ⟨ha,hb⟩ := pointCheck i hi
  have ha' := (Int.cast_le (R := ℝ)).mpr ha
  have hb' := (Int.cast_le (R := ℝ)).mpr hb
  push_cast at ha' hb'
  have h1 := mul_le_mul_of_nonneg_left ha' (sub_nonneg.mpr hu)
  have h2 := mul_le_mul_of_nonneg_left hb' (sub_nonneg.mpr hl)
  have h3 := mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl))
    (sq_nonneg ((width 37744 i : ℝ)-width 38025 i))
  unfold chord
  ring_nf at h1 h2 h3 ⊢
  linarith only [h1,h2,h3]

theorem chord_total (v : ℝ) (hl : 37744 ≤ v) (hu : v ≤ 38025) :
    (508929/1000000 : ℝ)*v^2 ≤ ∑ i ∈ range 157, (2*(v*chord v i)-1) := by
  have ha : (∑ i ∈ range 157, (width 37744 i : ℝ)) = 960508550 := by
    exact_mod_cast endpoints.1
  have hb : (∑ i ∈ range 157, (width 38025 i : ℝ)) = 967630524 := by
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

theorem count_lower_195 (D : Nat) (hD : 1424609536 ≤ D) (hmax : D < 195^4) :
    (508929/1000000 : Real)*(D : Real) ≤ ((ellipsePairs D (radius195 D)).card : Real) := by
  let t := fourthRoot D
  let v := t^2
  have ht : 194 ≤ t := Phase485.fourthRoot_ge_194 D hD
  have hd : v^2 = (D : ℝ) := by
    change (fourthRoot D ^ 2)^2 = _
    rw [← pow_mul]
    exact (fourthRoot_identities D).2.2
  have hl : 37744 ≤ v := by
    have hh : (1424609536 : ℝ) ≤ D := by exact_mod_cast hD
    have hv : 0 ≤ v := sq_nonneg t
    by_contra! h
    have hp := mul_pos (sub_pos.mpr h) (show 0 < 37744 + v by linarith)
    nlinarith only [hh,hd,hp]
  have hu : v ≤ 38025 := by
    have hh : (D : ℝ) < 1445900625 := by exact_mod_cast (show D < 1445900625 by omega)
    nlinarith
  have hr : (40246/100000 : ℝ)*t^3 ≤ radius195 D := by
    unfold radius195
    change (40246/100000 : ℝ)*fourthRoot D^3 ≤ _
    exact Nat.le_ceil ((40246/100000 : ℝ)*fourthRoot D^3)
  have hr2 := pow_le_pow_left₀ (show 0 ≤ (40246/100000 : ℝ)*t^3 by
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
    have hrv : (40246/100000 : ℝ)^2*v^3 ≤ (radius195 D : ℝ)^2 := by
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
theorem count_capacity_195 (D : Nat) (hD : 1424609536 ≤ D) (hmax : D < 195^4) :
    2*R D+Phase485.S28 D < (ellipsePairs D (radius195 D)).card ∧
    (ellipsePairs D (radius195 D)).card ≤ 58*Phase485.S28 D := by
  let C := (ellipsePairs D (radius195 D)).card
  have hD0 : 0 < D := by omega
  have hDp : (0 : Real) < D := by exact_mod_cast hD0
  have hlo := count_lower_195 D hD hmax
  have hupper := (ellipsePairs_card_le_padded_upper_count D D (radius195 D)
    (ellipseVerticalBound D (radius195 D)) hD0 le_rfl le_rfl).trans
      (count_le_sharp_195 D hD)
  have hrnat : 4*R D ≤ D := by unfold R envelopeR; omega
  have hsnat : 28*Phase485.S28 D ≤ R D := by unfold Phase485.S28; omega
  have hr : (4 : Real)*(R D : Real) ≤ D := by exact_mod_cast hrnat
  have hs : (28 : Real)*(Phase485.S28 D : Real) ≤ R D := by exact_mod_cast hsnat
  have hfloor : D ≤ 112*Phase485.S28 D+111 := by unfold Phase485.S28 R envelopeR; omega
  have hf : (D : Real) ≤ 112*(Phase485.S28 D : Real)+111 := by exact_mod_cast hfloor
  have hS0 := (stronger_dimensions_195 D hD).1
  have hS : (12719728 : Real) ≤ Phase485.S28 D := by exact_mod_cast hS0
  have hlt : (2 : Real)*(R D : Real)+(Phase485.S28 D : Real) < (C : Real) := by
    dsimp [C]
    linarith only [hlo,hr,hs,hDp]
  have hle : (C : Real) ≤ 58*(Phase485.S28 D : Real) := by
    dsimp [C]
    linarith only [hupper,hf,hS]
  exact ⟨by exact_mod_cast hlt,by exact_mod_cast hle⟩

/-- The actual aspect-28 integer trace Gram is positive on the wider
geometry domain, with no class-number-one assumption. -/
theorem gram_pos_195 (D : Nat) (hD : 1424609536 ≤ D) (hmax : D < 195^4) :
    0 < (integerRectangularTraceGram
      (ellipsePairs D (radius195 D)) D (Phase485.S28 D) (R D) (Phase485.S28 D)).det := by
  have hc := (count_capacity_195 D hD hmax).1
  exact ellipseIntegerTraceGram_det_pos_of_count
    D (radius195 D) (Phase485.S28 D) (R D) (Phase485.S28 D)
    (by omega)
    (by change 1 ≤ D/4; omega)
    (by change 1 ≤ D/4/28; omega)
    le_rfl
    (by omega)



end
end TenthDiscriminant.Phase490

namespace TenthDiscriminant.Phase490
open TenthDiscriminant FirstCertificate
open scoped BigOperators Classical
set_option autoImplicit false
noncomputable section

/-- One actual source chart: R=floor(D/4), S=floor(R/28),
rho=ceil(.40246*D^(3/4)). No old aspect-25 observable is substituted. -/
def originalSourceValue (D : Nat) : Real :=
  Real.log ((integerRectangularTraceGram
    (ellipsePairs D (Phase490.radius195 D)) D
    (Phase485.S28 D) (Tuned.R D) (Phase485.S28 D)).det : Real) /
      comparisonScale (Tuned.R D) (Phase485.S28 D)

theorem thin_original_gram_upper_195 (D : Nat) (hD : 1424609536 ≤ D) (hmax : D < 195^4) :
    originalSourceValue D ≤
      (89/112 : Real)*Real.log D-104748/100000-2438/100000 := by
  unfold originalSourceValue
  obtain ⟨hs,hr,h28,hK,hrho,hrhoS⟩ := Phase490.stronger_dimensions_195 D hD
  have hD0 : 0 < D := by omega
  have hcount := (Phase490.count_capacity_195 D hD hmax).1
  have hcard : 2*(Tuned.R D-1)+(Phase485.S28 D-1) <
      (ellipsePairs D (Phase490.radius195 D)).card := by omega
  have hRrho := (Phase490.radius_guards_195 D hD).2
  have hn := ellipsePairs_card_le_padded_upper_count D D (Phase490.radius195 D)
    (ellipseVerticalBound D (Phase490.radius195 D)) hD0 le_rfl le_rfl
  have hn' := hn.trans (Phase490.count_le_195 D hD)
  have hnpos : 0 < 4*(D : Real) := by
    have hDpos : (0 : Real) < D := by exact_mod_cast hD0
    positivity
  have hbound (q : Int × Int) (hq : q ∈ ellipsePairs D (Phase490.radius195 D)) :
      ‖pairEval D q‖ ≤ Phase490.radius195 D := by
    apply ellipsePoint_norm_le D (Phase490.radius195 D) hD0
    exact Finset.mem_image.mpr ⟨q,hq,rfl⟩
  have hupper := Phase484.normalized_original_gram_upper
    (ellipsePairs D (Phase490.radius195 D)) D (Tuned.R D) (Phase485.S28 D)
    (Phase490.radius195 D) (4*(D : Real))
    hD0 hs h28 hK hrho hrhoS hRrho hcard hnpos hn' hbound
  linarith only [hupper,Phase490.normalized_upper_195 D hD]

theorem original_source_corrected_lower_195
    (D : Nat) (hD : 1424609536 ≤ D) (hmax : D < 195^4)
    [Fact ((D : Int)%4=3)] (hsq : Squarefree D)
    (hc : NumberField.classNumber (QuadraticField (((D : Int)+1)/4)) = 1) :
    (999997/1000000 : Real)*Real.log D-593066/100000+
      9189/100000+22793/100000+693147/4000000+
      1681/100000+1243/100000+8230/1000000 ≤ originalSourceValue D := by
  unfold originalSourceValue
  obtain ⟨hs,hr,h28,hK,hrho,hrhoS⟩ := Phase490.stronger_dimensions_195 D hD
  obtain ⟨hcount,hCS⟩ := Phase490.count_capacity_195 D hD hmax
  have hC : 0 < (ellipsePairs D (Phase490.radius195 D)).card := by omega
  have hRC : Tuned.R D ≤ (ellipsePairs D (Phase490.radius195 D)).card := by omega
  have hselect := Nat.mul_le_mul_right (Phase485.S28 D) hRC
  have hpositive := Phase490.gram_pos_195 D hD hmax
  have hlogR := (Phase485.log_R_bounds_sharp_195 D hD).1
  have hlogD := Phase490.log_floor_from_195 D hD
  have hlog : 2 ≤ Real.log (Tuned.R D) := by linarith only [hlogR,hlogD]
  have hsource := Phase483.original_source_lower D (Phase490.radius195 D)
    (Tuned.R D) (Phase485.S28 D) hsq hc (by omega)
    (Tuned.strict_inertness D) hr (by omega) h28 hK hlog hC hselect hCS hpositive
  have htwo := Phase408.log_two_sharp.1
  linarith only [hsource,hlogR,htwo]

end
end TenthDiscriminant.Phase490


#audit_namespace TenthDiscriminant.Phase490
