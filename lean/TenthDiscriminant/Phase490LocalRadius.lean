import TenthDiscriminant.Phase483Aspect28Lower
import TenthDiscriminant.Phase484Aspect28Geometry
import TenthDiscriminant.Phase485Aspect28Domain195

/-! Phase490. The narrower radius is used only on 37616² ≤ D < 195⁴.
The two endpoint tables certify a chord on that interval. The old
radius remains in use for larger D. Both charts share the same R and S. -/
namespace TenthDiscriminant.Phase490
open FirstCertificate FirstCertificate.Tuned Phase408 RadialCutoff
open scoped BigOperators Classical
set_option autoImplicit false
noncomputable section

theorem log_radius195_factor :
    Real.log (402493/1000000 : Real) ≤ -91007/100000 := by
  have hc : checkPositiveLogBounds 8 (1000000/402493) 1
      (91007/100000) (91010/100000) = true := by
    norm_num [checkPositiveLogBounds, binaryLogLowerRat,
      binaryLogUpperRat, oddLogPrefixRat, oddLogRemainderRat, Finset.sum_range_succ]
  have h := checkPositiveLogBounds_sound 8 (1000000/402493) 1
      (91007/100000) (91010/100000) hc
  push_cast at h
  have he : (402493/1000000 : Real) = (1000000/402493 : Real)⁻¹ := by norm_num
  rw [he, Real.log_inv]
  linarith [h.1]

theorem log_floor_from_195 (D : Nat) (hD : 1414963456 ≤ D) :
    (210703/10000 : Real) ≤ Real.log (D : Real) := by
  have hc : checkPositiveLogBounds 8 (1414963456 : Rat) 30
      (210703/10000) (210705/10000) = true := by
    norm_num [checkPositiveLogBounds,binaryLogLowerRat,binaryLogUpperRat,
      oddLogPrefixRat,oddLogRemainderRat,Finset.sum_range_succ]
  have h := checkPositiveLogBounds_sound 8 (1414963456 : Rat) 30
    (210703/10000) (210705/10000) hc
  norm_num at h
  have hn : (1414963456 : Nat) ≤ D := by omega
  have hR : (1414963456 : Real) ≤ D := by exact_mod_cast hn
  have hh := h.1.trans (Real.log_le_log (by norm_num) hR)
  linarith only [hh]


def radius195 (D : Nat) : Nat := ⌈(402492/1000000 : Real)*fourthRoot D^3⌉₊




theorem radius_upper_195 (D : Nat) (hD : 1414963456 ≤ D) :
    (radius195 D : Real) ≤ (402493/1000000 : Real)*fourthRoot D^3 := by
  have ht := Phase485.fourthRoot_ge_1939 D hD
  have hc : (1939/10 : Real)^3 ≤ fourthRoot D^3 :=
    pow_le_pow_left₀ (by norm_num) ht 3
  have hceil : (radius195 D : Real) < (402492/1000000 : Real)*fourthRoot D^3+1 := by
    unfold radius195
    exact Nat.ceil_lt_add_one (by positivity)
  nlinarith only [hc,hceil]


theorem radius_guards_195 (D : Nat) (hD : 1414963456 ≤ D) :
    10 ≤ radius195 D ∧ radius195 D < R D := by
  have ht := Phase485.fourthRoot_ge_1939 D hD
  have hc : (1939/10 : Real)^3 ≤ fourthRoot D^3 :=
    pow_le_pow_left₀ (by norm_num) ht 3
  have hlo : (402492/1000000 : Real)*fourthRoot D^3 ≤ (radius195 D : Real) := by
    unfold radius195
    exact Nat.le_ceil _
  have hu := radius_upper_195 D hD
  have hR := Phase485.R_ge_48474_cubes_195 D hD
  have h10 : (10 : Real) ≤ radius195 D := by nlinarith only [hlo,hc]
  have hlt : (radius195 D : Real) < R D := by nlinarith only [hu,hR,hc]
  exact ⟨by exact_mod_cast h10, by exact_mod_cast hlt⟩

theorem log_radius_upper_195 (D : Nat) (hD : 1414963456 ≤ D) :
    Real.log (radius195 D) ≤ (3/4 : Real)*Real.log D-91007/100000 := by
  have hi := fourthRoot_identities D
  have ht := Phase485.fourthRoot_ge_1939 D hD
  have htpos : 0 < fourthRoot D := by linarith
  have hthin : (0 : Real) < radius195 D := by
    exact_mod_cast (show 0 < radius195 D by
      have h := (radius_guards_195 D hD).1
      omega)
  have h := Real.log_le_log hthin (radius_upper_195 D hD)
  rw [Real.log_mul (by norm_num : (402493/1000000 : Real) ≠ 0)
      (pow_ne_zero _ htpos.ne'),Real.log_pow] at h
  have hroot : 4*Real.log (fourthRoot D) = Real.log D := by
    have hh := congrArg Real.log hi.2.2
    rw [Real.log_pow] at hh
    simpa only [Nat.cast_ofNat] using hh
  norm_num only [Nat.cast_ofNat] at h
  linarith [log_radius195_factor]


theorem stronger_dimensions_195 (D : Nat) (hD : 1414963456 ≤ D) :
    12633602 ≤ Phase485.S28 D ∧ 353740864 ≤ R D ∧
    28*Phase485.S28 D ≤ R D ∧ (R D : Real) ≤ (28000004/1000000 : Real)*Phase485.S28 D ∧
    1000 ≤ radius195 D ∧ 64*radius195 D ≤ 15*Phase485.S28 D := by
  have hs : 12633602 ≤ Phase485.S28 D := by unfold Phase485.S28 R envelopeR; omega
  have hr : 353740864 ≤ R D := by unfold R envelopeR; omega
  have h25 : 28*Phase485.S28 D ≤ R D := by unfold Phase485.S28; omega
  have hf : R D ≤ 28*Phase485.S28 D+27 := by unfold Phase485.S28; omega
  have hn : 1000000*R D ≤ 28000004*Phase485.S28 D := by omega
  have hnr : (1000000 : Real)*R D ≤ 28000004*Phase485.S28 D := by exact_mod_cast hn
  have hK : (R D : Real) ≤ (28000004/1000000 : Real)*Phase485.S28 D := by linarith
  let t := fourthRoot D
  have hi := fourthRoot_identities D
  have ht : (1939/10 : Real) ≤ t := Phase485.fourthRoot_ge_1939 D hD
  have ht3 : (1939/10 : Real)^3 ≤ t^3 := pow_le_pow_left₀ (by norm_num) ht 3
  have hlo : (402492/1000000 : Real)*t^3 ≤ (radius195 D : Real) := by
    unfold radius195
    exact Nat.le_ceil _
  have h1000 : (1000 : Real) ≤ radius195 D := by nlinarith only [hlo,ht3]
  have hceil : (radius195 D : Real) ≤ (402493/1000000 : Real)*t^3 :=
    radius_upper_195 D hD
  have hfloor : D ≤ 112*Phase485.S28 D+111 := by unfold Phase485.S28 R envelopeR; omega
  have hfloorR : (D : Real) ≤ 112*(Phase485.S28 D : Real)+111 := by exact_mod_cast hfloor
  have hgap : (1/5 : Real) ≤ 15*t/112-64*(402493/1000000 : Real) := by
    linarith only [ht]
  have hm := mul_le_mul_of_nonneg_right hgap (pow_nonneg (show 0 ≤ t by linarith) 3)
  have he : t^4 = (D : Real) := hi.2.2
  have hrad : (64 : Real)*radius195 D ≤ 15*Phase485.S28 D := by
    rw [← he] at hfloorR
    nlinarith only [hm,hceil,hfloorR,ht3]
  exact ⟨hs,hr,h25,hK,by exact_mod_cast h1000,by exact_mod_cast hrad⟩


theorem count_le_sharp_195 (D : Nat) (hD : 1414963456 ≤ D) :
    ellipsePaddedUpperCount D (radius195 D) (ellipseVerticalBound D (radius195 D)) ≤
      (513300/1000000 : Real)*(D : Real) := by
  let t := fourthRoot D
  let a : Real := 402493/1000000
  have hi := fourthRoot_identities D
  have ht : (1939/10 : Real) ≤ t := Phase485.fourthRoot_ge_1939 D hD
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

theorem count_le_195 (D : Nat) (hD : 1414963456 ≤ D) :
    ellipsePaddedUpperCount D (radius195 D) (ellipseVerticalBound D (radius195 D)) ≤
      4*(D : Real) := by
  have h := count_le_sharp_195 D hD
  have hD0 : (0 : Real) ≤ D := by exact_mod_cast Nat.zero_le D
  linarith only [h,hD0]

theorem log_ratio_bounds_195 (D : Nat) (hD : 1414963456 ≤ D) :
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


theorem endpoint_error_195 (D : Nat) (hD : 1414963456 ≤ D) :
    2*((Phase485.S28 D : Real)-1)/(R D : Real)^2*
      (radius195 D+Real.log ((R D : Real)/radius195 D)) ≤ 594/1000000 := by
  have hd := Phase485.dimensions_195 D hD
  have hr : (0 : Real) < R D := by exact_mod_cast (show 0 < R D by omega)
  have hs : (0 : Real) ≤ (Phase485.S28 D : Real)-1 := by
    have h : (500000 : Real) ≤ Phase485.S28 D := by exact_mod_cast hd.2.1
    linarith
  have hratio := log_ratio_bounds_195 D hD
  have hu := radius_upper_195 D hD
  have hcube := Phase485.R_ge_48474_cubes_195 D hD
  have hnonneg : 0 ≤ fourthRoot D^3 :=
    pow_nonneg (fourthRoot_identities D).1 3
  have hrad : (radius195 D : Real) ≤ (8307/1000000 : Real)*R D := by
    nlinarith only [hu,hcube,hnonneg]
  have hlog := (div_le_iff₀ hr).mp (Phase485.log_over_R_sharp_195 D hD)
  have hc : 2*((Phase485.S28 D : Real)-1) ≤ (2/28 : Real)*R D := by
    linarith [hd.2.2.2.2.2.2]
  have hpos : 0 ≤ (radius195 D : Real)+Real.log ((R D : Real)/radius195 D) :=
    add_nonneg (Nat.cast_nonneg _) hratio.1
  have hm := mul_le_mul_of_nonneg_right hc hpos
  have hsbound : (radius195 D : Real)+Real.log ((R D : Real)/radius195 D) ≤
      (8308/1000000 : Real)*R D := by linarith
  have he := mul_le_mul_of_nonneg_left hsbound hr.le
  have hdiv : 2*((Phase485.S28 D : Real)-1)*
      (radius195 D+Real.log ((R D : Real)/radius195 D))/(R D : Real)^2 ≤
      594/1000000 := by
    apply (div_le_iff₀ (sq_pos_of_pos hr)).2
    nlinarith only [hm,he,sq_nonneg (R D : Real)]
  convert hdiv using 1
  ring

theorem normalized_upper_195 (D : Nat) (hD : 1414963456 ≤ D) :
    enderUpperB (R D) (Phase485.S28 D) (Phase485.S28 D) (radius195 D)
      (4*(D : Real))/comparisonScale (R D) (Phase485.S28 D) ≤
      (89/112 : Real)*Real.log D-104741/100000 := by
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
    (show 0 ≤ (5/4 : Real)*Real.log D-386233/100000 by linarith)
  nlinarith only [hfirst,hend,hrad,hRlog,hdrop,hmain]



open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

def table0 : List ℕ := [
  3128075, 12836855, 17826521, 21651440, 24855278, 27654743, 30162640, 32446646, 34551191, 36507326, 38337773, 40059766, 41686746, 43229444, 44696586, 46095388, 47431897, 48711239, 49937809, 51115407, 52247343, 53336524, 54385520, 55396614, 56371844, 57313042, 58221858, 59099787, 59948184, 60768288, 61561228, 62328042, 63069682, 63787027, 64480887, 65152013, 65801100, 66428795, 67035698, 67622369, 68189330, 68737070, 69266044, 69776678, 70269373, 70744504, 71202421, 71643456, 72067918, 72476098, 72868270, 73244691, 73605603, 73951232, 74281793, 74597485, 74898497, 75185004, 75457172, 75715156, 75959099, 76189138, 76405398, 76607994, 76797036, 76972624, 77134848, 77283794, 77419537, 77542148, 77651689, 77748214, 77831772, 77902405, 77960149, 78005030, 78037073, 78056292, 78062698, 78056292, 78037073, 78005030, 77960149, 77902405, 77831772, 77748214, 77651689, 77542148, 77419537, 77283794, 77134848, 76972624, 76797036, 76607994, 76405398, 76189138, 75959099, 75715156, 75457172, 75185004, 74898497, 74597485, 74281793, 73951232, 73605603, 73244691, 72868270, 72476098, 72067918, 71643456, 71202421, 70744504, 70269373, 69776678, 69266044, 68737070, 68189330, 67622369, 67035698, 66428795, 65801100, 65152013, 64480887, 63787027, 63069682, 62328042, 61561228, 60768288, 59948184, 59099787, 58221858, 57313042, 56371844, 55396614, 54385520, 53336524, 52247343, 51115407, 49937809, 48711239, 47431897, 46095388, 44696586, 43229444, 41686746, 40059766, 38337773, 36507326, 34551191, 32446646, 30162640, 27654743, 24855278, 21651440, 17826521, 12836855, 3128075]

def table1 : List ℕ := [
  8720251, 15200091, 19597009, 23130991, 26154211, 28827812, 31241683, 33452096, 35497081, 37403780, 39192381, 40878390, 42474024, 43989121, 45431737, 46808575, 48125282, 49386665, 50596865, 51759470, 52877620, 53954080, 54991297, 55991452, 56956498, 57888192, 58788117, 59657713, 60498287, 61311033, 62097043, 62857320, 63592788, 64304298, 64992636, 65658531, 66302660, 66925651, 67528088, 68110518, 68673450, 69217358, 69742689, 70249859, 70739259, 71211254, 71666189, 72104388, 72526152, 72931767, 73321502, 73695608, 74054323, 74397868, 74726452, 75040274, 75339516, 75624353, 75894945, 76151446, 76393997, 76622730, 76837769, 77039228, 77227215, 77401826, 77563153, 77711278, 77846276, 77968216, 78077159, 78173158, 78256263, 78326513, 78383944, 78428583, 78460453, 78479569, 78485940, 78479569, 78460453, 78428583, 78383944, 78326513, 78256263, 78173158, 78077159, 77968216, 77846276, 77711278, 77563153, 77401826, 77227215, 77039228, 76837769, 76622730, 76393997, 76151446, 75894945, 75624353, 75339516, 75040274, 74726452, 74397868, 74054323, 73695608, 73321502, 72931767, 72526152, 72104388, 71666189, 71211254, 70739259, 70249859, 69742689, 69217358, 68673450, 68110518, 67528088, 66925651, 66302660, 65658531, 64992636, 64304298, 63592788, 62857320, 62097043, 61311033, 60498287, 59657713, 58788117, 57888192, 56956498, 55991452, 54991297, 53954080, 52877620, 51759470, 50596865, 49386665, 48125282, 46808575, 45431737, 43989121, 42474024, 40878390, 39192381, 37403780, 35497081, 33452096, 31241683, 28827812, 26154211, 23130991, 19597009, 15200091, 8720251]

def width (v i : ℕ) : ℕ :=
  if v = 37616 then table0[i]?.getD 0 else table1[i]?.getD 0

theorem endpoints : (∑ i ∈ range 157, width 37616 i) = 9571983998 ∧
    (∑ i ∈ range 157, width 38025 i) = 9677800578 := by decide +kernel

theorem pointCheck : ∀ i ∈ range 157,
    ((width 37616 i : ℤ)^2 + 1000000000000*((i : ℤ)-78)^2 ≤ 402492^2*37616) ∧
    ((width 38025 i : ℤ)^2 + 1000000000000*((i : ℤ)-78)^2 ≤ 402492^2*38025) := by
  decide +kernel

def chord (v : ℝ) (i : ℕ) : ℝ :=
  ((38025-v)*width 37616 i+(v-37616)*width 38025 i)/409000000

theorem chord_bound (v : ℝ) (hl : 37616 ≤ v) (hu : v ≤ 38025)
    (i : ℕ) (hi : i ∈ range 157) :
    (chord v i)^2 + ((i : ℝ)-78)^2 ≤ (402492/1000000 : ℝ)^2*v := by
  obtain ⟨ha,hb⟩ := pointCheck i hi
  have ha' := (Int.cast_le (R := ℝ)).mpr ha
  have hb' := (Int.cast_le (R := ℝ)).mpr hb
  push_cast at ha' hb'
  have h1 := mul_le_mul_of_nonneg_left ha' (sub_nonneg.mpr hu)
  have h2 := mul_le_mul_of_nonneg_left hb' (sub_nonneg.mpr hl)
  have h3 := mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl))
    (sq_nonneg ((width 37616 i : ℝ)-width 38025 i))
  unfold chord
  ring_nf at h1 h2 h3 ⊢
  linarith only [h1,h2,h3]

theorem chord_total (v : ℝ) (hl : 37616 ≤ v) (hu : v ≤ 38025) :
    (508929/1000000 : ℝ)*v^2 ≤ ∑ i ∈ range 157, (2*(v*chord v i)-1) := by
  have ha : (∑ i ∈ range 157, (width 37616 i : ℝ)) = 9571983998 := by
    exact_mod_cast endpoints.1
  have hb : (∑ i ∈ range 157, (width 38025 i : ℝ)) = 9677800578 := by
    exact_mod_cast endpoints.2
  simp only [chord, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
    ← Finset.mul_sum, ← Finset.sum_div, sum_add_distrib, ha, hb]
  push_cast
  nlinarith only [hl, hu, sq_nonneg (v-37616), mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]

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

theorem count_lower_195 (D : Nat) (hD : 1414963456 ≤ D) (hmax : D < 195^4) :
    (508929/1000000 : Real)*(D : Real) ≤ ((ellipsePairs D (radius195 D)).card : Real) := by
  let t := fourthRoot D
  let v := t^2
  have ht : (1939/10 : Real) ≤ t := Phase485.fourthRoot_ge_1939 D hD
  have hd : v^2 = (D : ℝ) := by
    change (fourthRoot D ^ 2)^2 = _
    rw [← pow_mul]
    exact (fourthRoot_identities D).2.2
  have hl : 37616 ≤ v := by
    have hh : (1414963456 : ℝ) ≤ D := by exact_mod_cast hD
    have hv : 0 ≤ v := sq_nonneg t
    by_contra! h
    have hp := mul_pos (sub_pos.mpr h) (show 0 < 37616 + v by linarith)
    nlinarith only [hh,hd,hp]
  have hu : v ≤ 38025 := by
    have hh : (D : ℝ) < 1445900625 := by exact_mod_cast (show D < 1445900625 by omega)
    nlinarith
  have hr : (402492/1000000 : ℝ)*t^3 ≤ radius195 D := by
    unfold radius195
    change (402492/1000000 : ℝ)*fourthRoot D^3 ≤ _
    exact Nat.le_ceil ((402492/1000000 : ℝ)*fourthRoot D^3)
  have hr2 := pow_le_pow_left₀ (show 0 ≤ (402492/1000000 : ℝ)*t^3 by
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
    have hrv : (402492/1000000 : ℝ)^2*v^3 ≤ (radius195 D : ℝ)^2 := by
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
theorem count_capacity_195 (D : Nat) (hD : 1414963456 ≤ D) (hmax : D < 195^4) :
    2*R D+Phase485.S28 D < (ellipsePairs D (radius195 D)).card ∧
    2*(ellipsePairs D (radius195 D)).card ≤ 115*Phase485.S28 D := by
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
  have hS : (12633602 : Real) ≤ Phase485.S28 D := by exact_mod_cast hS0
  have hlt : (2 : Real)*(R D : Real)+(Phase485.S28 D : Real) < (C : Real) := by
    dsimp [C]
    linarith only [hlo,hr,hs,hDp]
  have hle : 2*(C : Real) ≤ 115*(Phase485.S28 D : Real) := by
    dsimp [C]
    linarith only [hupper,hf,hS]
  exact ⟨by exact_mod_cast hlt,by exact_mod_cast hle⟩

/-- The actual aspect-28 integer trace Gram is positive on the wider
geometry domain, with no class-number-one assumption. -/
theorem gram_pos_195 (D : Nat) (hD : 1414963456 ≤ D) (hmax : D < 195^4) :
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
rho=ceil(.402492*D^(3/4)). No old aspect-25 observable is substituted. -/
def originalSourceValue (D : Nat) : Real :=
  Real.log ((integerRectangularTraceGram
    (ellipsePairs D (Phase490.radius195 D)) D
    (Phase485.S28 D) (Tuned.R D) (Phase485.S28 D)).det : Real) /
      comparisonScale (Tuned.R D) (Phase485.S28 D)

theorem thin_original_gram_upper_195 (D : Nat) (hD : 1414963456 ≤ D) (hmax : D < 195^4) :
    originalSourceValue D ≤
      (89/112 : Real)*Real.log D-104741/100000-25449/1000000 := by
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
    (D : Nat) (hD : 1414963456 ≤ D) (hmax : D < 195^4)
    [Fact ((D : Int)%4=3)] (hsq : Squarefree D)
    (hc : NumberField.classNumber (QuadraticField (((D : Int)+1)/4)) = 1) :
    (9999999/10000000 : Real)*Real.log D-593061/100000+
      9189/100000+22793/100000+693147/4000000+
      1681/100000+1254/100000+8370/1000000 ≤ originalSourceValue D := by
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
