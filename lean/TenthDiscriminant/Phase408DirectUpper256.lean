import TenthDiscriminant.Phase408Geometry256
import TenthDiscriminant.TightRadialSaving

/-! Phase408: direct upper at the new source, not a transfer from an old radius. Research candidate. -/

namespace TenthDiscriminant.FirstCertificate.Tuned
open TenthDiscriminant.Phase408
set_option autoImplicit false
noncomputable section

/-- Padded upper count on the new source. The stronger 0.519D bound
is used for selection capacity; 4D is a safe upper input to Hadamard. -/
theorem count_le_sharp_256 (D : Nat) (hD : (256 : Nat)^4 ≤ D) :
    ellipsePaddedUpperCount D (radius256 D) (ellipseVerticalBound D (radius256 D)) ≤
      (519/1000 : Real)*(D : Real) := by
  let t := fourthRoot D
  let a : Real := 405001/1000000
  have hi := fourthRoot_identities D
  have ht : (256 : Real) ≤ t := fourthRoot_ge_256 D hD
  have htpos : 0 < t := by linarith
  have ht2 : 0 < t^2 := pow_pos htpos 2
  have hu : (radius256 D : Real) ≤ a*t^3 := radius_upper_256 D hD
  have hru : (radius256 D : Real)^2 ≤ (a*t^3)^2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hu 2
  have hpi : Real.pi ≤ (22/7 : Real) := by
    have h := Real.pi_lt_d20
    linarith
  have hp := mul_le_mul_of_nonneg_right hpi (sq_nonneg (radius256 D : Real))
  have hpi2 := mul_le_mul_of_nonneg_left hru (by norm_num : (0 : Real) ≤ 22/7)
  have hy : (ellipseVerticalBound D (radius256 D) : Real) ≤
      (radius256 D : Real)/Real.sqrt D := by
    unfold ellipseVerticalBound
    exact Nat.floor_le (by positivity)
  have hsqrt : Real.sqrt D = t^2 := hi.2.1.symm
  rw [hsqrt] at hy
  have hy2 := (le_div_iff₀ ht2).mp hy
  have ht6 : t^4*t^2=t^6 := by ring
  have hd : (D : Real)=t^4 := hi.2.2.symm
  have hsmall1 : 256*t^5 ≤ t^6 := by
    have h := mul_le_mul_of_nonneg_right ht (pow_nonneg htpos.le 5)
    nlinarith only [h]
  have hsmall3 : (256 : Real)^3*t^3 ≤ t^6 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : Real) ≤ 256) ht 3
    have hm := mul_le_mul_of_nonneg_right h (pow_nonneg htpos.le 3)
    nlinarith only [hm]
  have hsmall4 : (256 : Real)^4*t^2 ≤ t^6 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : Real) ≤ 256) ht 4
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

theorem count_le_256 (D : Nat) (hD : (256 : Nat)^4 ≤ D) :
    ellipsePaddedUpperCount D (radius256 D) (ellipseVerticalBound D (radius256 D)) ≤
      4*(D : Real) := by
  have h := count_le_sharp_256 D hD
  have hD0 : (0 : Real) ≤ D := by exact_mod_cast Nat.zero_le D
  linarith only [h,hD0]

theorem log_ratio_bounds_256 (D : Nat) (hD : (256 : Nat)^4 ≤ D) :
    0 ≤ Real.log ((R D : Real)/radius256 D) ∧
    Real.log ((R D : Real)/radius256 D) ≤ Real.log D := by
  have hthin : 0 < radius256 D := by
    have h := (radius_guards_256 D hD).1
    omega
  have hr := (radius_guards_256 D hD).2
  have hp : (0 : Real) < radius256 D := by exact_mod_cast hthin
  have hRp : (0 : Real) < R D := by exact_mod_cast (lt_trans hthin hr)
  have hlr := (log_R_bounds_sharp_256 D hD).2
  have hlp : 0 ≤ Real.log (radius256 D) :=
    Real.log_nonneg (by exact_mod_cast hthin)
  have hratio : (1 : Real) ≤ (R D : Real)/radius256 D := by
    apply (le_div_iff₀ hp).2
    simpa only [one_mul] using
      (show (radius256 D : Real) ≤ R D by exact_mod_cast hr.le)
  refine ⟨Real.log_nonneg hratio,?_⟩
  rw [Real.log_div hRp.ne' hp.ne']
  linarith

theorem count_log_error_256 (D : Nat) (hD : (256 : Nat)^4 ≤ D) :
    Real.log (2*(4*(D : Real))*S D)/(R D : Real) ≤ 3/1000000 := by
  have hd := dimensions_256 D hD
  have hr : (0 : Real) < R D := by
    exact_mod_cast (show 0 < R D by omega)
  have hs : (0 : Real) < S D := by
    exact_mod_cast (show 0 < S D by omega)
  have hdp : (0 : Real) < D := by exact_mod_cast (show 0 < D by omega)
  have hS : (S D : Real) ≤ D := by
    linarith [hd.2.2.2.2.2.1,hd.2.2.2.2.2.2]
  have harg : 2*(4*(D : Real))*S D ≤ 8*(D : Real)^2 := by
    nlinarith [mul_le_mul_of_nonneg_left hS hdp.le]
  have hl := Real.log_le_log
    (by positivity : 0 < 2*(4*(D : Real))*S D) harg
  rw [Real.log_mul (by norm_num : (8 : Real) ≠ 0)
    (pow_ne_zero _ hdp.ne'),Real.log_pow] at hl
  have h8 : Real.log (8 : Real) ≤ 3 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : Real) < 2)
    have he : (8 : Real)=2^3 := by norm_num
    rw [he,Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith
  have hlog := (div_le_iff₀ hr).mp (log_over_R_sharp_256 D hD)
  have hR : (100000000 : Real) ≤ R D := by exact_mod_cast hd.1
  apply (div_le_iff₀ hr).2
  norm_num only [Nat.cast_ofNat] at hl
  linarith only [hl,h8,hlog,hR]

theorem endpoint_error_256 (D : Nat) (hD : (256 : Nat)^4 ≤ D) :
    2*((S D : Real)-1)/(R D : Real)^2*
      (radius256 D+Real.log ((R D : Real)/radius256 D)) ≤ 51/100000 := by
  have hd := dimensions_256 D hD
  have hr : (0 : Real) < R D := by exact_mod_cast (show 0 < R D by omega)
  have hs : (0 : Real) ≤ (S D : Real)-1 := by
    have h : (500000 : Real) ≤ S D := by exact_mod_cast hd.2.1
    linarith
  have hratio := log_ratio_bounds_256 D hD
  have hu := radius_upper_256 D hD
  have hcube := R_ge_63999_cubes_256 D hD
  have hnonneg : 0 ≤ fourthRoot D^3 :=
    pow_nonneg (fourthRoot_identities D).1 3
  have hrad : (radius256 D : Real) ≤ (633/100000 : Real)*R D := by
    nlinarith only [hu,hcube,hnonneg]
  have hlog := (div_le_iff₀ hr).mp (log_over_R_sharp_256 D hD)
  have hc : 2*((S D : Real)-1) ≤ (2/25 : Real)*R D := by
    linarith [hd.2.2.2.2.2.2]
  have hpos : 0 ≤ (radius256 D : Real)+Real.log ((R D : Real)/radius256 D) :=
    add_nonneg (Nat.cast_nonneg _) hratio.1
  have hm := mul_le_mul_of_nonneg_right hc hpos
  have hsbound : (radius256 D : Real)+Real.log ((R D : Real)/radius256 D) ≤
      (6331/1000000 : Real)*R D := by linarith
  have he := mul_le_mul_of_nonneg_left hsbound hr.le
  have hdiv : 2*((S D : Real)-1)*
      (radius256 D+Real.log ((R D : Real)/radius256 D))/(R D : Real)^2 ≤
      51/100000 := by
    apply (div_le_iff₀ (sq_pos_of_pos hr)).2
    nlinarith only [hm,he,sq_nonneg (R D : Real)]
  convert hdiv using 1
  ring

theorem normalized_upper_256 (D : Nat) (hD : (256 : Nat)^4 ≤ D) :
    enderUpperB (R D) (S D) (S D) (radius256 D)
      (4*(D : Real))/comparisonScale (R D) (S D) ≤
      (4/5 : Real)*Real.log D-105808/100000 := by
  have hd := dimensions_256 D hD
  have hRn : 0 < R D := by omega
  have hSn : 1 ≤ S D := by omega
  have hr : (0 : Real) < R D := by exact_mod_cast hRn
  have hs : (0 : Real) ≤ S D := Nat.cast_nonneg _
  rw [upperB_normalized _ _ _ _ hRn hSn (by have h := (radius_guards_256 D hD).1; omega)]
  have hfirst := count_log_error_256 D hD
  have hend := endpoint_error_256 D hD
  have hu := TenthDiscriminant.Phase408.log_floor_from_256 D hD
  have hlogR := (log_R_bounds_sharp_256 D hD).2
  have hlogrho := log_radius_upper_256 D hD
  have hx : (S D : Real)/R D ≤ 1/25 :=
    (div_le_iff₀ hr).2 (by linarith [hd.2.2.2.2.2.2])
  have hx0 : (0 : Real) ≤ (S D : Real)/R D := by positivity
  have ha : 0 ≤ 1-(S D : Real)/R D := by linarith
  have hrad := mul_le_mul_of_nonneg_left hlogrho ha
  have hcoef : (0 : Real) ≤ 2*((S D : Real)-1)/R D := by
    apply div_nonneg _ hr.le
    have h : (1 : Real) ≤ S D := by exact_mod_cast hSn
    linarith
  have hRlog := mul_le_mul_of_nonneg_left
    (sub_le_sub_right hlogR 1) hcoef
  have hdrop : 2*((S D : Real)-1)/R D*
      (Real.log D-13862/10000-1) ≤
      2*((S D : Real)/R D)*(Real.log D-23862/10000) := by
    have he : 2*((S D : Real)-1)/R D ≤
        2*((S D : Real)/R D) := by
      apply (div_le_iff₀ hr).2
      field_simp
    have hm := mul_le_mul_of_nonneg_right he
      (show 0 ≤ Real.log D-23862/10000 by linarith)
    convert hm using 1
    ring
  have hmain := mul_le_mul_of_nonneg_right hx
      /- Direct thin-radius logarithm, rather than a padded radius saving. -/
    (show 0 ≤ (5/4 : Real)*Real.log D-386854/100000 by linarith)
  nlinarith only [hfirst,hend,hrad,hRlog,hdrop,hmain]

end
end TenthDiscriminant.FirstCertificate.Tuned

namespace TenthDiscriminant.Phase408
open TenthDiscriminant.FirstCertificate
open scoped BigOperators Classical
set_option autoImplicit false
noncomputable section

theorem thin_original_gram_upper_256 (D : Nat)
    (hD : (256 : Nat)^4 ≤ D) :
    Real.log ((integerRectangularTraceGram
      (ellipsePairs D (Tuned.radius256 D)) D
      (Tuned.S D) (Tuned.R D) (Tuned.S D)).det : Real) /
      comparisonScale (Tuned.R D) (Tuned.S D) ≤
      (4/5 : Real)*Real.log D-106958/100000 := by
  have hd := Tuned.dimensions_256 D hD
  have hS : 100 ≤ Tuned.S D := by omega
  have h25 : 25*Tuned.S D ≤ Tuned.R D := by unfold Tuned.S; omega
  have h26 : Tuned.R D ≤ 26*Tuned.S D := by unfold Tuned.S; omega
  have hD0 : 0 < D := by omega
  have hcard := Tuned.radius256_interpolation_count D hD
  obtain ⟨h10,hRrho⟩ := Tuned.radius_guards_256 D hD
  have hn := ellipsePairs_card_le_padded_upper_count D D (Tuned.radius256 D)
    (ellipseVerticalBound D (Tuned.radius256 D)) hD0 le_rfl le_rfl
  have hn' := hn.trans (Tuned.count_le_256 D hD)
  have hnpos : 0 < 4*(D : Real) := by
    have hDpos : (0 : Real) < D := by exact_mod_cast hD0
    positivity
  have hbound (q : Int × Int)
      (hq : q ∈ ellipsePairs D (Tuned.radius256 D)) :
      ‖pairEval D q‖ ≤ Tuned.radius256 D := by
    apply ellipsePoint_norm_le D (Tuned.radius256 D) hD0
    exact Finset.mem_image.mpr ⟨q,hq,rfl⟩
  have hupper := TightRadialSaving.normalized_integer_upper_tight
    (ellipsePairs D (Tuned.radius256 D)) D (Tuned.R D) (Tuned.S D)
    (Tuned.radius256 D) (4*(D : Real))
    hD0 hS h25 h26 h10 hRrho hcard hnpos hn' hbound
  linarith only [hupper,Tuned.normalized_upper_256 D hD]

end
end TenthDiscriminant.Phase408

#print axioms TenthDiscriminant.FirstCertificate.Tuned.normalized_upper_256
#print axioms TenthDiscriminant.Phase408.thin_original_gram_upper_256
