import TenthDiscriminant.Phase393Guards288
import TenthDiscriminant.TightRadialSaving
import TenthDiscriminant.Phase354OriginalGram14

/-! Phase393 direct analytic bound on the ORIGINAL thin sample, no
padded-radius-to-thin saving. A cardinality upper is not a new Gram.
Research candidate, exact-head Lean and independent review pending. -/

namespace TenthDiscriminant.FirstCertificate.Tuned
open TenthDiscriminant.Phase393
set_option autoImplicit false
noncomputable section

theorem count_le_288 (D : Nat) (hD : (288 : Nat)^4 ≤ D) :
    ellipsePaddedUpperCount D (thinRadius D) (ellipseVerticalBound D (thinRadius D)) ≤
      4*(D : Real) := by
  have hi := fourthRoot_identities D
  have ht := fourthRoot_ge_288 D hD
  have htpos : 0 < fourthRoot D := by linarith
  have hdpos : 0 < Real.sqrt (D : Real) := by
    rw [← hi.2.1]
    positivity
  have hu := thin_upper_288 D hD
  have hr0 : (0 : Real) ≤ thinRadius D := Nat.cast_nonneg _
  have hr : (thinRadius D : Real) ≤ (3/5 : Real)*fourthRoot D^3 := by
    nlinarith only [hu,pow_nonneg hi.1 3]
  have hrsq := pow_le_pow_left₀ hr0 hr 2
  have hpi := mul_le_mul_of_nonneg_right Real.pi_lt_four.le
    (sq_nonneg (thinRadius D : Real))
  have hf : ((ellipseVerticalBound D (thinRadius D) : Nat) : Real) ≤
      (thinRadius D : Real)/Real.sqrt D := by
    unfold ellipseVerticalBound
    exact Nat.floor_le (by positivity)
  have hfm := (le_div_iff₀ hdpos).mp hf
  have haxis := mul_le_mul_of_nonneg_right hr (sq_nonneg (fourthRoot D))
  have hp3 : fourthRoot D^3 ≤ fourthRoot D^6 :=
    pow_le_pow_right₀ (by linarith) (by decide)
  have hp2 : fourthRoot D^2 ≤ fourthRoot D^6 :=
    pow_le_pow_right₀ (by linarith) (by decide)
  have hp5 : 288*fourthRoot D^5 ≤ fourthRoot D^6 := by
    have h := mul_le_mul_of_nonneg_right
      (show (288 : Real) ≤ fourthRoot D by linarith) (pow_nonneg hi.1 5)
    nlinarith only [h]
  unfold ellipsePaddedUpperCount
  push_cast
  apply (mul_le_mul_iff_of_pos_right hdpos).mp
  rw [add_mul,add_mul,div_mul_cancel₀ _ hdpos.ne']
  rw [← hi.2.1] at hfm ⊢
  rw [← hi.2.2]
  nlinarith only [hfm,hpi,hrsq,haxis,hr,hp3,hp2,hp5]

theorem log_ratio_bounds_288 (D : Nat) (hD : (288 : Nat)^4 ≤ D) :
    0 ≤ Real.log ((R D : Real)/thinRadius D) ∧
    Real.log ((R D : Real)/thinRadius D) ≤ Real.log D := by
  have hthin : 0 < thinRadius D := by
    have h := (thin_guards_288 D hD).1
    omega
  have hr := (thin_guards_288 D hD).2
  have hp : (0 : Real) < thinRadius D := by exact_mod_cast hthin
  have hRp : (0 : Real) < R D := by exact_mod_cast (lt_trans hthin hr)
  have hlr := (log_R_bounds_sharp_288 D hD).2
  have hlp : 0 ≤ Real.log (thinRadius D) :=
    Real.log_nonneg (by exact_mod_cast hthin)
  have hratio : (1 : Real) ≤ (R D : Real)/thinRadius D := by
    apply (le_div_iff₀ hp).2
    simpa only [one_mul] using
      (show (thinRadius D : Real) ≤ R D by exact_mod_cast hr.le)
  refine ⟨Real.log_nonneg hratio,?_⟩
  rw [Real.log_div hRp.ne' hp.ne']
  linarith

theorem count_log_error_288 (D : Nat) (hD : (288 : Nat)^4 ≤ D) :
    Real.log (2*(4*(D : Real))*S D)/(R D : Real) ≤ 3/1000000 := by
  have hd := dimensions_288 D hD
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
  have hlog := (div_le_iff₀ hr).mp (log_over_R_sharp_288 D hD)
  have hR : (100000000 : Real) ≤ R D := by exact_mod_cast hd.1
  apply (div_le_iff₀ hr).2
  norm_num only [Nat.cast_ofNat] at hl
  linarith only [hl,h8,hlog,hR]

theorem endpoint_error_288 (D : Nat) (hD : (288 : Nat)^4 ≤ D) :
    2*((S D : Real)-1)/(R D : Real)^2*
      (thinRadius D+Real.log ((R D : Real)/thinRadius D)) ≤ 51/100000 := by
  have hd := dimensions_288 D hD
  have hr : (0 : Real) < R D := by exact_mod_cast (show 0 < R D by omega)
  have hs : (0 : Real) ≤ (S D : Real)-1 := by
    have h : (500000 : Real) ≤ S D := by exact_mod_cast hd.2.1
    linarith
  have hratio := log_ratio_bounds_288 D hD
  have hu := thin_upper_288 D hD
  have hcube := R_ge_seventy_cubes_288 D hD
  have hnonneg : 0 ≤ fourthRoot D^3 :=
    pow_nonneg (fourthRoot_identities D).1 3
  have hrad : (thinRadius D : Real) ≤ (63/10000 : Real)*R D := by
    nlinarith only [hu,hcube,hnonneg]
  have hlog := (div_le_iff₀ hr).mp (log_over_R_sharp_288 D hD)
  have hc : 2*((S D : Real)-1) ≤ (2/25 : Real)*R D := by
    linarith [hd.2.2.2.2.2.2]
  have hpos : 0 ≤ (thinRadius D : Real)+Real.log ((R D : Real)/thinRadius D) :=
    add_nonneg (Nat.cast_nonneg _) hratio.1
  have hm := mul_le_mul_of_nonneg_right hc hpos
  have hsbound : (thinRadius D : Real)+Real.log ((R D : Real)/thinRadius D) ≤
      (6301/1000000 : Real)*R D := by linarith
  have he := mul_le_mul_of_nonneg_left hsbound hr.le
  have hdiv : 2*((S D : Real)-1)*
      (thinRadius D+Real.log ((R D : Real)/thinRadius D))/(R D : Real)^2 ≤
      51/100000 := by
    apply (div_le_iff₀ (sq_pos_of_pos hr)).2
    nlinarith only [hm,he,sq_nonneg (R D : Real)]
  convert hdiv using 1
  ring

theorem normalized_upper_288 (D : Nat) (hD : (288 : Nat)^4 ≤ D) :
    enderUpperB (R D) (S D) (S D) (thinRadius D)
      (4*(D : Real))/comparisonScale (R D) (S D) ≤
      (4/5 : Real)*Real.log D-9784/10000 := by
  have hd := dimensions_288 D hD
  have hRn : 0 < R D := by omega
  have hSn : 1 ≤ S D := by omega
  have hr : (0 : Real) < R D := by exact_mod_cast hRn
  have hs : (0 : Real) ≤ S D := Nat.cast_nonneg _
  rw [upperB_normalized _ _ _ _ hRn hSn (by have h := (thin_guards_288 D hD).1; omega)]
  have hfirst := count_log_error_288 D hD
  have hend := endpoint_error_288 D hD
  have hu := TenthDiscriminant.Phase393.log_floor_from_288 D hD
  have hlogR := (log_R_bounds_sharp_288 D hD).2
  have hlogrho := log_thin_upper_288 D hD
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
    (show 0 ≤ (5/4 : Real)*Real.log D-39515/10000 by linarith)
  nlinarith only [hfirst,hend,hrad,hRlog,hdrop,hmain]

end
end TenthDiscriminant.FirstCertificate.Tuned

namespace TenthDiscriminant.Phase393
open TenthDiscriminant.FirstCertificate
open scoped BigOperators Classical
set_option autoImplicit false
noncomputable section

theorem thin_original_gram_upper_288 (D : Nat)
    (hD : (288 : Nat)^4 ≤ D) :
    Real.log ((integerRectangularTraceGram
      (ellipsePairs D (Tuned.thinRadius D)) D
      (Tuned.S D) (Tuned.R D) (Tuned.S D)).det : Real) /
      comparisonScale (Tuned.R D) (Tuned.S D) ≤
      (4/5 : Real)*Real.log D-9899/10000 := by
  have hd := Tuned.dimensions_288 D hD
  have hS : 100 ≤ Tuned.S D := by omega
  have h25 : 25*Tuned.S D ≤ Tuned.R D := by unfold Tuned.S; omega
  have h26 : Tuned.R D ≤ 26*Tuned.S D := by unfold Tuned.S; omega
  have hD0 : 0 < D := by omega
  have hcard := Tuned.thin_radius_interpolation_count_14 D (by omega)
  obtain ⟨h10,hRrho⟩ := Tuned.thin_guards_288 D hD
  have hn := ellipsePairs_card_le_padded_upper_count D D (Tuned.thinRadius D)
    (ellipseVerticalBound D (Tuned.thinRadius D)) hD0 le_rfl le_rfl
  have hn' := hn.trans (Tuned.count_le_288 D hD)
  have hnpos : 0 < 4*(D : Real) := by
    have hDpos : (0 : Real) < D := by exact_mod_cast hD0
    positivity
  have hbound (q : Int × Int)
      (hq : q ∈ ellipsePairs D (Tuned.thinRadius D)) :
      ‖pairEval D q‖ ≤ Tuned.thinRadius D := by
    apply ellipsePoint_norm_le D (Tuned.thinRadius D) hD0
    exact Finset.mem_image.mpr ⟨q,hq,rfl⟩
  have hupper := TightRadialSaving.normalized_integer_upper_tight
    (ellipsePairs D (Tuned.thinRadius D)) D (Tuned.R D) (Tuned.S D)
    (Tuned.thinRadius D) (4*(D : Real))
    hD0 hS h25 h26 h10 hRrho hcard hnpos hn' hbound
  linarith only [hupper,Tuned.normalized_upper_288 D hD]

end
end TenthDiscriminant.Phase393

#print axioms TenthDiscriminant.FirstCertificate.Tuned.normalized_upper_288
#print axioms TenthDiscriminant.Phase393.thin_original_gram_upper_288
