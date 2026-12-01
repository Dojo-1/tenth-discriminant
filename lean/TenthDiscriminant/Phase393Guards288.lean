import TenthDiscriminant.Phase364Field301Candidate
import TenthDiscriminant.LogEnclosure

/-! Phase393: direct original thin-Gram 288-domain guards.
Research candidate; NOT compiled in this round. Uses generic earlier
theorems, never a 301-domain inequality on a weaker hypothesis. -/

namespace TenthDiscriminant.Phase393
set_option autoImplicit false
noncomputable section

theorem log_288_enclosure :
    (56629/10000 : Real) ≤ Real.log 288 ∧
    Real.log 288 ≤ (56630/10000 : Real) := by
  have hc : checkPositiveLogBounds 8 288 8 (56629/10000) (56630/10000) = true := by
    norm_num [checkPositiveLogBounds, binaryLogLowerRat,
      binaryLogUpperRat, oddLogPrefixRat, oddLogRemainderRat, Finset.sum_range_succ]
  have h := checkPositiveLogBounds_sound 8 288 8 (56629/10000) (56630/10000) hc
  norm_num at h
  exact h

theorem log_287_enclosure :
    (56594/10000 : Real) ≤ Real.log 287 ∧
    Real.log 287 ≤ (56595/10000 : Real) := by
  have hc : checkPositiveLogBounds 8 287 8 (56594/10000) (56595/10000) = true := by
    norm_num [checkPositiveLogBounds, binaryLogLowerRat,
      binaryLogUpperRat, oddLogPrefixRat, oddLogRemainderRat, Finset.sum_range_succ]
  have h := checkPositiveLogBounds_sound 8 287 8 (56594/10000) (56595/10000) hc
  norm_num at h
  exact h

theorem log_two_sharp :
    (693147/1000000 : Real) ≤ Real.log 2 ∧
    Real.log 2 ≤ (693148/1000000 : Real) := by
  have hc : checkPositiveLogBounds 8 2 1 (693147/1000000) (693148/1000000) = true := by
    norm_num [checkPositiveLogBounds, binaryLogLowerRat,
      binaryLogUpperRat, oddLogPrefixRat, oddLogRemainderRat, Finset.sum_range_succ]
  have h := checkPositiveLogBounds_sound 8 2 1 (693147/1000000) (693148/1000000) hc
  norm_num at h
  exact h

theorem log_thin_factor :
    Real.log (440001/1000000 : Real) ≤ -8209/10000 := by
  have hc : checkPositiveLogBounds 8 (1000000/440001) 1
      (8209/10000) (8211/10000) = true := by
    norm_num [checkPositiveLogBounds, binaryLogLowerRat,
      binaryLogUpperRat, oddLogPrefixRat, oddLogRemainderRat, Finset.sum_range_succ]
  have h := (checkPositiveLogBounds_sound 8 (1000000/440001) 1
      (8209/10000) (8211/10000) hc).1
  have hh : (8209/10000 : Real) ≤ Real.log (1000000/440001 : Real) := by
    exact_mod_cast h
  rw [Real.log_div (by norm_num : (1000000 : Real) ≠ 0)
      (by norm_num : (440001 : Real) ≠ 0)] at hh
  rw [Real.log_div (by norm_num : (440001 : Real) ≠ 0)
      (by norm_num : (1000000 : Real) ≠ 0)]
  linarith

theorem log_floor_from_288 (D : Nat) (hD : (288 : Nat)^4 ≤ D) :
    (226516/10000 : Real) ≤ Real.log (D : Real) := by
  have hp : (0 : Real) < (((288 : Nat)^4 : Nat) : Real) := by norm_num
  have hcast : (((288 : Nat)^4 : Nat) : Real) ≤ (D : Real) := by exact_mod_cast hD
  have h := Real.log_le_log hp hcast
  rw [Nat.cast_pow, Real.log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith [log_288_enclosure.1]

end
end TenthDiscriminant.Phase393

namespace TenthDiscriminant.FirstCertificate.Tuned
open TenthDiscriminant.Phase393
open TenthDiscriminant.RadialCutoff
set_option autoImplicit false
noncomputable section

theorem dimensions_288 (D : Nat) (hD : (288 : Nat)^4 ≤ D) :
    100000000 ≤ R D ∧ 500000 ≤ S D ∧ 10*R D ≤ 251*S D ∧
    R D ≤ 10000*S D ∧ (D : Real)/5 ≤ R D ∧
    (R D : Real) ≤ (D : Real)/4 ∧ (S D : Real) ≤ (R D : Real)/25 := by
  have hlo : D ≤ 5*(D/4) := by omega
  have hhi : 4*(D/4) ≤ D := by omega
  have hs : 25*((D/4)/25) ≤ D/4 := by omega
  refine ⟨by unfold R envelopeR; omega, by unfold S R envelopeR; omega,
    by unfold S R envelopeR; omega, by unfold S R envelopeR; omega, ?_, ?_, ?_⟩
  · have h : (D : Real) ≤ 5*(D/4 : Nat) := by exact_mod_cast hlo
    change (D : Real)/5 ≤ (D/4 : Nat)
    linarith
  · have h : 4*((D/4 : Nat) : Real) ≤ D := by exact_mod_cast hhi
    change ((D/4 : Nat) : Real) ≤ (D : Real)/4
    linarith
  · have h : 25*(((D/4)/25 : Nat) : Real) ≤ (D/4 : Nat) := by exact_mod_cast hs
    change (((D/4)/25 : Nat) : Real) ≤ ((D/4 : Nat) : Real)/25
    linarith

theorem aspect_ratio_sharp_288 (D : Nat) (hD : (288 : Nat)^4 ≤ D) :
    (R D : Real) ≤ (250001/10000 : Real)*S D := by
  have hd := dimensions_288 D hD
  have hfloor : R D ≤ 25*S D+24 := by unfold S; omega
  have hnat : 10000*R D ≤ 250001*S D := by omega
  have h : (10000 : Real)*R D ≤ 250001*S D := by exact_mod_cast hnat
  linarith

theorem log_R_bounds_sharp_288 (D : Nat) (hD : (288 : Nat)^4 ≤ D) :
    Real.log D-13863/10000 ≤ Real.log (R D) ∧
    Real.log (R D) ≤ Real.log D-13862/10000 := by
  have hd := dimensions_288 D hD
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

theorem fourthRoot_ge_288 (D : Nat) (hD : (288 : Nat)^4 ≤ D) :
    (288 : Real) ≤ fourthRoot D := by
  unfold fourthRoot
  apply Real.le_sqrt_of_sq_le
  apply Real.le_sqrt_of_sq_le
  exact_mod_cast (show (288 : Nat)^2^2 ≤ D by omega)

theorem thin_upper_288 (D : Nat) (hD : (288 : Nat)^4 ≤ D) :
    (thinRadius D : Real) ≤ (440001/1000000 : Real)*fourthRoot D^3 := by
  have ht := fourthRoot_ge_288 D hD
  have hc : (288 : Real)^3 ≤ fourthRoot D^3 :=
    pow_le_pow_left₀ (by norm_num) ht 3
  have hceil : (thinRadius D : Real) < (11/25 : Real)*fourthRoot D^3+1 := by
    unfold thinRadius
    exact Nat.ceil_lt_add_one (by positivity)
  nlinarith only [hc,hceil]

theorem R_ge_seventy_cubes_288 (D : Nat) (hD : (288 : Nat)^4 ≤ D) :
    (70 : Real)*fourthRoot D^3 ≤ R D := by
  have hi := fourthRoot_identities D
  have ht := fourthRoot_ge_288 D hD
  have hcube : (288 : Real)^3 ≤ fourthRoot D^3 :=
    pow_le_pow_left₀ (by norm_num) ht 3
  have hgap : (1 : Real) ≤ fourthRoot D-280 := by linarith
  have hproduct := mul_le_mul_of_nonneg_right hgap (pow_nonneg hi.1 3)
  have h3 : (3 : Real) ≤ fourthRoot D^3 := by nlinarith only [hcube]
  have hfloor : D ≤ 4*R D+3 := by unfold R envelopeR; omega
  have hf : (D : Real) ≤ 4*(R D : Real)+3 := by exact_mod_cast hfloor
  rw [← hi.2.2] at hf
  nlinarith only [hf,hproduct,h3]

theorem thin_guards_288 (D : Nat) (hD : (288 : Nat)^4 ≤ D) :
    10 ≤ thinRadius D ∧ thinRadius D < R D := by
  have ht := fourthRoot_ge_288 D hD
  have hc : (288 : Real)^3 ≤ fourthRoot D^3 :=
    pow_le_pow_left₀ (by norm_num) ht 3
  have hlo : (11/25 : Real)*fourthRoot D^3 ≤ (thinRadius D : Real) := by
    unfold thinRadius
    exact Nat.le_ceil _
  have hu := thin_upper_288 D hD
  have hR := R_ge_seventy_cubes_288 D hD
  have h10 : (10 : Real) ≤ thinRadius D := by nlinarith only [hlo,hc]
  have hlt : (thinRadius D : Real) < R D := by nlinarith only [hu,hR,hc]
  exact ⟨by exact_mod_cast h10, by exact_mod_cast hlt⟩

theorem log_thin_upper_288 (D : Nat) (hD : (288 : Nat)^4 ≤ D) :
    Real.log (thinRadius D) ≤ (3/4 : Real)*Real.log D-8209/10000 := by
  have hi := fourthRoot_identities D
  have ht := fourthRoot_ge_288 D hD
  have htpos : 0 < fourthRoot D := by linarith
  have hthin : (0 : Real) < thinRadius D := by
    exact_mod_cast (show 0 < thinRadius D by
      have h := (thin_guards_288 D hD).1
      omega)
  have h := Real.log_le_log hthin (thin_upper_288 D hD)
  rw [Real.log_mul (by norm_num : (440001/1000000 : Real) ≠ 0)
      (pow_ne_zero _ htpos.ne'),Real.log_pow] at h
  have hroot : 4*Real.log (fourthRoot D) = Real.log D := by
    have hh := congrArg Real.log hi.2.2
    rw [Real.log_pow] at hh
    simpa only [Nat.cast_ofNat] using hh
  norm_num only [Nat.cast_ofNat] at h
  linarith [log_thin_factor]

theorem log_over_R_sharp_288 (D : Nat) (hD : (288 : Nat)^4 ≤ D) :
    Real.log D/(R D : Real) ≤ 1/1000000 := by
  have hi := fourthRoot_identities D
  have ht := fourthRoot_ge_288 D hD
  have htpos : 0 < fourthRoot D := by linarith
  have hR := R_ge_seventy_cubes_288 D hD
  have hRp : (0 : Real) < R D := by
    have hd := dimensions_288 D hD
    exact_mod_cast (show 0 < R D by omega)
  have h2 : (288 : Real)^2 ≤ fourthRoot D^2 :=
    pow_le_pow_left₀ (by norm_num) ht 2
  have hsq : (4 : Real) ≤ (70/1000000 : Real)*fourthRoot D^2 := by
    nlinarith only [h2]
  have hm := mul_le_mul_of_nonneg_right hsq htpos.le
  have hL := Real.log_le_sub_one_of_pos htpos
  have he : 4*Real.log (fourthRoot D) = Real.log D := by
    have hh := congrArg Real.log hi.2.2
    rw [Real.log_pow] at hh
    simpa only [Nat.cast_ofNat] using hh
  apply (div_le_iff₀ hRp).2
  nlinarith only [hL,he,hm,hR]

end
end TenthDiscriminant.FirstCertificate.Tuned

#print axioms TenthDiscriminant.Phase393.log_floor_from_288
#print axioms TenthDiscriminant.FirstCertificate.Tuned.log_R_bounds_sharp_288
#print axioms TenthDiscriminant.FirstCertificate.Tuned.log_thin_upper_288
#print axioms TenthDiscriminant.FirstCertificate.Tuned.log_over_R_sharp_288
