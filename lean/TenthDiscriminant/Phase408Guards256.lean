import TenthDiscriminant.Phase364Field301Candidate
import TenthDiscriminant.LogEnclosure

/-! Phase408: uniform guards, independently rebuilt at 256^4. Research candidate. -/

namespace TenthDiscriminant.Phase408
set_option autoImplicit false
noncomputable section

theorem log_two_sharp :
    (693147/1000000 : Real) ≤ Real.log 2 ∧
    Real.log 2 ≤ (693148/1000000 : Real) := by
  have hc : checkPositiveLogBounds 8 2 1 (693147/1000000) (693148/1000000) = true := by
    norm_num [checkPositiveLogBounds, binaryLogLowerRat,
      binaryLogUpperRat, oddLogPrefixRat, oddLogRemainderRat, Finset.sum_range_succ]
  have h := checkPositiveLogBounds_sound 8 2 1 (693147/1000000) (693148/1000000) hc
  norm_num at h
  constructor
  · linarith only [h.1]
  · linarith only [h.2]

theorem log_radius256_factor :
    Real.log (405001/1000000 : Real) ≤ -90386/100000 := by
  have hc : checkPositiveLogBounds 8 (1000000/405001) 1
      (90386/100000) (90387/100000) = true := by
    norm_num [checkPositiveLogBounds, binaryLogLowerRat,
      binaryLogUpperRat, oddLogPrefixRat, oddLogRemainderRat, Finset.sum_range_succ]
  have h := checkPositiveLogBounds_sound 8 (1000000/405001) 1
      (90386/100000) (90387/100000) hc
  push_cast at h
  have he : (405001/1000000 : Real) = (1000000/405001 : Real)⁻¹ := by norm_num
  rw [he, Real.log_inv]
  linarith [h.1]

theorem log_floor_from_256 (D : Nat) (hD : (256 : Nat)^4 ≤ D) :
    (22180704/1000000 : Real) ≤ Real.log (D : Real) := by
  have hp : (0 : Real) < (((256 : Nat)^4 : Nat) : Real) := by norm_num
  have hcast : (((256 : Nat)^4 : Nat) : Real) ≤ (D : Real) := by exact_mod_cast hD
  have h := Real.log_le_log hp hcast
  have he : (((256 : Nat)^4 : Nat) : Real) = (2 : Real)^32 := by norm_num
  rw [he, Real.log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h, log_two_sharp.1]

end
end TenthDiscriminant.Phase408

namespace TenthDiscriminant.FirstCertificate.Tuned
open TenthDiscriminant.Phase408
open TenthDiscriminant.RadialCutoff
set_option autoImplicit false
noncomputable section

/-- The new source radius; all other source dimensions are unchanged. -/
def radius256 (D : Nat) : Nat := ⌈(81/200 : Real)*fourthRoot D^3⌉₊

theorem dimensions_256 (D : Nat) (hD : (256 : Nat)^4 ≤ D) :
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

theorem aspect_ratio_sharp_256 (D : Nat) (hD : (256 : Nat)^4 ≤ D) :
    (R D : Real) ≤ (250001/10000 : Real)*S D := by
  have hd := dimensions_256 D hD
  have hfloor : R D ≤ 25*S D+24 := by unfold S; omega
  have hnat : 10000*R D ≤ 250001*S D := by omega
  have h : (10000 : Real)*R D ≤ 250001*S D := by exact_mod_cast hnat
  linarith

theorem log_R_bounds_sharp_256 (D : Nat) (hD : (256 : Nat)^4 ≤ D) :
    Real.log D-13863/10000 ≤ Real.log (R D) ∧
    Real.log (R D) ≤ Real.log D-13862/10000 := by
  have hd := dimensions_256 D hD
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

theorem fourthRoot_ge_256 (D : Nat) (hD : (256 : Nat)^4 ≤ D) :
    (256 : Real) ≤ fourthRoot D := by
  unfold fourthRoot
  apply Real.le_sqrt_of_sq_le
  apply Real.le_sqrt_of_sq_le
  exact_mod_cast (show (256 : Nat)^2^2 ≤ D by omega)

theorem radius_upper_256 (D : Nat) (hD : (256 : Nat)^4 ≤ D) :
    (radius256 D : Real) ≤ (405001/1000000 : Real)*fourthRoot D^3 := by
  have ht := fourthRoot_ge_256 D hD
  have hc : (256 : Real)^3 ≤ fourthRoot D^3 :=
    pow_le_pow_left₀ (by norm_num) ht 3
  have hceil : (radius256 D : Real) < (81/200 : Real)*fourthRoot D^3+1 := by
    unfold radius256
    exact Nat.ceil_lt_add_one (by positivity)
  nlinarith only [hc,hceil]

theorem R_ge_63999_cubes_256 (D : Nat) (hD : (256 : Nat)^4 ≤ D) :
    (63999/1000 : Real)*fourthRoot D^3 ≤ R D := by
  have hi := fourthRoot_identities D
  have ht := fourthRoot_ge_256 D hD
  have hc : (256 : Real)^3 ≤ fourthRoot D^3 :=
    pow_le_pow_left₀ (by norm_num) ht 3
  have hgap : (4/1000 : Real) ≤ fourthRoot D-4*(63999/1000 : Real) := by linarith
  have hm := mul_le_mul_of_nonneg_right hgap (pow_nonneg hi.1 3)
  have hfloor : D ≤ 4*R D+3 := by unfold R envelopeR; omega
  have hf : (D : Real) ≤ 4*(R D : Real)+3 := by exact_mod_cast hfloor
  rw [← hi.2.2] at hf
  nlinarith only [hf,hm,hc]

theorem radius_guards_256 (D : Nat) (hD : (256 : Nat)^4 ≤ D) :
    10 ≤ radius256 D ∧ radius256 D < R D := by
  have ht := fourthRoot_ge_256 D hD
  have hc : (256 : Real)^3 ≤ fourthRoot D^3 :=
    pow_le_pow_left₀ (by norm_num) ht 3
  have hlo : (81/200 : Real)*fourthRoot D^3 ≤ (radius256 D : Real) := by
    unfold radius256
    exact Nat.le_ceil _
  have hu := radius_upper_256 D hD
  have hR := R_ge_63999_cubes_256 D hD
  have h10 : (10 : Real) ≤ radius256 D := by nlinarith only [hlo,hc]
  have hlt : (radius256 D : Real) < R D := by nlinarith only [hu,hR,hc]
  exact ⟨by exact_mod_cast h10, by exact_mod_cast hlt⟩

theorem log_radius_upper_256 (D : Nat) (hD : (256 : Nat)^4 ≤ D) :
    Real.log (radius256 D) ≤ (3/4 : Real)*Real.log D-90386/100000 := by
  have hi := fourthRoot_identities D
  have ht := fourthRoot_ge_256 D hD
  have htpos : 0 < fourthRoot D := by linarith
  have hthin : (0 : Real) < radius256 D := by
    exact_mod_cast (show 0 < radius256 D by
      have h := (radius_guards_256 D hD).1
      omega)
  have h := Real.log_le_log hthin (radius_upper_256 D hD)
  rw [Real.log_mul (by norm_num : (405001/1000000 : Real) ≠ 0)
      (pow_ne_zero _ htpos.ne'),Real.log_pow] at h
  have hroot : 4*Real.log (fourthRoot D) = Real.log D := by
    have hh := congrArg Real.log hi.2.2
    rw [Real.log_pow] at hh
    simpa only [Nat.cast_ofNat] using hh
  norm_num only [Nat.cast_ofNat] at h
  linarith [log_radius256_factor]

theorem log_over_R_sharp_256 (D : Nat) (hD : (256 : Nat)^4 ≤ D) :
    Real.log D/(R D : Real) ≤ 1/1000000 := by
  have hi := fourthRoot_identities D
  have ht := fourthRoot_ge_256 D hD
  have htpos : 0 < fourthRoot D := by linarith
  have hR := R_ge_63999_cubes_256 D hD
  have hRp : (0 : Real) < R D := by
    have hd := dimensions_256 D hD
    exact_mod_cast (show 0 < R D by omega)
  have h2 : (256 : Real)^2 ≤ fourthRoot D^2 :=
    pow_le_pow_left₀ (by norm_num) ht 2
  have hsq : (4 : Real) ≤ (63999/1000000000 : Real)*fourthRoot D^2 := by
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

#print axioms TenthDiscriminant.Phase408.log_floor_from_256
#print axioms TenthDiscriminant.FirstCertificate.Tuned.log_R_bounds_sharp_256
#print axioms TenthDiscriminant.FirstCertificate.Tuned.log_radius_upper_256
#print axioms TenthDiscriminant.FirstCertificate.Tuned.log_over_R_sharp_256
