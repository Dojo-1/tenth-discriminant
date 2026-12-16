import TenthDiscriminant.Phase452RetainedResidual

/-! The exact full-ramp residual admits a cubic profile with nonnegative
finite-size corrections. No new divisor and no field cutoff. -/
namespace TenthDiscriminant.Phase467
open FirstCertificate Phase408 Phase323 Phase259 Phase331
open scoped BigOperators Classical
set_option autoImplicit false
noncomputable section

/-- All six summands are nonnegative when S,p are positive and p*S<=R.
The equality itself uses only the full-ramp guard and positivity of p. -/
theorem full_ramp_residual_identity (R S p : Nat)
    (hp : 0 < p) (hfull : p*S ≤ R) :
    2*((valuationWeight R S p : Real)-uniformValuationLower R S p) =
      ((R : Real)-(p : Real)*S)^3/(3*(p : Real)^2)+
      (R : Real)*((S : Real)-1)+
      (R : Real)^2*((p : Real)-1)/(2*(p : Real)^2)+
      (R : Real)*(2*(S : Real)-1)/(2*(p : Real))+
      (p : Real)*S/3+(R : Real)/(6*(p : Real)^2) := by
  have hpR : (0 : Real) < p := by exact_mod_cast hp
  have hv := Phase448.valuationWeight_full_ramp R S p hp hfull
  have hv2 : 2*(valuationWeight R S p : Real) =
      (R : Real)*S*((S : Real)-1)-
      (p : Real)*S*((S : Real)-1)*((S : Real)+1)/3 := by
    nlinarith only [hv]
  rw [mul_sub,hv2]
  unfold uniformValuationLower triangularMass squareMass
  field_simp [hpR.ne'] <;> ring

/-- Discard only the nonnegative finite-size corrections. -/
theorem residual_cube_lower (R S p : Nat) (hS : 0 < S)
    (hp : 0 < p) (hfull : p*S ≤ R) :
    ((R : Real)-(p : Real)*S)^3/(3*(p : Real)^2) ≤
      2*((valuationWeight R S p : Real)-uniformValuationLower R S p) := by
  have hs : (1 : Real) ≤ S := by exact_mod_cast (show 1 ≤ S by omega)
  have hp1 : (1 : Real) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have h1 : 0 ≤ (R : Real)*((S : Real)-1) :=
    mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have h2 : 0 ≤ (R : Real)^2*((p : Real)-1)/(2*(p : Real)^2) :=
    div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by positivity)
  have h3 : 0 ≤ (R : Real)*(2*(S : Real)-1)/(2*(p : Real)) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (by positivity)
  have h4 : 0 ≤ (p : Real)*S/3 := by positivity
  have h5 : 0 ≤ (R : Real)/(6*(p : Real)^2) := by positivity
  rw [full_ramp_residual_identity R S p hp hfull]
  linarith only [h1,h2,h3,h4,h5]

/-- Monotonicity on the full-ramp side: (a-p)^3/a^2 =
(a-p)*(1-p/a)^2. No calculus or upper aspect cap. -/
theorem cubic_profile_mono (p a b : Real)
    (hp : 0 < p) (hpa : p ≤ a) (hab : a ≤ b) :
    (a-p)^3/(3*a^2*p^2) ≤ (b-p)^3/(3*b^2*p^2) := by
  have ha := hp.trans_le hpa
  have hb := ha.trans_le hab
  have hfrac : p/b ≤ p/a := by
    apply (div_le_div_iff₀ hb ha).2
    exact mul_le_mul_of_nonneg_left hab hp.le
  have ha0 : 0 ≤ 1-p/a := by
    apply sub_nonneg.mpr
    exact (div_le_iff₀ ha).2 (by simpa using hpa)
  have hsq := pow_le_pow_left₀ ha0 (sub_le_sub_left hfrac 1) 2
  have hmul := mul_le_mul (sub_le_sub_right hab p) hsq
    (sq_nonneg (1-p/a)) (sub_nonneg.mpr (hpa.trans hab))
  calc
    _ = (a-p)*(1-p/a)^2/(3*p^2) := by
      field_simp [ha.ne',hp.ne'] <;> ring
    _ ≤ (b-p)*(1-p/b)^2/(3*p^2) :=
      div_le_div_of_nonneg_right hmul (by positivity)
    _ = _ := by field_simp [hb.ne',hp.ne'] <;> ring

/-- The normalized cubic residual needs only a lower aspect ratio;
there is no million-row assumption and no upper aspect ratio. -/
theorem normalized_cubic_lower (R S p k : Nat) (hS : 0 < S)
    (hp : 0 < p) (hpk : p ≤ k) (hk : k*S ≤ R) :
    ((k : Real)-(p : Real))^3/(3*(k : Real)^2*(p : Real)^2) ≤
      2*((valuationWeight R S p : Real)-uniformValuationLower R S p)/
        comparisonScale R S := by
  have hR : 0 < R := lt_of_lt_of_le (Nat.mul_pos (hp.trans_le hpk) hS) hk
  have hs : (0 : Real) < S := by exact_mod_cast hS
  have hr : (0 : Real) < R := by exact_mod_cast hR
  have hpR : (0 : Real) < p := by exact_mod_cast hp
  have hpkR : (p : Real) ≤ k := by exact_mod_cast hpk
  have hkR : (k : Real)*S ≤ R := by exact_mod_cast hk
  have hratio : (k : Real) ≤ (R : Real)/S := (le_div_iff₀ hs).2 hkR
  have hfull := (Nat.mul_le_mul_right S hpk).trans hk
  have hmono := cubic_profile_mono (p : Real) (k : Real) ((R : Real)/S)
    hpR hpkR hratio
  have he : (((R : Real)/S)-(p : Real))^3/
      (3*((R : Real)/S)^2*(p : Real)^2) =
      (((R : Real)-(p : Real)*S)^3/(3*(p : Real)^2))/comparisonScale R S := by
    unfold comparisonScale
    field_simp [hr.ne',hs.ne',hpR.ne'] <;> ring
  rw [he] at hmono
  exact hmono.trans (div_le_div_of_nonneg_right
    (residual_cube_lower R S p hS hp hfull)
    (comparisonScale_pos R S hR hS).le)

/-- The same six-prime residual as Phase452, without any change to the
correctedMass inclusion theorem or a second valuation contribution. -/
theorem normalized_retained_cube_lower (R S k : Nat)
    (hS : 0 < S) (hk0 : 23 ≤ k) (hk : k*S ≤ R) :
    (∑ p ∈ Phase452.rampPrimes,
      (((k : Real)-(p : Real))^3/(3*(k : Real)^2*(p : Real)^2))*
        Real.log (p : Real)) ≤
      2*Phase452.rampResidual R S/comparisonScale R S := by
  have hpoint (p : Nat) (hp : p ∈ Phase452.rampPrimes) :
      (((k : Real)-(p : Real))^3/(3*(k : Real)^2*(p : Real)^2))*
        Real.log (p : Real) ≤
      (2*((valuationWeight R S p : Real)-uniformValuationLower R S p)/
        comparisonScale R S)*Real.log (p : Real) := by
    have hp23 : 0 < p ∧ p ≤ 23 := by
      simp [Phase452.rampPrimes] at hp
      omega
    have hlog : 0 ≤ Real.log (p : Real) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))
    exact mul_le_mul_of_nonneg_right
      (normalized_cubic_lower R S p k hS hp23.1 (hp23.2.trans hk0) hk) hlog
  have h := Finset.sum_le_sum (fun p hp => hpoint p hp)
  have he : (∑ p ∈ Phase452.rampPrimes,
      (2*((valuationWeight R S p : Real)-uniformValuationLower R S p)/
        comparisonScale R S)*Real.log (p : Real)) =
      2*Phase452.rampResidual R S/comparisonScale R S := by
    unfold Phase452.rampResidual
    rw [Finset.mul_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [he] at h
  exact h

end
end TenthDiscriminant.Phase467

#print axioms TenthDiscriminant.Phase467.full_ramp_residual_identity
#print axioms TenthDiscriminant.Phase467.normalized_cubic_lower
#print axioms TenthDiscriminant.Phase467.normalized_retained_cube_lower
#audit_namespace TenthDiscriminant.Phase467
