import TenthDiscriminant.Phase471NormalizedSaturation

/-! Phase472: the saturated intercept has an exact polynomial sign
certificate. Separate the normalized transport from the unnormalized
monotonicity and bound the whole residual of fixed retained tail primes. -/
namespace TenthDiscriminant.Phase472
open FirstCertificate Phase408 Phase323 Phase259 Phase331
set_option autoImplicit false
noncomputable section

/-- Clear the positive denominator 6p^2; the sign is determined by
the actual Euclidean remainder, not a continuous aspect surrogate. -/
theorem intercept_polynomial (R p : Nat) (hp : 0 < p) :
    6*(p : Real)^2*Phase471.intercept R p =
      3*((p : Real)-1)*(R : Real)^2-
        (4*(p : Real)^2+3*(p : Real)-1+
          6*((R%p : Nat) : Real)*((p : Real)-((R%p : Nat) : Real)))*(R : Real)+
        2*((R%p : Nat) : Real)*((p : Real)-((R%p : Nat) : Real))*
          (2*((R%p : Nat) : Real)-(p : Real)) := by
  have hpR : (0 : Real) < p := by exact_mod_cast hp
  have hcut : p*(R/p) ≤ R := by
    have h := Nat.mod_add_div R p
    omega
  have hqr : ((R%p : Nat) : Real)+(p : Real)*((R/p : Nat) : Real) =
      (R : Real) := by exact_mod_cast Nat.mod_add_div R p
  have hq : ((R/p : Nat) : Real) =
      ((R : Real)-((R%p : Nat) : Real))/(p : Real) := by
    apply (eq_div_iff hpR.ne').2
    linarith only [hqr]
  unfold Phase471.intercept
  rw [Phase467.full_ramp_residual_identity R (R/p) p hp hcut]
  unfold Phase470.saturationSlope
  rw [hq]
  field_simp [hpR.ne'] <;> ring

/-- A useful sufficient sign region, including all retained tail primes
in the production 198 chart. No assertion that 5p is sharp. -/
theorem intercept_pos_large (R p : Nat) (hp : 2 ≤ p) (hR : 5*p ≤ R) :
    0 < Phase471.intercept R p := by
  let a : Real := p
  let r : Real := R
  let e : Real := (R%p : Nat)
  have ha2 : 2 ≤ a := by dsimp [a, r, e] ; exact_mod_cast hp
  have ha : 0 < a := by linarith
  have hr5 : 5*a ≤ r := by dsimp [a, r, e] ; exact_mod_cast hR
  have hr : 0 < r := by linarith
  have he0 : 0 ≤ e := by dsimp [e]; positivity
  have hea : e ≤ a := by
    dsimp [e, a]
    exact_mod_cast (Nat.le_of_lt (Nat.mod_lt R (show 0 < p by omega)))
  have hprod0 : 0 ≤ e*(a-e) := mul_nonneg he0 (sub_nonneg.mpr hea)
  have hprod : 4*(e*(a-e)) ≤ a^2 := by
    nlinarith only [sq_nonneg (a-2*e)]
  have hlin : a^2/2 ≤
      3*(a-1)*r-(4*a^2+3*a-1+6*e*(a-e)) := by
    have h := mul_le_mul_of_nonneg_left hr5 (show 0 ≤ 3*(a-1) by linarith)
    have h2 := mul_nonneg ha.le (show 0 ≤ a-2 by linarith)
    nlinarith only [h,h2,hprod]
  have hc : -a^3/2 ≤ 2*e*(a-e)*(2*e-a) := by
    have h1 := mul_le_mul_of_nonneg_left
      (show -a ≤ 2*e-a by linarith) (show 0 ≤ 2*(e*(a-e)) by linarith)
    have h2 := mul_le_mul_of_nonneg_right hprod ha.le
    nlinarith only [h1,h2]
  have hbig := mul_le_mul_of_nonneg_right hlin hr.le
  have hsize := mul_le_mul_of_nonneg_right hr5 (sq_nonneg a)
  have ha3 : 0 < a^3 := pow_pos ha 3
  have hpoly := intercept_polynomial R p (show 0 < p by omega)
  change 6*a^2*Phase471.intercept R p =
    3*(a-1)*r^2-(4*a^2+3*a-1+6*e*(a-e))*r+2*e*(a-e)*(2*e-a) at hpoly
  have hpos : 0 < 6*a^2*Phase471.intercept R p := by
    nlinarith only [hpoly,hbig,hc,hsize,ha3]
  by_cases hb : 0 < Phase471.intercept R p
  · exact hb
  · have hn := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ 6*a^2 by positivity) (le_of_not_gt hb)
    exact False.elim ((not_lt_of_ge hn) hpos)

theorem intercept_one (R : Nat) :
    Phase471.intercept R 1 = -(R : Real) := by
  have h := intercept_polynomial R 1 (by decide)
  simp only [Nat.mod_one, Nat.cast_zero] at h
  norm_num at h
  linarith only [h]

/-- The remainder-dependent part of the polynomial is nonpositive
after combining it with its linear term. This is a whole-intercept
upper bound, not a bound merely on an affine increment. -/
theorem intercept_upper (R p : Nat) (hp : 0 < p) :
    Phase471.intercept R p ≤
      (R : Real)^2*((p : Real)-1)/(2*(p : Real)^2) := by
  let a : Real := p
  let r : Real := R
  let e : Real := (R%p : Nat)
  have ha : 0 < a := by dsimp [a, r, e] ; exact_mod_cast hp
  have ha1 : 1 ≤ a := by dsimp [a, r, e] ; exact_mod_cast (show 1 ≤ p by omega)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have he0 : 0 ≤ e := by dsimp [e]; positivity
  have hea : e ≤ a := by dsimp [a, r, e] ; exact_mod_cast (Nat.le_of_lt (Nat.mod_lt R hp))
  have her : e ≤ r := by dsimp [a, r, e] ; exact_mod_cast Nat.mod_le R p
  have hprod : 0 ≤ e*(a-e) := mul_nonneg he0 (sub_nonneg.mpr hea)
  have hepart : 2*e*(a-e)*(2*e-a)-6*e*(a-e)*r ≤ 0 := by
    have h := mul_nonpos_of_nonneg_of_nonpos hprod
      (show 2*(2*e-a)-6*r ≤ 0 by linarith)
    nlinarith only [h]
  have hlin : 0 ≤ (4*a^2+3*a-1)*r :=
    mul_nonneg (by nlinarith only [ha1,sq_nonneg a]) hr
  have hpoly := intercept_polynomial R p hp
  change 6*a^2*Phase471.intercept R p =
    3*(a-1)*r^2-(4*a^2+3*a-1+6*e*(a-e))*r+2*e*(a-e)*(2*e-a) at hpoly
  change Phase471.intercept R p ≤ r^2*(a-1)/(2*a^2)
  apply (le_div_iff₀ (show 0 < 2*a^2 by positivity)).2
  nlinarith only [hpoly,hepart,hlin]

/-- For the fixed retained tail of the aspect-28 source, the ENTIRE
normalized residual is O(1/R). The finite-size recovery cannot be
promoted to a uniform positive constant on an unbounded domain.
No claim about a tail whose prime inventory grows with R. -/
theorem normalized_tail_upper (R S p : Nat)
    (hp : 29 ≤ p) (hpR : p ≤ R) (hS : 0 < S)
    (hcut : R/p ≤ S) (hRS : R ≤ 29*S) :
    2*((valuationWeight R S p : Real)-uniformValuationLower R S p)/
      comparisonScale R S ≤ 2/(R : Real) := by
  let a : Real := p
  let r : Real := R
  let s : Real := S
  let e : Real := (R%p : Nat)
  have ha29 : 29 ≤ a := by dsimp [a, r, e, s] ; exact_mod_cast hp
  have ha : 0 < a := by linarith
  have har : a ≤ r := by dsimp [a, r, e, s] ; exact_mod_cast hpR
  have hr : 0 < r := ha.trans_le har
  have hs : 0 < s := by dsimp [a, r, e, s] ; exact_mod_cast hS
  have hRS' : r ≤ 29*s := by dsimp [a, r, e, s] ; exact_mod_cast hRS
  have he0 : 0 ≤ e := by dsimp [e]; positivity
  have hea : e ≤ a := by
    dsimp [e, a]
    exact_mod_cast (Nat.le_of_lt (Nat.mod_lt R (show 0 < p by omega)))
  have hprod : 4*(e*(a-e)) ≤ a^2 := by
    nlinarith only [sq_nonneg (a-2*e)]
  have hra : r/a ≤ r/4 := by
    apply (div_le_div_iff₀ ha (by norm_num : (0 : Real)<4)).2
    have h := mul_le_mul_of_nonneg_right (show 4 ≤ a by linarith) hr.le
    nlinarith only [h]
  have hrem : e*(1-e/a) ≤ a/4 := by
    calc
      _ = e*(a-e)/a := by field_simp [ha.ne'] <;> ring
      _ ≤ a/4 := (div_le_div_iff₀ ha (by norm_num : (0 : Real)<4)).2
        (by nlinarith only [hprod])
  have hA : Phase470.saturationSlope R p ≤ 3*r/2 := by
    change r+r/a+e*(1-e/a) ≤ 3*r/2
    linarith only [hra,hrem,har]
  have hB := intercept_upper R p (show 0 < p by omega)
  change Phase471.intercept R p ≤ r^2*(a-1)/(2*a^2) at hB
  have hB' : Phase471.intercept R p ≤ r^2/(2*a) := by
    calc
      _ ≤ r^2*(a-1)/(2*a^2) := hB
      _ ≤ r^2*a/(2*a^2) := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (show a-1 ≤ a by linarith) (sq_nonneg r))
        (by positivity)
      _ = _ := by field_simp [ha.ne'] <;> ring
  have hAn : Phase470.saturationSlope R p/r^2 ≤ 3/(2*r) := by
    apply (div_le_div_iff₀ (by positivity : 0 < r^2)
      (by positivity : 0 < 2*r)).2
    have h := mul_le_mul_of_nonneg_right hA (show 0 ≤ 2*r by positivity)
    nlinarith only [h]
  have hrs : r ≤ a*s :=
    hRS'.trans (mul_le_mul_of_nonneg_right ha29 hs.le)
  have hBn : Phase471.intercept R p/(r^2*s) ≤ 1/(2*r) := by
    calc
      _ ≤ (r^2/(2*a))/(r^2*s) :=
        div_le_div_of_nonneg_right hB' (by positivity)
      _ = 1/(2*a*s) := by field_simp [hr.ne',ha.ne',hs.ne'] <;> ring
      _ ≤ _ := (div_le_div_iff₀ (by positivity : 0 < 2*a*s)
        (by positivity : 0 < 2*r)).2 (by nlinarith only [hrs])
  rw [Phase471.normalized_affine R S p (by omega) hS (by omega) hcut]
  change Phase470.saturationSlope R p/r^2+
    Phase471.intercept R p/(r^2*s) ≤ 2/r
  have hsum : 3/(2*r)+1/(2*r)=2/r := by field_simp [hr.ne'] <;> ring
  linarith only [hAn,hBn,hsum]

end
end TenthDiscriminant.Phase472

#print axioms TenthDiscriminant.Phase472.intercept_polynomial
#print axioms TenthDiscriminant.Phase472.intercept_pos_large
#print axioms TenthDiscriminant.Phase472.intercept_upper
#print axioms TenthDiscriminant.Phase472.normalized_tail_upper
#audit_namespace TenthDiscriminant.Phase472
