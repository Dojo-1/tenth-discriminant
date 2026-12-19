import TenthDiscriminant.Phase498Jet
import TenthDiscriminant.Phase498Volterra

namespace TenthDiscriminant.Phase498
open Polynomial
noncomputable section

/-- A highest-jet envelope along the entire segment controls all the
ordinary derivatives. The second variable stays fixed during integration. -/
theorem innovation_descent (a : ℤ) (m r s p : ℕ) (w z : ℂ) (A : ℝ)
    (hr : m+s ≤ r)
    (ht : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖(r.descFactorial m : ℂ) *
        (RadialOperator.polynomial a w (r-m) s).eval ((t : ℂ)*z)‖ ≤ A*t^p)
    (h : ℕ) (hh : h ≤ m) :
    ‖((derivative^[m-h]) (row a m r s w)).eval z‖ ≤
      A * ‖z‖^h / (((p+1).ascFactorial h : ℕ) : ℝ) := by
  have hb := jet_descent (row a m r s w) z p m A (lower_at_zero a m r s w hr)
    (by
      intro t ht'
      rw [top_derivative a m r s w hr, eval_mul, eval_C]
      exact ht t ht') h hh 1 ⟨zero_le_one, le_rfl⟩
  simpa using hb

open scoped ComplexConjugate

/-- Homogeneous tangent bound. The induction remainder is a square. -/
theorem tangent (b : ℕ) {x v : ℝ} (hx : 0 ≤ x) (hv : 0 ≤ v) :
    x^b * (((b : ℝ)+1)*v - b*x) ≤ v^(b+1) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have h := mul_le_mul_of_nonneg_right ih hv
    have hsq := mul_nonneg (mul_nonneg (pow_nonneg hx b)
      (show 0 ≤ (b : ℝ)+1 by positivity)) (sq_nonneg (x-v))
    push_cast
    rw [pow_succ v (b+1), pow_succ x b]
    linarith only [h,hsq]

def sectionConstant (b : ℕ) : ℝ :=
  ((b : ℝ)/(b+1))^b / (b+1)

theorem section_max (b : ℕ) (hb : 0 < b) {x v : ℝ} (hx : 0 ≤ x) (hv : 0 ≤ v) :
    x^b * (v-x) ≤ sectionConstant b * v^(b+1) := by
  have hp : (0 : ℝ) < b := by exact_mod_cast hb
  have h := tangent b hx (show 0 ≤ (b : ℝ)/(b+1)*v by positivity)
  have he : ((b : ℝ)+1)*((b : ℝ)/(b+1)*v) - b*x = b*(v-x) := by
    field_simp
    <;> ring
  rw [he,mul_pow, pow_succ ((b : ℝ)/(b+1))] at h
  apply le_of_not_gt
  intro hbad
  apply (mul_lt_mul_of_pos_left hbad hp).not_ge
  unfold sectionConstant
  convert h using 1 <;> simp only [div_eq_mul_inv] <;> ring

/-- Split off the path parameter before applying the sectional maximum.
This leaves the decay needed for the lower derivatives. -/
theorem radial_scalar (b S d s : ℕ) (hb : 0 < b) (hs : s ≤ S)
    (hd : 2*(b*S) ≤ d) {u x r : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hx : 0 ≤ x) (hxr : x ≤ r) :
    (u*x)^d * (r^2-u*x^2)^s ≤
      r^(d+2*s) * (sectionConstant b)^s * u^(b*S) := by
  have hr := hx.trans hxr
  have hu0 := hu.1
  have hv : u*x^2 ≤ r^2 :=
    (mul_le_of_le_one_left (sq_nonneg x) hu.2).trans (pow_le_pow_left₀ hx hxr 2)
  have hux : u*x ≤ r := (mul_le_of_le_one_left hx hu.2).trans hxr
  have hpow := pow_le_pow_left₀
    (mul_nonneg (pow_nonneg (show 0 ≤ u*x^2 by positivity) b) (sub_nonneg.mpr hv))
    (section_max b hb (show 0 ≤ u*x^2 by positivity) (sq_nonneg r)) s
  have he : 2*(b*S)+(d-2*(b*S)) = d := by omega
  have ht := Nat.mul_le_mul_left b hs
  have he' : b*s+(b*S-b*s) = b*S := by omega
  calc
    _ = u^(b*S) * (u*x)^(d-2*(b*S)) * (u*x^2)^(b*S-b*s) *
        ((u*x^2)^b * (r^2-u*x^2))^s := by
      conv_lhs => rw [← he, pow_add, pow_mul]
      rw [mul_pow ((u*x^2)^b), ← pow_mul (u*x^2) b s]
      have hsplit : (u*x^2)^(b*S) = (u*x^2)^(b*s) * (u*x^2)^(b*S-b*s) := by
        rw [← pow_add, he']
      have hsq : ((u*x)^2)^(b*S) = u^(b*S)*(u*x^2)^(b*S) := by
        rw [← mul_pow]
        congr 1
        ring
      rw [hsq,hsplit]
      ring
    _ ≤ u^(b*S) * r^(d-2*(b*S)) * (r^2)^(b*S-b*s) *
        (sectionConstant b * (r^2)^(b+1))^s := by
      apply mul_le_mul _ hpow (pow_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hv)) _) (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hux _) (by positivity))
        (pow_le_pow_left₀ (by positivity) hv _) (by positivity) (by positivity)
    _ = _ := by
      rw [mul_pow (sectionConstant b), ← pow_mul r 2 (b*S-b*s),
        ← pow_mul r 2 (b+1), ← pow_mul r (2*(b+1)) s]
      have hex : d-2*(b*S) + 2*(b*S-b*s) + 2*(b+1)*s = d+2*s := by
        rw [show 2*(b+1)*s = 2*(b*s)+2*s by ring]
        omega
      rw [← hex, pow_add r, pow_add r]
      ring

/-- The PHB-V estimate for the actual compensated ordinary jets, with
w fixed to the conjugate of the endpoint along the entire segment. -/
theorem sectional_descent (b S m r s rho : ℕ) (hb : 0 < b) (hs : s ≤ S)
    (hr : m+s+2*(b*S) ≤ r) (z : ℂ) (hz : ‖z‖ ≤ (rho : ℝ))
    (h : ℕ) (hh : h ≤ m) :
    ‖((derivative^[m-h]) (row ((rho : ℤ)^2) m r s (conj z))).eval z‖ ≤
      ((r.descFactorial m : ℝ) * (rho : ℝ)^(r-m-s+2*s) * (sectionConstant b)^s) *
        ‖z‖^h / (((b*S+1).ascFactorial h : ℕ) : ℝ) := by
  refine innovation_descent ((rho : ℤ)^2) m r s (b*S) (conj z) z _ (by omega) ?_ h hh
  intro u hu
  have huv : u * ‖z‖^2 ≤ (rho : ℝ)^2 :=
    (mul_le_of_le_one_left (sq_nonneg ‖z‖) hu.2).trans
      (pow_le_pow_left₀ (norm_nonneg z) hz 2)
  have he : ‖(u : ℂ)*z*conj z - ((((rho : ℤ)^2) : ℤ) : ℂ)‖ =
      (rho : ℝ)^2-u*‖z‖^2 := by
    have hc : (u : ℂ)*z*conj z - ((((rho : ℤ)^2) : ℤ) : ℂ) =
        ((u*‖z‖^2-(rho : ℝ)^2 : ℝ) : ℂ) := by
      rw [mul_assoc, Complex.mul_conj']
      push_cast
      rfl
    rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr huv)]
    ring
  unfold RadialOperator.polynomial
  rw [min_eq_right (show s ≤ r-m by omega), Nat.sub_self, pow_zero, mul_one]
  simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_C]
  rw [norm_mul, Complex.norm_natCast, norm_mul, norm_pow, norm_pow, he,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu.1]
  have hsc := radial_scalar b S (r-m-s) s hb hs (by omega) hu (norm_nonneg z) hz
  have hmul := mul_le_mul_of_nonneg_left hsc (Nat.cast_nonneg (α := ℝ) (r.descFactorial m))
  exact hmul.trans_eq (by ring)

end
end TenthDiscriminant.Phase498

#print axioms TenthDiscriminant.Phase498.weighted_volterra
#print axioms TenthDiscriminant.Phase498.segment_step
#print axioms TenthDiscriminant.Phase498.jet_descent
#print axioms TenthDiscriminant.Phase498.top_derivative
#print axioms TenthDiscriminant.Phase498.lower_at_zero
#print axioms TenthDiscriminant.Phase498.determinant_one
#print axioms TenthDiscriminant.Phase498.gram_det
#print axioms TenthDiscriminant.Phase498.polynomial_action
#print axioms TenthDiscriminant.Phase498.jet_action
#print axioms TenthDiscriminant.Phase498.innovation_descent
#print axioms TenthDiscriminant.Phase498.tangent
#print axioms TenthDiscriminant.Phase498.section_max
#print axioms TenthDiscriminant.Phase498.radial_scalar
#print axioms TenthDiscriminant.Phase498.sectional_descent
