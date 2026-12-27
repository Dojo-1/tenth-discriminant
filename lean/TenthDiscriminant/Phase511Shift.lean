import TenthDiscriminant.Phase498Bridge
namespace TenthDiscriminant.Phase511
open Phase498 Polynomial
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 12000000

def center (b rho : ℕ) : ℤ := ⌈(1-756/1000*sectionConstant b)*(rho:ℝ)^2⌉
def reduced (b : ℕ) : ℝ := 756/1000*sectionConstant b

theorem shifted_max (b rho : ℕ) (hb : 0 < b) (hu : b ≤ 36) (hr : 1000 ≤ rho)
    {x : ℝ} (hx : 0 ≤ x) (hv : x ≤ (rho:ℝ)^2) :
    x^b * |(center b rho:ℝ)-x| ≤ reduced b * ((rho:ℝ)^2)^(b+1) := by
  have hc : 1/100 ≤ sectionConstant b ∧ sectionConstant b ≤ 1 ∧
      (1-755/1000*sectionConstant b)^(b+1) ≤ 756/1000 := by
    interval_cases b <;> norm_num [sectionConstant]
  have h0 : (1000:ℝ) ≤ rho := by exact_mod_cast hr
  have h1 := Int.le_ceil ((1-756/1000*sectionConstant b)*(rho:ℝ)^2)
  have h2 := Int.ceil_lt_add_one ((1-756/1000*sectionConstant b)*(rho:ℝ)^2)
  change _ ≤ (center b rho:ℝ) at h1
  change (center b rho:ℝ) < _ at h2
  have hs : (1000000:ℝ) ≤ (rho:ℝ)^2 := by nlinarith
  have hd := mul_le_mul hc.1 hs (by norm_num) (by linarith [hc.1])
  have hp : 0 ≤ (center b rho:ℝ) := by
    nlinarith only [h1, mul_le_mul_of_nonneg_right hc.2.1 (sq_nonneg (rho:ℝ)), hs]
  have ht : (center b rho:ℝ) ≤ (1-755/1000*sectionConstant b)*(rho:ℝ)^2 := by
    linarith only [h2,hd]
  unfold reduced
  by_cases h : x ≤ (center b rho:ℝ)
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    refine (section_max b hb hx hp).trans ?_
    have he := pow_le_pow_left₀ hp ht (b+1)
    rw [mul_pow] at he
    have hh := he.trans (mul_le_mul_of_nonneg_right hc.2.2 (by positivity))
    nlinarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ sectionConstant b by linarith [hc.1])]
  · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]
    have he : -((center b rho:ℝ)-x) ≤ 756/1000*sectionConstant b*(rho:ℝ)^2 := by linarith
    refine (mul_le_mul (pow_le_pow_left₀ hx hv b) he (by linarith) (by positivity)).trans_eq ?_
    rw [pow_succ]
    ring

theorem shifted_scalar (b S d s rho : ℕ) (h12 : b ≤ 36) (hbig : 1000 ≤ rho) (hb : 0 < b) (hs : s ≤ S)
    (hd : 2*(b*S) ≤ d) {u x : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hx : 0 ≤ x) (hxr : x ≤ (rho : ℝ)) :
    (u*x)^d * |(center b rho:ℝ)-u*x^2|^s ≤
      (rho : ℝ)^(d+2*s) * (reduced b)^s * u^(b*S) := by
  have hr := hx.trans hxr
  have hu0 := hu.1
  have hv : u*x^2 ≤ (rho : ℝ)^2 :=
    (mul_le_of_le_one_left (sq_nonneg x) hu.2).trans (pow_le_pow_left₀ hx hxr 2)
  have hux : u*x ≤ (rho : ℝ) := (mul_le_of_le_one_left hx hu.2).trans hxr
  have hpow := pow_le_pow_left₀
    (mul_nonneg (pow_nonneg (show 0 ≤ u*x^2 by positivity) b) (abs_nonneg _))
    (shifted_max b rho hb h12 hbig (show 0 ≤ u*x^2 by positivity) hv) s
  have he : 2*(b*S)+(d-2*(b*S)) = d := by omega
  have ht := Nat.mul_le_mul_left b hs
  have he' : b*s+(b*S-b*s) = b*S := by omega
  calc
    _ = u^(b*S) * (u*x)^(d-2*(b*S)) * (u*x^2)^(b*S-b*s) *
        ((u*x^2)^b * |(center b rho:ℝ)-u*x^2|)^s := by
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
    _ ≤ u^(b*S) * (rho : ℝ)^(d-2*(b*S)) * ((rho : ℝ)^2)^(b*S-b*s) *
        (reduced b * ((rho : ℝ)^2)^(b+1))^s := by
      apply mul_le_mul _ hpow (pow_nonneg (mul_nonneg (by positivity) (abs_nonneg _)) _) (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hux _) (by positivity))
        (pow_le_pow_left₀ (by positivity) hv _) (by positivity) (by positivity)
    _ = _ := by
      rw [mul_pow (reduced b), ← pow_mul (rho : ℝ) 2 (b*S-b*s),
        ← pow_mul (rho : ℝ) 2 (b+1), ← pow_mul (rho : ℝ) (2*(b+1)) s]
      have hex : d-2*(b*S) + 2*(b*S-b*s) + 2*(b+1)*s = d+2*s := by
        rw [show 2*(b+1)*s = 2*(b*s)+2*s by ring]
        omega
      rw [← hex, pow_add (rho : ℝ), pow_add (rho : ℝ)]
      ring

/-- The PHB-V estimate for the actual compensated ordinary jets, with
w fixed to the conjugate of the endpoint along the entire segment. -/
theorem shifted_descent (b S m r s rho : ℕ) (h12 : b ≤ 36) (hbig : 1000 ≤ rho) (hb : 0 < b) (hs : s ≤ S)
    (hr : m+s+2*(b*S) ≤ r) (z : ℂ) (hz : ‖z‖ ≤ (rho : ℝ))
    (h : ℕ) (hh : h ≤ m) :
    ‖((derivative^[m-h]) (row (center b rho) m r s (conj z))).eval z‖ ≤
      ((r.descFactorial m : ℝ) * (rho : ℝ)^(r-m-s+2*s) * (reduced b)^s) *
        ‖z‖^h / (((b*S+1).ascFactorial h : ℕ) : ℝ) := by
  refine innovation_descent (center b rho) m r s (b*S) (conj z) z _ (by omega) ?_ h hh
  intro u hu
  have he : ‖(u : ℂ)*z*conj z - (((center b rho) : ℤ) : ℂ)‖ =
      |(center b rho:ℝ)-u*‖z‖^2| := by
    have hc : (u : ℂ)*z*conj z - (((center b rho) : ℤ) : ℂ) =
        ((u*‖z‖^2-(center b rho:ℝ) : ℝ) : ℂ) := by
      rw [mul_assoc, Complex.mul_conj']
      push_cast
      rfl
    rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  unfold RadialOperator.polynomial
  rw [min_eq_right (show s ≤ r-m by omega), Nat.sub_self, pow_zero, mul_one]
  simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_C]
  rw [norm_mul, Complex.norm_natCast, norm_mul, norm_pow, norm_pow, he,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu.1]
  have hsc := shifted_scalar b S (r-m-s) s rho h12 hbig hb hs (by omega) hu (norm_nonneg z) hz
  have hmul := mul_le_mul_of_nonneg_left hsc (Nat.cast_nonneg (α := ℝ) (r.descFactorial m))
  exact hmul.trans_eq (by ring)

theorem shifted_jet (b S m r s rho : ℕ) (h12 : b ≤ 36) (hbig : 1000 ≤ rho) (hb : 0 < b) (hs : s ≤ S)
    (hr : m+s+2*(b*S) ≤ r) (z : ℂ) (hz : ‖z‖ ≤ (rho : ℝ))
    (hsmall : rho ≤ S) (j : ℕ) (hj : j ≤ m) :
    ‖((derivative^[j]) (row (center b rho) m r s (conj z))).eval z‖ ≤
      (r.descFactorial m : ℝ) * (rho : ℝ)^(r-m-s+2*s) * (reduced b)^s := by
  have hd := shifted_descent b S m r s rho h12 hbig hb hs hr z hz (m-j) (by omega)
  rw [show m-(m-j) = j by omega] at hd
  apply hd.trans
  have hpos : (0 : ℝ) < ((b*S+1).ascFactorial (m-j) : ℝ) := by
    exact_mod_cast Nat.ascFactorial_pos (b*S) (m-j)
  apply (div_le_iff₀ hpos).mpr
  have hc : 0 ≤ reduced b := by unfold reduced sectionConstant; positivity
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hbs : S ≤ b*S := by simpa using Nat.mul_le_mul_right S hb
  have hnat : rho^(m-j) ≤ (b*S+1).ascFactorial (m-j) :=
    (Nat.pow_le_pow_left (show rho ≤ b*S+1 by omega) _).trans (power_le_rising _ _)
  exact (pow_le_pow_left₀ (norm_nonneg z) hz (m-j)).trans (by exact_mod_cast hnat)

end
end TenthDiscriminant.Phase511
