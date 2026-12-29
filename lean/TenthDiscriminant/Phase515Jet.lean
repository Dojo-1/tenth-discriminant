import TenthDiscriminant.Phase514Jet

namespace TenthDiscriminant.Phase515
open Phase514 (evalR eval_coeff layer_pos rotation binomial dim layer layer_card row lower_at_zero top_derivative)
open Polynomial
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12000000

/-- Keep the factor from the binomial mode estimate exactly.
Phase 514 replaced it by the larger C(b)/2 before summing over rows. -/
def sharpFactor (b : ℕ) := Phase498.sectionConstant (2*b+1)

/-- Convert the exact binomial denominator into a power saving.
The price 75N covers the factor dim + 1 uniformly for every s < N. -/
theorem full_max (b s rho N : ℕ) (_hb : 0 < b) (hu : b ≤ 36) (hr : 1000 ≤ rho)
    (hs : s < N) {x : ℝ} (hx : 0 ≤ x) (hv : x ≤ (rho:ℝ)^2) :
    x^(b*s) * |evalR (Phase514.coeff b s rho) s x| ≤
      ((rho:ℝ)^2)^((b+1)*s) * (sharpFactor b)^s * (75*(N:ℝ)) := by
  rw [eval_coeff]
  have hrp : 0 < rho := by omega
  refine (rotation b s _ _ (by positivity) hx hv).trans ?_
  have hp := layer_pos b s
  have h := binomial (2*b+1) s (by omega)
  rw [show 2*b+1+1=2*b+2 by omega] at h
  change 1 ≤ ((dim b s).choose s:ℝ) * (Phase498.sectionConstant (2*b+1))^s * ((dim b s:ℝ)+1) at h
  rw [← layer_card b s] at h
  have hN : ((dim b s:ℕ):ℝ)+1 ≤ 75*(N:ℝ) := by
    exact_mod_cast (show dim b s+1 ≤ 75*N by unfold dim; nlinarith)
  have hc : 0 ≤ Phase498.sectionConstant (2*b+1) := by unfold Phase498.sectionConstant; positivity
  have hred : 0 ≤ sharpFactor b := hc
  have hh : 1 ≤ ((layer b s).card:ℝ) * (sharpFactor b)^s * (75*(N:ℝ)) :=
    h.trans (mul_le_mul_of_nonneg_left hN (by positivity))
  apply (div_le_iff₀ hp).mpr
  exact (le_mul_of_one_le_right (by positivity) hh).trans_eq (by ring)

open Phase498 (sectionConstant power_le_rising jet_descent)
open scoped ComplexConjugate
set_option maxHeartbeats 12000000
theorem shifted_scalar (b S d s rho N : ℕ) (hN : s < N) (h12 : b ≤ 36) (hbig : 1000 ≤ rho) (hb : 0 < b) (hs : s ≤ S)
    (hd : 2*(b*S) ≤ d) {u x : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hx : 0 ≤ x) (hxr : x ≤ (rho : ℝ)) :
    (u*x)^d * |evalR (Phase514.coeff b s rho) s (u*x^2)| ≤
      (rho : ℝ)^(d+2*s) * (sharpFactor b)^s * (75*(N:ℝ)) * u^(b*S) := by
  have hr := hx.trans hxr
  have hu0 := hu.1
  have hv : u*x^2 ≤ (rho : ℝ)^2 :=
    (mul_le_of_le_one_left (sq_nonneg x) hu.2).trans (pow_le_pow_left₀ hx hxr 2)
  have hux : u*x ≤ (rho : ℝ) := (mul_le_of_le_one_left hx hu.2).trans hxr
  have hpow := full_max b s rho N hb h12 hbig hN (show 0 ≤ u*x^2 by positivity) hv
  have he : 2*(b*S)+(d-2*(b*S)) = d := by omega
  have ht := Nat.mul_le_mul_left b hs
  have he' : b*s+(b*S-b*s) = b*S := by omega
  calc
    _ = u^(b*S) * (u*x)^(d-2*(b*S)) * (u*x^2)^(b*S-b*s) *
        ((u*x^2)^(b*s) * |evalR (Phase514.coeff b s rho) s (u*x^2)|) := by
      conv_lhs => rw [← he, pow_add, pow_mul]
      have hsplit : (u*x^2)^(b*S) = (u*x^2)^(b*s) * (u*x^2)^(b*S-b*s) := by
        rw [← pow_add, he']
      have hsq : ((u*x)^2)^(b*S) = u^(b*S)*(u*x^2)^(b*S) := by
        rw [← mul_pow]
        congr 1
        ring
      rw [hsq,hsplit]
      ring
    _ ≤ u^(b*S) * (rho : ℝ)^(d-2*(b*S)) * ((rho : ℝ)^2)^(b*S-b*s) *
        (((rho : ℝ)^2)^((b+1)*s) * (sharpFactor b)^s * (75*(N:ℝ))) := by
      apply mul_le_mul _ hpow (mul_nonneg (by positivity) (abs_nonneg _)) (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hux _) (by positivity))
        (pow_le_pow_left₀ (by positivity) hv _) (by positivity) (by positivity)
    _ = _ := by
      rw [pow_mul ((rho : ℝ)^2) (b+1) s, ← pow_mul (rho : ℝ) 2 (b*S-b*s),
        ← pow_mul (rho : ℝ) 2 (b+1), ← pow_mul (rho : ℝ) (2*(b+1)) s]
      have hex : d-2*(b*S) + 2*(b*S-b*s) + 2*(b+1)*s = d+2*s := by
        rw [show 2*(b+1)*s = 2*(b*s)+2*s by ring]
        omega
      rw [← hex, pow_add (rho : ℝ), pow_add (rho : ℝ)]
      ring

/-- The PHB-V estimate for the actual compensated ordinary jets, with
w fixed to the conjugate of the endpoint along the entire segment. -/
theorem shifted_descent (b S m r s rho N : ℕ) (hN : s < N) (h12 : b ≤ 36) (hbig : 1000 ≤ rho) (hb : 0 < b) (hs : s ≤ S)
    (hr : m+s+2*(b*S) ≤ r) (z : ℂ) (hz : ‖z‖ ≤ (rho : ℝ))
    (h : ℕ) (hh : h ≤ m) :
    ‖((derivative^[m-h]) (row (Phase514.coeff b s rho) m r s (conj z))).eval z‖ ≤
      ((r.descFactorial m : ℝ) * (rho : ℝ)^(r-m-s+2*s) * (sharpFactor b)^s * (75*(N:ℝ))) *
        ‖z‖^h / (((b*S+1).ascFactorial h : ℕ) : ℝ) := by
  let A := (r.descFactorial m : ℝ) * (rho : ℝ)^(r-m-s+2*s) * (sharpFactor b)^s * (75*(N:ℝ))
  have ht : ∀ u ∈ Set.Icc (0:ℝ) 1,
      ‖((derivative^[m]) (row (Phase514.coeff b s rho) m r s (conj z))).eval ((u:ℂ)*z)‖ ≤ A*u^(b*S) := by
    intro u hu
    have he : (u:ℂ)*z*conj z = ((u*‖z‖^2:ℝ):ℂ) := by
      rw [mul_assoc,Complex.mul_conj']
      push_cast
      rfl
    rw [top_derivative _ _ _ _ _ _ _ (by omega) he, norm_mul,norm_mul,Complex.norm_natCast,
      norm_pow,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hu.1,
      Complex.norm_real,Real.norm_eq_abs]
    have hsc := shifted_scalar b S (r-m-s) s rho N hN h12 hbig hb hs (by omega) hu (norm_nonneg z) hz
    have hmul := mul_le_mul_of_nonneg_left hsc (Nat.cast_nonneg (α := ℝ) (r.descFactorial m))
    unfold A
    rw [mul_assoc (r.descFactorial m : ℝ) ((u*‖z‖)^(r-m-s))]
    refine hmul.trans_eq ?_
    ring
  have hd := jet_descent _ z (b*S) m A (lower_at_zero (Phase514.coeff b s rho) m r s (conj z) (by omega)) ht h hh 1 ⟨zero_le_one, le_rfl⟩
  simpa [A] using hd

theorem shifted_jet (b S m r s rho N : ℕ) (hN : s < N) (h12 : b ≤ 36) (hbig : 1000 ≤ rho) (hb : 0 < b) (hs : s ≤ S)
    (hr : m+s+2*(b*S) ≤ r) (z : ℂ) (hz : ‖z‖ ≤ (rho : ℝ))
    (hsmall : rho ≤ S) (j : ℕ) (hj : j ≤ m) :
    ‖((derivative^[j]) (row (Phase514.coeff b s rho) m r s (conj z))).eval z‖ ≤
      (r.descFactorial m : ℝ) * (rho : ℝ)^(r-m-s+2*s) * (sharpFactor b)^s * (75*(N:ℝ)) := by
  have hd := shifted_descent b S m r s rho N hN h12 hbig hb hs hr z hz (m-j) (by omega)
  rw [show m-(m-j) = j by omega] at hd
  apply hd.trans
  have hpos : (0 : ℝ) < ((b*S+1).ascFactorial (m-j) : ℝ) := by
    exact_mod_cast Nat.ascFactorial_pos (b*S) (m-j)
  apply (div_le_iff₀ hpos).mpr
  have hc : 0 ≤ sharpFactor b := by unfold sharpFactor sectionConstant; positivity
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hbs : S ≤ b*S := by simpa using Nat.mul_le_mul_right S hb
  have hnat : rho^(m-j) ≤ (b*S+1).ascFactorial (m-j) :=
    (Nat.pow_le_pow_left (show rho ≤ b*S+1 by omega) _).trans (power_le_rising _ _)
  exact (pow_le_pow_left₀ (norm_nonneg z) hz (m-j)).trans (by exact_mod_cast hnat)

end
end TenthDiscriminant.Phase515
