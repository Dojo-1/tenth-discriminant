import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! Weighted integration on a radial segment. The polynomial variable is
complex and the segment parameter is real. Only the former is differentiated
in the jet. -/
namespace TenthDiscriminant.Phase498
open Polynomial MeasureTheory
noncomputable section
set_option autoImplicit false

theorem weighted_volterra (p : ℕ) (u A : ℝ) (hu : 0 ≤ u)
    (f : ℝ → ℂ) (hf : Continuous f)
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) u, ‖f t‖ ≤ A * t^p) :
    ‖∫ t in (0 : ℝ)..u, f t‖ ≤ A * u^(p+1) / ((p : ℝ)+1) := by
  calc
    _ ≤ ∫ t in (0 : ℝ)..u, ‖f t‖ :=
      intervalIntegral.norm_integral_le_integral_norm hu
    _ ≤ ∫ t in (0 : ℝ)..u, A * t^p :=
      intervalIntegral.integral_mono_on hu (hf.norm.intervalIntegrable _ _)
        ((continuous_const.mul (continuous_id.pow p)).intervalIntegrable _ _) hb
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_pow]
      simp only [zero_pow (Nat.succ_ne_zero p), sub_zero, mul_div_assoc]

theorem along_segment (P : ℂ[X]) (z : ℂ) (u : ℝ) :
    HasDerivAt (fun t : ℝ => P.eval ((t : ℂ)*z))
      (P.derivative.eval ((u : ℂ)*z) * z) u := by
  have h : HasDerivAt (fun t : ℂ => t*z) z (u : ℂ) := by
    simpa using (hasDerivAt_id' (u : ℂ)).mul_const z
  exact ((P.hasDerivAt ((u : ℂ)*z)).comp (u : ℂ) h).comp_ofReal

theorem segment_step (P : ℂ[X]) (z : ℂ) (p : ℕ) (A u : ℝ)
    (hu : 0 ≤ u) (h0 : P.eval 0 = 0)
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) u,
      ‖P.derivative.eval ((t : ℂ)*z)‖ ≤ A * t^p) :
    ‖P.eval ((u : ℂ)*z)‖ ≤ (A * ‖z‖ / ((p : ℝ)+1)) * u^(p+1) := by
  let f := fun t : ℝ => P.derivative.eval ((t : ℂ)*z) * z
  have hc : Continuous f := by
    have h : Continuous (fun t : ℝ => P.derivative.eval ((t : ℂ)*z)) :=
      continuous_iff_continuousAt.mpr fun t => (along_segment P.derivative z t).continuousAt
    exact h.mul continuous_const
  have he : (∫ t in (0 : ℝ)..u, f t) = P.eval ((u : ℂ)*z) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => P.eval ((t : ℂ)*z)) (f' := f)
      (fun t _ => along_segment P z t) (hc.intervalIntegrable 0 u)
    simpa [h0] using h
  rw [← he]
  have h := weighted_volterra p u (A * ‖z‖) hu f hc (by
    intro t ht
    dsimp [f]
    rw [norm_mul, mul_right_comm A ‖z‖]
    exact mul_le_mul_of_nonneg_right (hb t ht) (norm_nonneg z))
  convert h using 1
  ring

/-- Descend from the highest derivative, retaining the exact product of
the Volterra denominators. -/
theorem jet_descent (P : ℂ[X]) (z : ℂ) (p m : ℕ) (A : ℝ)
    (hz : ∀ j < m, ((derivative^[j]) P).eval 0 = 0)
    (ht : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖((derivative^[m]) P).eval ((t : ℂ)*z)‖ ≤ A*t^p)
    (h : ℕ) (hh : h ≤ m) (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ‖((derivative^[m-h]) P).eval ((u : ℂ)*z)‖ ≤
      A * ‖z‖^h / (((p+1).ascFactorial h : ℕ) : ℝ) * u^(p+h) := by
  induction h generalizing u with
  | zero => simpa using ht u hu
  | succ h ih =>
    let j := m-(h+1)
    have hj : j < m := by unfold j; omega
    have he : j+1 = m-h := by unfold j; omega
    have hb := segment_step ((derivative^[j]) P) z (p+h)
      (A * ‖z‖^h / (((p+1).ascFactorial h : ℕ) : ℝ)) u hu.1 (hz j hj) (by
        intro t ht'
        have hprev := ih (by omega) t ⟨ht'.1, ht'.2.trans hu.2⟩
        rw [← he, Function.iterate_succ_apply'] at hprev
        exact hprev)
    apply hb.trans
    rw [Nat.ascFactorial_succ, Nat.cast_mul, pow_succ ‖z‖, ← Nat.add_assoc p h 1]
    push_cast
    apply le_of_eq
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

end
end TenthDiscriminant.Phase498
