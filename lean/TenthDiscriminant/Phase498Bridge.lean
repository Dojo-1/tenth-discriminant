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
