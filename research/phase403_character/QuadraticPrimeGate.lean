import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic

/-! The odd-prime root test in a maximal-order chart. The chart supplies
`b ^ 2 - 4 * c = D`. The two-adic gate is separate. -/

namespace TenthDiscriminant.Phase403

open scoped NumberTheorySymbols

theorem quadratic_root_iff_discriminant_square {F : Type*} [Field F]
    (b c D : F) (hD : b ^ 2 - 4 * c = D) (h2 : (2 : F) ≠ 0) :
    (∃ x : F, x ^ 2 - b * x + c = 0) ↔ IsSquare D := by
  have identity (x : F) : (2 * x - b) ^ 2 - D = 4 * (x ^ 2 - b * x + c) := by
    rw [← hD]
    ring
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨2 * x - b, ?_⟩
    have h := identity x
    rw [hx, mul_zero] at h
    simpa [pow_two] using (sub_eq_zero.mp h).symm
  · rintro ⟨r, hr⟩
    let x := (r + b) / 2
    have hx : 2 * x - b = r := by
      dsimp [x]
      field_simp
    have h4 : (4 : F) ≠ 0 := by
      rw [show (4 : F) = 2 * 2 by norm_num]
      exact mul_ne_zero h2 h2
    have h := identity x
    rw [hx, pow_two, hr, sub_self] at h
    exact ⟨x, (mul_eq_zero.mp h.symm).resolve_left h4⟩

theorem jacobi_neg_one_iff_no_quadratic_root {p : ℕ} [Fact p.Prime]
    (b c : ZMod p) (D : ℤ)
    (hD : b ^ 2 - 4 * c = (D : ZMod p)) (h2 : (2 : ZMod p) ≠ 0) :
    J(D | p) = -1 ↔ ¬ ∃ x : ZMod p, x ^ 2 - b * x + c = 0 :=
  ZMod.nonsquare_iff_jacobiSym_eq_neg_one.trans
    (not_congr (quadratic_root_iff_discriminant_square b c (D : ZMod p) hD h2).symm)

private theorem discriminant_square_insufficient_at_two :
    IsSquare (1 : ZMod 2) ∧ ¬ ∃ x : ZMod 2, x ^ 2 - x + 1 = 0 := by
  constructor
  · exact ⟨1, by simp⟩
  · decide +kernel

#print axioms jacobi_neg_one_iff_no_quadratic_root

end TenthDiscriminant.Phase403
