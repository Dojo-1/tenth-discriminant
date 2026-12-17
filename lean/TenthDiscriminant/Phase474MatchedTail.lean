import TenthDiscriminant.PrimeMassLower

namespace TenthDiscriminant.Phase474
set_option autoImplicit false
noncomputable section

theorem floor_square_gap (R p : Nat) (hp : 0 < p) :
    squareMass R / (p : Real)^2 - floorSquareSum R p ≤
      2 * triangularMass R / p := by
  rw [← sum_range_real_sq_eq_squareMass, ← sum_range_real_eq_triangularMass]
  unfold floorSquareSum
  rw [Nat.cast_sum, Finset.mul_sum, Finset.sum_div, Finset.sum_div,
      ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro r _
  have hp' : (0 : Real) < p := by exact_mod_cast hp
  have hd : ((r / p : Nat) : Real) ≤ (r : Real) / p := Nat.cast_div_le
  have hu : (r : Real) / p ≤ ((r / p : Nat) : Real) + 1 := by
    apply (div_le_iff₀ hp').2
    have hn : r ≤ (r / p + 1) * p := ((Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (r / p))).le
    exact_mod_cast hn
  rw [Nat.cast_pow, ← div_pow, mul_div_assoc (2 : Real)]
  have h := mul_le_mul_of_nonneg_right
    (show (r : Real) / p - ((r / p : Nat) : Real) ≤ 1 by linarith)
    (show (0 : Real) ≤ (r : Real) / p + ((r / p : Nat) : Real) by positivity)
  nlinarith only [h, hd]

def matchedMass (R S P : Nat) : Real :=
  ((S : Real) - 1 / 2) * factorialLargeLinearMass R P -
    (∑ p ∈ largeFactorialPrimes R P, squareMass R / (p : Real)^2 * Real.log p) / 2

theorem matched_gap (R S P : Nat) (hP : 2 ≤ P) (hRS : R ≤ P * S) :
    2 * (largeValuationMass R S P - matchedMass R S P) =
      ∑ p ∈ largeFactorialPrimes R P,
        (squareMass R / (p : Real)^2 - floorSquareSum R p) * Real.log p := by
  rw [largeValuationMass_eq R S P hP hRS]
  unfold matchedMass largeQuadraticLoss
  simp only [sub_mul, Finset.sum_sub_distrib]
  ring

theorem matched_bounds (R S P : Nat) (hP : 2 ≤ P) (hRS : R ≤ P * S) :
    0 ≤ 2 * (largeValuationMass R S P - matchedMass R S P) ∧
    2 * (largeValuationMass R S P - matchedMass R S P) ≤
      2 * triangularMass R * ∑ p ∈ largeFactorialPrimes R P, Real.log p / p := by
  rw [matched_gap R S P hP hRS, Finset.mul_sum]
  constructor
  · apply Finset.sum_nonneg
    intro p hp
    have h := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    exact mul_nonneg (sub_nonneg.mpr (floorSquareSum_le_squareMass_div R p))
      (Real.log_nonneg (by exact_mod_cast h.one_le))
  · apply Finset.sum_le_sum
    intro p hp
    have h := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    calc
      _ ≤ 2 * triangularMass R / p * Real.log p :=
        mul_le_mul_of_nonneg_right (floor_square_gap R p h.pos)
          (Real.log_nonneg (by exact_mod_cast h.one_le))
      _ = _ := by ring

end
end TenthDiscriminant.Phase474

#print axioms TenthDiscriminant.Phase474.matched_gap
#print axioms TenthDiscriminant.Phase474.matched_bounds
