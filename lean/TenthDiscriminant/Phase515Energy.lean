import TenthDiscriminant.Phase514Energy

namespace TenthDiscriminant.Phase515
open Matrix Finset
noncomputable section

/-- N rows spaced g apart and H points with two real coordinates each.
This is the dimension comparison behind the projection obstruction.
The count and shell width estimates are explicit hypotheses. -/
theorem spacing_budget (t L g H N : ℕ) (ht : 0 < t) (hg : 0 < g)
    (rows : t^4 ≤ 57*g*N) (shell : H^2 ≤ 22^2*t^2*L)
    (spacing : (5016*g)^2*L ≤ t^6) : 4*H ≤ N := by
  have scaled : (57*g*(4*H))^2 ≤ (t^4)^2 := by
    calc
      _ = (57*g*4)^2 * H^2 := by ring
      _ ≤ (57*g*4)^2 * (22^2*t^2*L) := Nat.mul_le_mul_left _ shell
      _ = t^2 * ((5016*g)^2*L) := by ring
      _ ≤ t^2 * t^6 := Nat.mul_le_mul_left _ spacing
      _ = _ := by ring
  have linear : 57*g*(4*H) ≤ t^4 := by
    by_contra! h
    exact (not_lt_of_ge scaled) (Nat.pow_lt_pow_left h (by decide))
  exact Nat.le_of_mul_le_mul_left (linear.trans rows) (by positivity)

/-- At gap t the spacing test holds from 172 onward whenever 5L ≤ t. -/
theorem linear_spacing (t L : ℕ) (ht : 172 ≤ t) (logSize : 5*L ≤ t) :
    (5016*t)^2*L ≤ t^6 := by
  have cube : 5016^2 ≤ 5*t^3 := by
    have h := Nat.pow_le_pow_left ht 3
    nlinarith
  calc
    _ = t^2 * (5016^2 * L) := by ring
    _ ≤ t^2 * (5*t^3 * L) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right L cube)
    _ = t^5 * (5*L) := by ring
    _ ≤ t^5 * t := Nat.mul_le_mul_left _ logSize
    _ = _ := by ring

/-- Apply the spacing test to unit rows with at least 98% of their squared
norm on the shell. This result is conditional on the geometric estimates. -/
theorem spaced_shell_obstruction {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (V : Matrix ι κ ℝ) (P : Finset κ) (t L g H : ℕ) (ht : 0 < t) (hg : 0 < g)
    (rows : t^4 ≤ 57*g*Fintype.card ι) (shell : H^2 ≤ 22^2*t^2*L)
    (spacing : (5016*g)^2*L ≤ t^6)
    (hp : 0 < P.card) (coords : P.card = 2*H)
    (unitRows : ∀ i, (V * V.transpose) i i = 1)
    (mass : ∀ i, (98/100:ℝ) ≤ ∑ a ∈ P, V i a ^ 2) :
    (9/10:ℝ) ≤ (∑ i, ∑ j ∈ univ.erase i, ((V * V.transpose) i j)^2) / Fintype.card ι := by
  have room := spacing_budget t L g H _ ht hg rows shell spacing
  exact Phase514.shell_obstruction V P hp (by omega) unitRows mass

/-- Conditional finite specialization. The geometric shell estimate is a separate input. -/
theorem spaced_energy {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (V : Matrix ι κ ℝ) (P : Finset κ) (hn : Fintype.card ι = 90866)
    (hp : P.card = 3480) (hu : ∀ i, (V * V.transpose) i i = 1)
    (hm : ∀ i, (98/100:ℝ) ≤ ∑ a ∈ P, V i a ^ 2) :
    (24:ℝ)*Fintype.card ι ≤ ∑ i, ∑ j ∈ univ.erase i, ((V * V.transpose) i j)^2 := by
  have h := Phase514.off_diagonal_energy V P (by omega) hu (98/100) (by norm_num) hm
  rw [hn,hp] at h
  rw [hn]
  push_cast at h ⊢
  linarith

end
end TenthDiscriminant.Phase515
