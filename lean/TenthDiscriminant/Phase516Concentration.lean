import TenthDiscriminant.Phase515Energy

namespace TenthDiscriminant.Phase516
open Finset Matrix
noncomputable section

/-- Index the derivative energies backwards, starting with the highest
derivative. Summing the one-step contraction bounds all lower orders. -/
theorem derivative_tail (E : ℕ → ℝ) (m : ℕ)
    (nonnegative : ∀ j, 0 ≤ E j)
    (decay : ∀ j < m, E (j+1) ≤ (18/1000:ℝ) * E j) :
    (∑ j ∈ range (m+1), E j) - E 0 ≤
      (18/1000:ℝ) * ∑ j ∈ range (m+1), E j := by
  have lower := sum_le_sum (s := range m) (fun j hj => decay j (mem_range.mp hj))
  rw [← mul_sum] at lower
  have split : (∑ j ∈ range (m+1), E j) =
      (∑ j ∈ range m, E (j+1)) + E 0 := by
    clear lower decay
    induction m with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ E (n+1), sum_range_succ (fun j => E (j+1)) n, ih]
      ring
  have last := sum_range_succ E m
  linarith only [lower,split,last,nonnegative m]

/-- At most D excluded points, each carrying at most 1/D² of the
normalized energy, cost at most one thousandth when D ≥ 1000. -/
theorem excluded_mass {α : Type} (P : Finset α) (w : α → ℝ) (D : ℕ)
    (large : 1000 ≤ D) (count : P.card ≤ D)
    (small : ∀ z ∈ P, w z ≤ 1/(D:ℝ)^2) :
    ∑ z ∈ P, w z ≤ (1/1000:ℝ) := by
  have hd : (1000:ℝ) ≤ D := by exact_mod_cast large
  have positive : (0:ℝ) < D := by linarith
  calc
    _ ≤ ∑ _z ∈ P, 1/(D:ℝ)^2 := sum_le_sum small
    _ = (P.card:ℝ) * (1/(D:ℝ)^2) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (D:ℝ) * (1/(D:ℝ)^2) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast count) (by positivity)
    _ = 1/(D:ℝ) := by field_simp <;> ring
    _ ≤ _ := one_div_le_one_div_of_le (by norm_num) hd

/-- The measured loss budget is 18 thousandths below the top derivative
plus one thousandth outside the shell. This leaves 981 thousandths. -/
theorem shell_mass (E : ℕ → ℝ) (m : ℕ) (retained : ℝ)
    (nonnegative : ∀ j, 0 ≤ E j)
    (unitEnergy : (∑ j ∈ range (m+1), E j) = 1)
    (decay : ∀ j < m, E (j+1) ≤ (18/1000:ℝ) * E j)
    (excluded : E 0 - retained ≤ 1/1000) :
    (981/1000:ℝ) ≤ retained := by
  have tail := derivative_tail E m nonnegative decay
  rw [unitEnergy] at tail
  linarith only [tail,excluded]

/-- Substitute the derivative and spatial estimates for the previous
98 percent assumption. The identification with actual jet energies is
still an input, as is the shell count. -/
theorem energy_from_decay {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (V : Matrix ι κ ℝ) (P : Finset κ) (E : ι → ℕ → ℝ) (m : ℕ)
    (hp : 0 < P.card) (room : 2*P.card ≤ Fintype.card ι)
    (unitRows : ∀ i, (V * V.transpose) i i = 1)
    (nonnegative : ∀ i j, 0 ≤ E i j)
    (unitEnergy : ∀ i, (∑ j ∈ range (m+1), E i j) = 1)
    (decay : ∀ i, ∀ j < m, E i (j+1) ≤ (18/1000:ℝ) * E i j)
    (excluded : ∀ i, E i 0 - (∑ a ∈ P, V i a ^ 2) ≤ 1/1000) :
    (9/10:ℝ) ≤ (∑ i, ∑ j ∈ univ.erase i, ((V * V.transpose) i j)^2) / Fintype.card ι := by
  apply Phase514.shell_obstruction V P hp room unitRows
  intro i
  exact le_trans (by norm_num : (98/100:ℝ) ≤ 981/1000)
    (shell_mass (E i) m _ (nonnegative i) (unitEnergy i) (decay i) (excluded i))

end
end TenthDiscriminant.Phase516
