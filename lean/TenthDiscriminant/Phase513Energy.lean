import TenthDiscriminant.Phase512Energy

namespace TenthDiscriminant.Phase513
open Matrix Finset
noncomputable section

/-- Subtract the unit diagonal from the full correlation energy. -/
theorem off_diagonal_energy {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (V : Matrix ι κ ℝ) (P : Finset κ) (hp : 0 < P.card)
    (hu : ∀ i, (V * V.transpose) i i = 1)
    (α : ℝ) (ha : 0 ≤ α) (hm : ∀ i, α ≤ ∑ a ∈ P, V i a ^ 2) :
    ((Fintype.card ι : ℝ)*α)^2 ≤ (P.card : ℝ) *
      ((Fintype.card ι : ℝ) + ∑ i, ∑ j ∈ univ.erase i, ((V * V.transpose) i j)^2) := by
  have ht := sum_le_sum (s := univ) (fun i _ => hm i)
  rw [sum_comm] at ht
  simp only [sum_const,card_univ,nsmul_eq_mul] at ht
  have hh := (pow_le_pow_left₀ (by positivity) ht 2).trans (Phase512.projection_energy V P hp)
  have he (i : ι) : (∑ j, ((V * V.transpose) i j)^2) =
      1 + ∑ j ∈ univ.erase i, ((V * V.transpose) i j)^2 := by
    conv_lhs => rw [← add_sum_erase _ _ (mem_univ i)]
    rw [hu i, one_pow]
  simp_rw [he] at hh
  simpa only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one] using hh

/-- Conditional finite specialization. The geometric shell estimate is a separate input. -/
theorem spaced_energy {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (V : Matrix ι κ ℝ) (P : Finset κ) (hn : Fintype.card ι = 95704)
    (hp : P.card = 3352) (hu : ∀ i, (V * V.transpose) i i = 1)
    (hm : ∀ i, (98/100:ℝ) ≤ ∑ a ∈ P, V i a ^ 2) :
    (26:ℝ)*Fintype.card ι ≤ ∑ i, ∑ j ∈ univ.erase i, ((V * V.transpose) i j)^2 := by
  have h := off_diagonal_energy V P (by omega) hu (98/100) (by norm_num) hm
  rw [hn,hp] at h
  rw [hn]
  push_cast at h ⊢
  linarith

end
end TenthDiscriminant.Phase513
