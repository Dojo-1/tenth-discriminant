import TenthDiscriminant.GramMatrix

namespace TenthDiscriminant.Phase512
open Matrix Finset
noncomputable section

/-- A common set of real feature coordinates forces correlation energy.
Apply to unit rows. Multiplying the trace features by a common scalar
before row normalization does not change the estimate. -/
theorem projection_energy {ι κ : Type} [Fintype ι] [Fintype κ]
    (V : Matrix ι κ ℝ) (P : Finset κ) (hp : 0 < P.card) :
    (∑ a ∈ P, ∑ i, V i a ^ 2)^2 ≤
      (P.card : ℝ) * ∑ i, ∑ j, ((V * V.transpose) i j)^2 := by
  classical
  let G := V * V.transpose
  let H := V.transpose * V
  have swap : (∑ a, ∑ b, H a b ^ 2) = ∑ i, ∑ j, G i j ^ 2 := by
    have frob {α : Type} [Fintype α] (M : Matrix α α ℝ) :
        (∑ i, ∑ j, M i j ^ 2) = Matrix.trace (M * M.transpose) := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, sq]
    rw [frob, frob]
    have ht : H.transpose = H := by simp [H]
    have gt : G.transpose = G := by simp [G]
    rw [ht, gt]
    unfold H G
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm V.transpose]
    simp only [Matrix.mul_assoc]
  have hd (a : κ) : (∑ i, V i a ^ 2) = H a a := by
    simp [H, Matrix.mul_apply, sq]
  simp_rw [hd]
  have cap : (∑ a ∈ P, H a a ^ 2) ≤ ∑ a, ∑ b, H a b ^ 2 := by
    apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ P)
      (fun a _ _ => sq_nonneg (H a a)))
    apply sum_le_sum
    intro a _
    exact single_le_sum (f := fun b => H a b ^ 2) (fun b _ => sq_nonneg _) (mem_univ a)
  have hc : (0:ℝ) < P.card := by exact_mod_cast hp
  let m := (∑ a ∈ P, H a a) / (P.card:ℝ)
  have hm : (P.card:ℝ)*m = ∑ a ∈ P, H a a := by unfold m; field_simp
  have hn := sum_nonneg (s := P) (fun a _ => sq_nonneg (H a a - m))
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    sum_const, nsmul_eq_mul] at hn
  have hh : (P.card:ℝ)*m^2 ≤ ∑ a ∈ P, H a a ^ 2 := by
    rw [← hm] at hn
    linarith only [hn]
  rw [← hm, mul_pow]
  calc
    _ = (P.card:ℝ)*((P.card:ℝ)*m^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hh.trans (cap.trans_eq swap)) hc.le

end
end TenthDiscriminant.Phase512
