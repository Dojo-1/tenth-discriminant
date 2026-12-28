import TenthDiscriminant.Phase512Energy

namespace TenthDiscriminant.Phase514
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
    (V : Matrix ι κ ℝ) (P : Finset κ) (hn : Fintype.card ι = 92460)
    (hp : P.card = 3216) (hu : ∀ i, (V * V.transpose) i i = 1)
    (hm : ∀ i, (98/100:ℝ) ≤ ∑ a ∈ P, V i a ^ 2) :
    (26:ℝ)*Fintype.card ι ≤ ∑ i, ∑ j ∈ univ.erase i, ((V * V.transpose) i j)^2 := by
  have h := off_diagonal_energy V P (by omega) hu (98/100) (by norm_num) hm
  rw [hn,hp] at h
  rw [hn]
  push_cast at h ⊢
  linarith

/-- A shell with at most half as many coordinates as rows forces a
uniform positive mean energy. The dimensions may change at each scale. -/
theorem shell_obstruction {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (V : Matrix ι κ ℝ) (P : Finset κ) (hp : 0 < P.card)
    (hs : 2*P.card ≤ Fintype.card ι)
    (hu : ∀ i, (V * V.transpose) i i = 1)
    (hm : ∀ i, (98/100:ℝ) ≤ ∑ a ∈ P, V i a ^ 2) :
    (9/10:ℝ) ≤ (∑ i, ∑ j ∈ univ.erase i, ((V * V.transpose) i j)^2) / Fintype.card ι := by
  have hn : (0:ℝ) < Fintype.card ι := by exact_mod_cast (show 0 < Fintype.card ι by omega)
  have hc : (0:ℝ) < P.card := by exact_mod_cast hp
  have hh : 2*(P.card:ℝ) ≤ Fintype.card ι := by exact_mod_cast hs
  have he := off_diagonal_energy V P hp hu (98/100) (by norm_num) hm
  apply (le_div_iff₀ hn).mpr
  by_contra! hbad
  nlinarith only [mul_lt_mul_of_pos_left hbad hc,he, mul_le_mul_of_nonneg_right hh hn.le, mul_pos hc hn]

/-- Infinitely recurring shell concentration excludes summable mean energy. -/
theorem recurring_shell_not_summable (E : ℕ → ℝ)
    (h : ∀ N : ℕ, ∃ n ≥ N, ∃ r c : ℕ, ∃ V : Matrix (Fin r) (Fin c) ℝ,
      ∃ P : Finset (Fin c), 0 < P.card ∧ 2*P.card ≤ Fintype.card (Fin r) ∧
        (∀ i, (V * V.transpose) i i = 1) ∧
        (∀ i, (98/100:ℝ) ≤ ∑ a ∈ P, V i a ^ 2) ∧
        E n = (∑ i, ∑ j ∈ univ.erase i, ((V * V.transpose) i j)^2) / Fintype.card (Fin r)) :
    ¬ Summable E := by
  intro he
  have ht := he.tendsto_atTop_zero.eventually (gt_mem_nhds (show (0:ℝ) < 9/10 by norm_num))
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 ht
  obtain ⟨n,hn,r,c,V,P,hp,hs,hu,hm,hE⟩ := h N
  have hl := hN n hn
  change E n < 9/10 at hl
  rw [hE] at hl
  exact (not_lt_of_ge (shell_obstruction V P hp hs hu hm)) hl

end
end TenthDiscriminant.Phase514
