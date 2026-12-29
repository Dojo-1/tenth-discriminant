import TenthDiscriminant.Phase517Jets

namespace TenthDiscriminant.Phase518
open Finset Matrix FirstCertificate
noncomputable section

variable {α ι : Type} [Fintype α] [Fintype ι]

/-- Two real coordinates of the ordinary derivative of z^r. -/
def component (r h : ℕ) (z : ℂ) (b : Bool) : ℝ :=
  (r.descFactorial h : ℝ) * (if b then (z^(r-h)).im else (z^(r-h)).re)

theorem pair_energy (r h : ℕ) (z : ℂ) :
    ∑ b : Bool, component r h z b ^ 2 = Phase517.jet r h ‖z‖ := by
  have pair (w : ℂ) : ‖w‖^2 = w.re*w.re + w.im*w.im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  unfold Phase517.jet
  rw [mul_pow, ← norm_pow, pair]
  simp [Fintype.sum_bool, component]
  <;> ring

/-- Order zero in the index means the highest derivative. -/
def energy (z : α → ℂ) (r m : ℕ) : ℝ :=
  ∑ j ∈ range (m+1), ∑ a, Phase517.jet r (m-j) ‖z a‖

/-- The order-zero derivative at a single nonzero point suffices. -/
theorem energy_pos (z : α → ℂ) (r m : ℕ) (b : α) (hb : 0 < ‖z b‖) :
    0 < energy z r m := by
  unfold energy
  apply sum_pos' (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  refine ⟨m, mem_range.mpr (by omega), ?_⟩
  apply sum_pos' (fun _ _ => sq_nonneg _)
  refine ⟨b, mem_univ _, ?_⟩
  simp only [Phase517.jet, Nat.sub_self, Nat.descFactorial_zero, Nat.cast_one, one_mul]
  positivity

def rows (z : α → ℂ) (r : ι → ℕ) (m : ℕ) :
    Matrix ι (Fin (m+1) × α × Bool) ℝ :=
  fun i c => component (r i) (m-c.1.val) (z c.2.1) c.2.2 /
    Real.sqrt (energy z (r i) m)

/-- The same denominator is used on every coordinate of the row. -/
theorem unit_diagonal (z : α → ℂ) (r : ι → ℕ) (m : ℕ) (i : ι)
    (hp : 0 < energy z (r i) m) :
    (rows z r m * (rows z r m).transpose) i i = 1 := by
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, ← sq, rows, div_pow, Real.sq_sqrt hp.le]
  rw [← Finset.sum_div, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, pair_energy]
  have eq := Fin.sum_univ_eq_sum_range
    (fun j => ∑ a, Phase517.jet (r i) (m-j) ‖z a‖) (m+1)
  rw [eq]
  exact div_self hp.ne'

def columns (m : ℕ) (P : Finset α) : Finset (Fin (m+1) × α × Bool) :=
  ({0} : Finset (Fin (m+1))) ×ˢ (P ×ˢ (univ : Finset Bool))

theorem column_count (m : ℕ) (P : Finset α) :
    (columns m P).card = 2 * P.card := by
  simp [columns, Nat.mul_comm]

theorem projected (z : α → ℂ) (r : ι → ℕ) (m : ℕ) (i : ι) (P : Finset α)
    (hp : 0 < energy z (r i) m) :
    (∑ c ∈ columns m P, rows z r m i c ^ 2) =
      (∑ a ∈ P, Phase517.jet (r i) m ‖z a‖) / energy z (r i) m := by
  simp only [rows, div_pow, Real.sq_sqrt hp.le]
  rw [← Finset.sum_div]
  simp only [columns, sum_product, sum_singleton, Fin.val_zero, Nat.sub_zero, pair_energy]

variable [DecidableEq α] [DecidableEq ι]

/-- Concentration now applies to a concrete matrix. The only shell
cardinality input beyond Phase 517 is that some point remains. -/
theorem gram_bound (z : α → ℂ) (r : ι → ℕ) (m D : ℕ) (Q : Finset α)
    (large : 873600000 ≤ D)
    (gap : ∀ i, m + 2 * Phase485.S28 D ≤ r i)
    (inside : ∀ a, ‖z a‖ ≤ Phase516.radius516 D)
    (boundary : ∃ a, ‖z a‖ = Phase516.radius516 D)
    (count : Q.card ≤ D) (retained : 0 < (univ \ Q).card)
    (outside : ∀ a ∈ Q, (Phase516.radius516 D : ℝ)^2 * Real.log D ≤
      Phase485.S28 D * ((Phase516.radius516 D : ℝ)^2 - ‖z a‖^2)) :
    ((Fintype.card ι : ℝ)*(981/1000))^2 ≤
      (2 * ((univ \ Q).card : ℝ)) * ((Fintype.card ι : ℝ) +
        ∑ i, ∑ j ∈ univ.erase i, ((rows z r m * (rows z r m).transpose) i j)^2) := by
  obtain ⟨b,hb⟩ := boundary
  obtain ⟨_,_,_,_,hr,_⟩ := Phase516.stronger_dimensions_873600000 D large
  have hbpos : 0 < ‖z b‖ := by
    rw [hb]
    exact_mod_cast (show 0 < Phase516.radius516 D by omega)
  have pos (i : ι) := energy_pos z (r i) m b hbpos
  have mass (i : ι) : (981/1000:ℝ) ≤
      ∑ c ∈ columns m (univ \ Q), rows z r m i c ^ 2 := by
    rw [projected z r m i _ (pos i)]
    apply (le_div_iff₀ (pos i)).mpr
    exact Phase517.shell_share univ Q (fun a => ‖z a‖) D (r i) m large (gap i)
      (fun a _ => ⟨norm_nonneg _, inside a⟩) ⟨b,mem_univ _,hb⟩
      (subset_univ Q) count outside
  have h := Phase514.off_diagonal_energy (rows z r m) (columns m (univ \ Q))
    (by rw [column_count]; omega) (fun i => unit_diagonal z r m i (pos i))
    (981/1000) (by norm_num) mass
  rw [column_count, Nat.cast_mul, Nat.cast_ofNat] at h
  exact h

end
end TenthDiscriminant.Phase518

#print axioms TenthDiscriminant.Phase518.pair_energy
#print axioms TenthDiscriminant.Phase518.energy_pos
#print axioms TenthDiscriminant.Phase518.unit_diagonal
#print axioms TenthDiscriminant.Phase518.column_count
#print axioms TenthDiscriminant.Phase518.projected
#print axioms TenthDiscriminant.Phase518.gram_bound
