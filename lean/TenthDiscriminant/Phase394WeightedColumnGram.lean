import TenthDiscriminant.GramDivisibility

/-!
Phase394: finite rectangular weighted Gram divisibility. Candidate Lean
source, not compiled in this research round. Generalizes the first
expansion in pinned Mathlib Matrix.det_mul to rectangular products.
No new axiom, field classification, rank surrogate, or source premise.
-/
namespace TenthDiscriminant.Phase394

open scoped BigOperators
open Matrix Equiv Equiv.Perm Finset Function
set_option autoImplicit false
noncomputable section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

/-- Every column selection, including noninjective ones. -/
def selection (A : Matrix ι κ Int) (f : ι → κ) :
    Matrix ι ι Int := fun i j => A i (f j)

local notation "ε " σ:arg => (Equiv.Perm.sign σ : Int)

/-- Exact determinant of a rectangular product, expanded over all maps.
Grouping over maps rather than subsets avoids a choice of ordering of a
column subset and any division by a factorial. -/
theorem det_rect_product_expansion (A : Matrix ι κ Int)
    (C : Matrix κ ι Int) :
    (A * C).det =
      ∑ f : ι → κ, (selection A f).det * ∏ i : ι, C (f i) i := by
  classical
  calc
    (A * C).det =
        ∑ f : ι → κ, ∑ σ : Perm ι,
          ε σ * ∏ i : ι, A (σ i) (f i) * C (f i) i := by
            simp only [Matrix.det_apply', Matrix.mul_apply, prod_univ_sum,
              mul_sum, Fintype.piFinset_univ, Int.cast_id]
            rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro f hf
      rw [Matrix.det_apply', Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro σ hσ
      simp only [selection, Finset.prod_mul_distrib, Int.cast_id]
      ring

/-- Repeated selections contribute zero; no independence is inferred from
counting available columns alone. -/
theorem selection_det_zero_of_not_injective (A : Matrix ι κ Int)
    (f : ι → κ) (hf : ¬ Function.Injective f) :
    (selection A f).det = 0 := by
  classical
  obtain ⟨i,j,hij,hne⟩ : ∃ i j, f i = f j ∧ i ≠ j := by
    unfold Function.Injective at hf
    push_neg at hf
    exact hf
  exact Matrix.det_zero_of_column_eq hne (fun k => by simp [selection,hij])

/-- The diagonal coefficients already contain the squared column scale.
The remaining pairing coefficients are arbitrary integers, not assumed
positive or units. -/
def weightedGram (A : Matrix ι κ Int) (b : κ → Int)
    (p : Int) (w : κ → Nat) : Matrix ι ι Int :=
  A * Matrix.diagonal (fun c => p^(2*w c)*b c) * A.transpose

/-- Every injective selection pays at least the named weight budget.
Noninjective selections vanish. Thus the original residual Gram pays
the column exponent twice, even if its determinant is zero. -/
theorem weightedGram_det_dvd (A : Matrix ι κ Int) (b : κ → Int)
    (p : Int) (w : κ → Nat) (I : Nat)
    (hmin : ∀ f : ι → κ, Function.Injective f →
      I ≤ ∑ i : ι, w (f i)) :
    p^(2*I) ∣ (weightedGram A b p w).det := by
  classical
  unfold weightedGram
  rw [Matrix.mul_assoc, det_rect_product_expansion]
  apply Finset.dvd_sum
  intro f hf
  by_cases hinj : Function.Injective f
  · have hsum : 2*I ≤ ∑ i : ι, 2*w (f i) := by
      rw [← Finset.mul_sum]
      exact Nat.mul_le_mul_left 2 (hmin f hinj)
    have hprod :
        (∏ i : ι, (Matrix.diagonal (fun c => p^(2*w c)*b c) *
            A.transpose) (f i) i) =
          p^(∑ i : ι, 2*w (f i)) *
            ∏ i : ι, b (f i) * A i (f i) := by
      calc
        _ = ∏ i : ι, p^(2*w (f i))*(b (f i)*A i (f i)) := by
          apply Finset.prod_congr rfl
          intro i hi
          simp [Matrix.diagonal_mul, Matrix.transpose_apply, mul_assoc]
        _ = _ := by
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rw [hprod]
    have hp : p^(2*I) ∣ p^(∑ i : ι, 2*w (f i)) :=
      pow_dvd_pow p hsum
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hp _) _
  · rw [selection_det_zero_of_not_injective A f hinj, zero_mul]
    exact dvd_zero _

/-- Exact row-and-column extraction. The single congruence identity is
the non-overlap premise. Neither two standalone divisibility statements
nor an independent index sum can replace it. -/
theorem joint_row_column_det_dvd
    (G U : Matrix ι ι Int) (A : Matrix ι κ Int) (b : κ → Int)
    (p : Int) (a : ι → Nat) (w : κ → Nat) (I : Nat)
    (hU : U.det = 1)
    (hfactor : U * G * U.transpose =
      Matrix.diagonal (fun i => p^a i) * weightedGram A b p w *
        Matrix.diagonal (fun i => p^a i))
    (hmin : ∀ f : ι → κ, Function.Injective f →
      I ≤ ∑ i : ι, w (f i)) :
    p^(2*((∑ i : ι, a i)+I)) ∣ G.det := by
  obtain ⟨v,hv⟩ := weightedGram_det_dvd A b p w I hmin
  have hd := congrArg Matrix.det hfactor
  simp only [Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose,
    hU, one_mul, mul_one] at hd
  have hpow : (∏ i : ι, p^a i) = p^(∑ i : ι, a i) := by
    simpa using (Finset.prod_pow_eq_pow_sum Finset.univ a p)
  rw [hpow,hv] at hd
  refine ⟨v,?_⟩
  calc
    G.det = p^(∑ i : ι, a i) * (p^(2*I)*v) *
        p^(∑ i : ι, a i) := hd
    _ = p^(2*((∑ i : ι, a i)+I))*v := by
      rw [show 2*((∑ i : ι, a i)+I) =
          (∑ i : ι, a i)+2*I+(∑ i : ι, a i) by omega]
      simp only [pow_add]
      ring

end
end TenthDiscriminant.Phase394

#print axioms TenthDiscriminant.Phase394.det_rect_product_expansion
#print axioms TenthDiscriminant.Phase394.selection_det_zero_of_not_injective
#print axioms TenthDiscriminant.Phase394.weightedGram_det_dvd
#print axioms TenthDiscriminant.Phase394.joint_row_column_det_dvd
