import TenthDiscriminant.Phase498Bridge
import TenthDiscriminant.Phase484Aspect28Geometry

/-! A common real change of rows for the original arithmetic Gram.
No independence between sections is assumed. -/
namespace TenthDiscriminant.Phase499
open Polynomial
open scoped Classical ComplexConjugate BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

private theorem eval_mono499 (r s j : Nat) (z : Complex) :
    ((derivative^[j]) (X^r*C (conj z)^s)).eval z = derivativeRow r s j z := by
  rw [← map_pow,mul_comm,iterate_derivative_C_mul,iterate_derivative_X_pow_eq_C_mul]
  simp only [eval_mul,eval_C,eval_pow,eval_X]
  by_cases hj : j ≤ r
  · simp [derivativeRow,hj]
    push_cast
    ring
  · have hz : (r.descFactorial j : Complex)=0 := by
      rw [Nat.descFactorial_of_lt (by omega)]
      norm_num
    simp [derivativeRow,hj,hz]


section
variable {R S : ℕ}

def jet (A : Matrix (Fin (R*S)) (Fin (R*S)) ℝ) (i : Fin (R*S)) (j : ℕ) (z : ℂ) :=
  ∑ k : Fin (R*S), (A i k : ℂ) * derivativeRow (k.val/S) (k.val%S) j z

private theorem feature_square {n : ℕ} {ι : Type} [Fintype ι]
    (A : Matrix (Fin n) (Fin n) ℝ) (F : Matrix (Fin n) ι ℝ) (i : Fin n) :
    (A * (F * F.transpose) * A.transpose) i i =
      ∑ c : ι, (∑ k : Fin n, A i k * F k c)^2 := by
  rw [← Matrix.mul_assoc A F, Matrix.mul_assoc (A * F), ← Matrix.transpose_mul]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, sq]

/-- The factor two belongs to the trace form. -/
theorem diagonal (P : Finset ℂ) (A : Matrix (Fin (R*S)) (Fin (R*S)) ℝ)
    (i : Fin (R*S)) :
    (A * rectangularTraceGram P S R S * A.transpose) i i =
      2 * ∑ c : Fin S × P, ‖jet A i c.1 c.2‖^2 := by
  rw [rectangularTraceGram, traceGramMatrix_factorization]
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, mul_add, add_mul,
    Matrix.add_apply, feature_square, two_mul]
  congr 1 <;> rw [← Finset.sum_add_distrib] <;> apply Finset.sum_congr rfl <;> intro c _
  all_goals
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [jet, Complex.re_sum, Complex.im_sum, traceRealFeatures, traceImagFeatures, sq]

end

section
variable (R S rho : ℕ) (active : Fin (R*S) → Prop) [DecidablePred active]

def mixed : Matrix (Fin (R*S)) (Fin (R*S)) ℝ :=
  fun i k => if active i then Phase498.matrix R S (S-1) ((rho : ℤ)^2) active i k
    else (RadialOperator.matrix R S (rho^2/2 : ℕ) i k : ℝ)

variable (valid : ∀ i, active i → S-1+i.val%S ≤ i.val/S)
include valid

theorem mixed_det : (mixed R S rho active).det = 1 := by
  have ht : (mixed R S rho active).BlockTriangular
      (OrderDual.toDual : Fin (R*S) → OrderDual (Fin (R*S))) := by
    intro i k h
    unfold mixed
    split
    · exact Phase498.lower_triangular R S (S-1) ((rho : ℤ)^2) active valid h
    · rw [RadialOperator.lower_triangular R S (rho^2/2 : ℕ) h, Int.cast_zero]
  have hd (i : Fin (R*S)) : mixed R S rho active i i = 1 := by
    unfold mixed
    split
    · exact Phase498.diagonal_one R S (S-1) ((rho : ℤ)^2) active valid i
    · rw [RadialOperator.diagonal_one, Int.cast_one]
  rw [Matrix.det_of_lowerTriangular _ ht]
  simp [hd]

def envelope (rho S b r s : ℕ) : ℝ :=
  (r.descFactorial (S-1) : ℝ) * (rho : ℝ)^(r-(S-1)-s+2*s) *
    Phase498.sectionConstant b ^ s

theorem active_diagonal (P : Finset ℂ) (hP : ∀ z ∈ P, ‖z‖ ≤ (rho : ℝ))
    (hS : 0 < S) (hs : 64*rho ≤ 15*S) (i : Fin (R*S)) (ha : active i)
    (b : ℕ) (hb : 0 < b) (hr : S-1+i.val%S+2*(b*S) ≤ i.val/S) :
    let A := mixed R S rho active
    (A * rectangularTraceGram P S R S * A.transpose) i i ≤
      2*(P.card : ℝ)*S*(envelope rho S b (i.val/S) (i.val%S))^2 := by
  dsimp only
  rw [diagonal]
  calc
    _ ≤ 2 * ∑ _c : Fin S × P, (envelope rho S b (i.val/S) (i.val%S))^2 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro c _
      apply pow_le_pow_left₀ (norm_nonneg _)
      have h := Phase498.matrix_jet_bound R S (S-1) b rho active valid i ha hb hS hr
        c.2 (hP _ c.2.property) hs c.1 (by have := c.1.isLt; omega)
      simpa only [jet, mixed, if_pos ha, eval_mono499, envelope] using h
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_coe, nsmul_eq_mul, Nat.cast_mul]
      ring

omit valid in
theorem inactive_diagonal (Q : Finset (ℤ × ℤ)) (D : ℕ) (hD : 0 < D)
    (i : Fin (R*S)) (ha : ¬ active i) :
    let A := mixed R S rho active
    (A * rectangularTraceGram (Q.image (pairEval D)) S R S * A.transpose) i i =
      ((RadialOperator.gram Q D S R S (rho^2/2 : ℕ)).map (Int.castRingHom ℝ)) i i := by
  dsimp only
  rw [RadialOperator.real_cast Q D S R S _ hD]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, mixed, if_neg ha,
    Matrix.map_apply, Int.coe_castRingHom]

/-- Every active row may use its own section. The remaining rows retain
the earlier radial and derivative estimate on the same integer determinant. -/
theorem integer_log_upper (Q : Finset (ℤ × ℤ)) (D : ℕ) (hD : 0 < D)
    (hR : 1 ≤ R) (hS : 12000000 ≤ S) (hrho : 1000 ≤ rho)
    (hs : 64*rho ≤ 15*S) (hcard : 2*(R-1)+(S-1) < Q.card)
    (hbound : ∀ q ∈ Q, ‖pairEval D q‖ ≤ rho)
    (band : Fin (R*S) → ℕ) (hb : ∀ i, active i → 0 < band i)
    (hr : ∀ i, active i → S-1+i.val%S+2*(band i*S) ≤ i.val/S) :
    Real.log ((integerRectangularTraceGram Q D S R S).det : ℝ) ≤
      ∑ i : Fin (R*S), Real.log (2*(Q.card : ℝ)*S*
        (if active i then (envelope rho S (band i) (i.val/S) (i.val%S))^2
         else Phase484.rowSquareBound rho S (i.val/S) (i.val%S))) := by
  let P := Q.image (pairEval D)
  let A := mixed R S rho active
  let H := A * rectangularTraceGram P S R S * A.transpose
  have hc : P.card = Q.card := Finset.card_image_of_injective _
    (show Function.Injective (pairEval D) from latticePoint_injective D hD)
  have hP : ∀ z ∈ P, ‖z‖ ≤ (rho : ℝ) := by
    intro z hz
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz
    exact hbound q hq
  have ha : A.det = 1 := mixed_det R S rho active valid
  have hu : IsUnit A := (Matrix.isUnit_iff_isUnit_det _).mpr (ha.symm ▸ isUnit_one)
  have hp : H.PosDef := by
    have hg := rectangularTraceGram_posDef_of_point_count P S R S hR (by omega)
      le_rfl (hc.symm ▸ hcard)
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hg.mul_mul_conjTranspose_same (Matrix.vecMul_injective_iff_isUnit.mpr hu)
  have hd (i : Fin (R*S)) : 0 < H i i := real_posDef_diagonal_pos _ H hp i
  have hl := Real.log_le_log hp.det_pos (real_psd_det_le_diag (R*S) H hp.posSemidef)
  rw [Real.log_prod Finset.univ _ (fun i _ => (hd i).ne')] at hl
  have he : H.det = ((integerRectangularTraceGram Q D S R S).det : ℝ) := by
    dsimp only [H,P]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, ha, one_mul, mul_one,
      ← integerRectangularTraceGram_cast Q D S R S hD]
    exact ((Int.castRingHom ℝ).map_det _).symm
  rw [he] at hl
  refine hl.trans (Finset.sum_le_sum ?_)
  intro i _
  apply Real.log_le_log (hd i)
  by_cases hi : active i
  · rw [if_pos hi]
    have h := active_diagonal R S rho active valid P hP (by omega) hs i hi
      (band i) (hb i hi) (hr i hi)
    rw [hc] at h
    exact h
  · rw [if_neg hi]
    exact (inactive_diagonal R S rho active Q D hD i hi).trans_le
      (Phase484.actual_diagonal Q D R S rho hrho hS hs hbound i)

end


def indexOfRow (S r s : ℕ) := (r-(S-1+s))/(2*S)
def selected (S r s : ℕ) : Prop :=
  0 < indexOfRow S r s ∧ indexOfRow S r s ≤ 12

theorem section_valid (S r s : ℕ) (hS : 0 < S) (h : selected S r s) :
    S-1+s+2*(indexOfRow S r s*S) ≤ r := by
  have hp := h.1
  have ht : 0 < 2*(indexOfRow S r s*S) := by positivity
  have hu : 2*(indexOfRow S r s*S) ≤ r-(S-1+s) := by
    rw [← mul_assoc, mul_comm 2, mul_assoc]
    exact Nat.div_mul_le_self _ _
  omega

theorem twelve_sections (R S rho : ℕ) (Q : Finset (ℤ × ℤ)) (D : ℕ) (hD : 0 < D)
    (hR : 1 ≤ R) (hS : 12000000 ≤ S) (hrho : 1000 ≤ rho)
    (hs : 64*rho ≤ 15*S) (hcard : 2*(R-1)+(S-1) < Q.card)
    (hbound : ∀ q ∈ Q, ‖pairEval D q‖ ≤ rho) :
    Real.log ((integerRectangularTraceGram Q D S R S).det : ℝ) ≤
      ∑ i : Fin (R*S), Real.log (2*(Q.card : ℝ)*S*
        (if selected S (i.val/S) (i.val%S) then (envelope rho S (indexOfRow S (i.val/S) (i.val%S)) (i.val/S) (i.val%S))^2
         else Phase484.rowSquareBound rho S (i.val/S) (i.val%S))) := by
  have hv (i : Fin (R*S)) (h : selected S (i.val/S) (i.val%S)) :=
    section_valid _ _ _ (by omega) h
  exact integer_log_upper R S rho (fun i => selected S (i.val/S) (i.val%S))
    (fun i h => by have := hv i h; omega) Q D hD hR hS hrho hs hcard hbound
    (fun i => indexOfRow S (i.val/S) (i.val%S)) (fun _ h => h.1) hv


/-- The selected jet pays the same trace and point-count prefactor as
the radial estimate. Only the squared envelope needs comparison. -/
theorem relative_square (rho S b r s : ℕ) (hp : 0 < rho)
    (hS : 12000000 ≤ S) (hs : 64*rho ≤ 15*S) (hr : S-1+s ≤ r) :
    (envelope rho S b r s)^2 ≤
      Phase484.rowSquareBound rho S r s * (2*Phase498.sectionConstant b)^(2*s) := by
  have hb : (1:ℝ) ≤ Phase484.radialBase S r * 2 := by
    unfold Phase484.radialBase
    split
    · unfold Phase442.radialBand
      have hh : (0:ℝ) ≤ 64 / (Phase443.rowIndex S r : ℝ) := by positivity
      linarith
    · norm_num
  have hc : 0 ≤ Phase498.sectionConstant b := by
    unfold Phase498.sectionConstant
    positivity
  have hd := Phase484.derivative_square_le rho S r (S-1) hp hS hs (by omega) (by omega)
  have hw : Phase498.sectionConstant b ^ (2*s) ≤
      (Phase484.radialBase S r * (2*Phase498.sectionConstant b))^(2*s) := by
    apply pow_le_pow_left₀ hc
    rw [← mul_assoc]
    exact le_mul_of_one_le_left hc hb
  have he : envelope rho S b r s ^ 2 =
      Phase498.sectionConstant b ^ (2*s) * ((r.descFactorial (S-1) : ℝ)^2 *
        (rho : ℝ)^(2*(r+s-(S-1)))) := by
    have e : r-(S-1)-s+2*s = r+s-(S-1) := by omega
    unfold envelope
    rw [e]
    simp only [mul_pow, ← pow_mul, Nat.mul_comm s 2, Nat.mul_comm (r+s-(S-1)) 2]
    ring
  rw [he, Phase434.factorial_term_identity rho r s (S-1) hp (by omega)]
  calc
    _ ≤ (Phase484.radialBase S r * (2*Phase498.sectionConstant b))^(2*s) *
        ((rho:ℝ)^(2*(r+s)) * Phase484.cappedFactor rho S r) := by
      exact mul_le_mul hw (mul_le_mul_of_nonneg_left hd (by positivity))
        (by positivity) (le_trans (by positivity) hw)
    _ = _ := by
      unfold Phase484.rowSquareBound
      rw [mul_pow (Phase484.radialBase S r)]
      ring

/-- Multiplicative correction to each former diagonal bound. -/
theorem corrected_sum (R S rho : ℕ) (Q : Finset (ℤ × ℤ)) (D : ℕ) (hD : 0 < D)
    (hR : 1 ≤ R) (hS : 12000000 ≤ S) (hrho : 1000 ≤ rho)
    (hs : 64*rho ≤ 15*S) (hcard : 2*(R-1)+(S-1) < Q.card)
    (hbound : ∀ q ∈ Q, ‖pairEval D q‖ ≤ rho) :
    Real.log ((integerRectangularTraceGram Q D S R S).det : ℝ) ≤
      ∑ i : Fin (R*S), Real.log (2*(Q.card : ℝ)*S*
        Phase484.rowSquareBound rho S (i.val/S) (i.val%S) *
        (if selected S (i.val/S) (i.val%S)
         then (2*Phase498.sectionConstant (indexOfRow S (i.val/S) (i.val%S)))^(2*(i.val%S))
         else 1)) := by
  refine (twelve_sections R S rho Q D hD hR hS hrho hs hcard hbound).trans ?_
  apply Finset.sum_le_sum
  intro i _
  by_cases h : selected S (i.val/S) (i.val%S)
  · rw [if_pos h, if_pos h, mul_assoc (2*(Q.card : ℝ)*S)]
    have hv := section_valid _ _ _ (by omega) h
    have hc : 0 < Q.card := by omega
    have hb : 0 < indexOfRow S (i.val/S) (i.val%S) := h.1
    have hf : 0 < (i.val/S).descFactorial (S-1) := by
      exact Nat.pos_of_ne_zero (mt Nat.descFactorial_eq_zero_iff_lt.mp (by omega))
    have hp : 0 < rho := by omega
    apply Real.log_le_log
    · unfold envelope Phase498.sectionConstant
      positivity
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact relative_square rho S _ _ _ hp hS hs (by omega)
  · rw [if_neg h, if_neg h, mul_one]

end
end TenthDiscriminant.Phase499
#print axioms TenthDiscriminant.Phase499.diagonal
#print axioms TenthDiscriminant.Phase499.mixed_det
#print axioms TenthDiscriminant.Phase499.active_diagonal
#print axioms TenthDiscriminant.Phase499.inactive_diagonal
#print axioms TenthDiscriminant.Phase499.integer_log_upper
#print axioms TenthDiscriminant.Phase499.section_valid
#print axioms TenthDiscriminant.Phase499.twelve_sections

#print axioms TenthDiscriminant.Phase499.relative_square
#print axioms TenthDiscriminant.Phase499.corrected_sum
