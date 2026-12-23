import TenthDiscriminant.Phase508Geometry

/-! Re-estimate low conjugate degrees with half the auxiliary size.
The jet order, row transformation and sampling matrix do not change. -/
namespace TenthDiscriminant.Phase509
open Polynomial Phase499
open scoped Classical ComplexConjugate BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

def pick (S s b : ℕ) := if s < S/2 then 2*b else b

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
variable (R S rho : ℕ) (active : Fin (R*S) → Prop) [DecidablePred active]
variable (valid : ∀ i, active i → S-1+i.val%S ≤ i.val/S)
include valid

theorem active_diagonal (P : Finset ℂ) (hP : ∀ z ∈ P, ‖z‖ ≤ (rho : ℝ))
    (hS : 0 < S) (hs : 2*rho ≤ S) (i : Fin (R*S)) (ha : active i)
    (b : ℕ) (hb : 0 < b) (hr : S-1+i.val%S+2*(b*S) ≤ i.val/S) :
    let A := mixed R S rho active
    (A * rectangularTraceGram P S R S * A.transpose) i i ≤
      2*(P.card : ℝ)*S*(envelope rho S (pick S (i.val%S) b) (i.val/S) (i.val%S))^2 := by
  dsimp only
  rw [diagonal]
  calc
    _ ≤ 2 * ∑ _c : Fin S × P, (envelope rho S (pick S (i.val%S) b) (i.val/S) (i.val%S))^2 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro c _
      apply pow_le_pow_left₀ (norm_nonneg _)
      by_cases hl : i.val%S < S/2
      · have hb2 : 0 < 2*b := by omega
        have hmul := Nat.mul_le_mul_left b (show 2*(S/2) ≤ S by omega)
        have hle : (2*b)*(S/2) ≤ b*S := by
          rw [show 2*b*(S/2) = b*(2*(S/2)) by ring]
          exact hmul
        have h := Phase498.uniform_jet (2*b) (S/2) (S-1) (i.val/S) (i.val%S) rho
          hb2 hl.le (by omega) (c.2 : ℂ) (hP _ c.2.property) (by omega) c.1
          (by have := c.1.isLt; omega)
        rw [← Phase498.jet_action R S (S-1) ((rho : ℤ)^2) active valid i ha
          (conj (c.2 : ℂ)) (c.2 : ℂ) c.1] at h
        simpa only [jet, mixed, if_pos ha, eval_mono499, envelope, pick, if_pos hl] using h
      · have h := Phase498.matrix_jet_bound R S (S-1) b rho active valid i ha hb hS hr
          c.2 (hP _ c.2.property) (by omega) c.1 (by have := c.1.isLt; omega)
        simpa only [jet, mixed, if_pos ha, eval_mono499, envelope, pick, if_neg hl] using h
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_coe, nsmul_eq_mul, Nat.cast_mul]
      ring

theorem integer_log_upper (Q : Finset (ℤ × ℤ)) (D : ℕ) (hD : 0 < D)
    (hR : 1 ≤ R) (hS : 9000000 ≤ S) (hrho : 1000 ≤ rho)
    (hs : 2*rho ≤ S) (hcard : 2*(R-1)+(S-1) < Q.card)
    (hbound : ∀ q ∈ Q, ‖pairEval D q‖ ≤ rho)
    (band : Fin (R*S) → ℕ) (hb : ∀ i, active i → 0 < band i)
    (hr : ∀ i, active i → S-1+i.val%S+2*(band i*S) ≤ i.val/S) :
    Real.log ((integerRectangularTraceGram Q D S R S).det : ℝ) ≤
      ∑ i : Fin (R*S), Real.log (2*(Q.card : ℝ)*S*
        (if active i then (envelope rho S (pick S (i.val%S) (band i)) (i.val/S) (i.val%S))^2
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
    have h := Phase509.active_diagonal R S rho active valid P hP (by omega) hs i hi
      (band i) (hb i hi) (hr i hi)
    rw [hc] at h
    exact h
  · rw [if_neg hi]
    exact (inactive_diagonal R S rho active Q D hD i hi).trans_le
      (Phase484.actual_diagonal Q D R S rho hrho hS (by omega) hbound i)

end


theorem twelve_sections (R S rho : ℕ) (Q : Finset (ℤ × ℤ)) (D : ℕ) (hD : 0 < D)
    (hR : 1 ≤ R) (hS : 9000000 ≤ S) (hrho : 1000 ≤ rho)
    (hs : 2*rho ≤ S) (hcard : 2*(R-1)+(S-1) < Q.card)
    (hbound : ∀ q ∈ Q, ‖pairEval D q‖ ≤ rho) :
    Real.log ((integerRectangularTraceGram Q D S R S).det : ℝ) ≤
      ∑ i : Fin (R*S), Real.log (2*(Q.card : ℝ)*S*
        (if selected S (i.val/S) (i.val%S) then (envelope rho S (pick S (i.val%S) (indexOfRow S (i.val/S) (i.val%S))) (i.val/S) (i.val%S))^2
         else Phase484.rowSquareBound rho S (i.val/S) (i.val%S))) := by
  have hv (i : Fin (R*S)) (h : selected S (i.val/S) (i.val%S)) :=
    section_valid _ _ _ (by omega) h
  exact Phase509.integer_log_upper R S rho (fun i => selected S (i.val/S) (i.val%S))
    (fun i h => by have := hv i h; omega) Q D hD hR hS hrho hs hcard hbound
    (fun i => indexOfRow S (i.val/S) (i.val%S)) (fun _ h => h.1) hv


theorem corrected_sum (R S rho : ℕ) (Q : Finset (ℤ × ℤ)) (D : ℕ) (hD : 0 < D)
    (hR : 1 ≤ R) (hS : 9000000 ≤ S) (hrho : 1000 ≤ rho)
    (hs : 2*rho ≤ S) (hcard : 2*(R-1)+(S-1) < Q.card)
    (hbound : ∀ q ∈ Q, ‖pairEval D q‖ ≤ rho) :
    Real.log ((integerRectangularTraceGram Q D S R S).det : ℝ) ≤
      ∑ i : Fin (R*S), Real.log (2*(Q.card : ℝ)*S*
        Phase484.rowSquareBound rho S (i.val/S) (i.val%S) *
        (if selected S (i.val/S) (i.val%S)
         then (2*Phase498.sectionConstant (pick S (i.val%S) (indexOfRow S (i.val/S) (i.val%S))))^(2*(i.val%S))
         else 1)) := by
  refine (Phase509.twelve_sections R S rho Q D hD hR hS hrho hs hcard hbound).trans ?_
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
    · have hpick : 0 < pick S (i.val%S) (indexOfRow S (i.val/S) (i.val%S)) := by unfold pick; split <;> omega
      unfold envelope Phase498.sectionConstant
      positivity
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact relative_square rho S _ _ _ hp hS (by omega) (by omega)
  · rw [if_neg h, if_neg h, mul_one]


end
end TenthDiscriminant.Phase509
