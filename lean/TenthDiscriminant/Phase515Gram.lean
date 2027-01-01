import TenthDiscriminant.Phase515Jet
import TenthDiscriminant.Phase499Gram
import TenthDiscriminant.Phase484Aspect28Geometry

/-! A common real change of rows for the original arithmetic Gram.
No independence between sections is assumed. -/
namespace TenthDiscriminant.Phase515

open Phase514 (coeff_zero)
open Polynomial
open Phase499 (jet diagonal selected indexOfRow section_valid)
open scoped Classical ComplexConjugate BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

def bandNo (S r s : ℕ) := min 12 (indexOfRow S r s)
def enabled (S r s : ℕ) : Prop := 0 < bandNo S r s ∧ bandNo S r s ≤ 12

theorem valid_band (S r s : ℕ) (hS : 0 < S) (h : enabled S r s) :
    S-1+s+2*(bandNo S r s*S) ≤ r := by
  have hp := h.1
  have ht : 0 < 2*(bandNo S r s*S) := by positivity
  have hu : 2*(bandNo S r s*S) ≤ r-(S-1+s) := by
    rw [← mul_assoc, mul_comm 2, mul_assoc]
    exact (Nat.mul_le_mul_right _ (min_le_right 12 (indexOfRow S r s))).trans
      (Nat.div_mul_le_self _ _)
  omega

def auxSize (S s : ℕ) := max 1 (max (S/3) s)
def pick (S s b : ℕ) := min (3*b) (b*S / auxSize S s)

theorem scales (S s rho b : ℕ) (hs : s < S) (hr : 3*rho ≤ S) :
    b ≤ pick S s b ∧ pick S s b ≤ 3*b ∧ s ≤ auxSize S s ∧
    rho ≤ auxSize S s ∧ pick S s b * auxSize S s ≤ b*S := by
  have ht : 0 < auxSize S s := by unfold auxSize; omega
  have ht' : auxSize S s ≤ S := by unfold auxSize; omega
  unfold pick
  refine ⟨le_min (by omega) ((Nat.le_div_iff_mul_le ht).2 (Nat.mul_le_mul_left b ht')),
    min_le_left _ _, ?_, ?_, ?_⟩
  · unfold auxSize; omega
  · unfold auxSize; omega
  · exact (Nat.le_div_iff_mul_le ht).1 (min_le_right _ _)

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

def mixed : Matrix (Fin (R*S)) (Fin (R*S)) ℝ :=
  fun i k => if active i then Phase514.matrix R S (S-1) (Phase514.coeff (pick S (i.val%S) (bandNo S (i.val/S) (i.val%S))) (i.val%S) rho) active i k
    else (RadialOperator.matrix R S (rho^2/2 : ℕ) i k : ℝ)

variable (valid : ∀ i, active i → S-1+i.val%S ≤ i.val/S)
include valid

theorem mixed_det : (mixed R S rho active).det = 1 := by
  have ht : (mixed R S rho active).BlockTriangular
      (OrderDual.toDual : Fin (R*S) → OrderDual (Fin (R*S))) := by
    intro i k h
    unfold mixed
    split
    · exact Phase514.lower_triangular R S (S-1) (Phase514.coeff (pick S (i.val%S) (bandNo S (i.val/S) (i.val%S))) (i.val%S) rho) active valid h
    · rw [RadialOperator.lower_triangular R S (rho^2/2 : ℕ) h, Int.cast_zero]
  have hd (i : Fin (R*S)) : mixed R S rho active i i = 1 := by
    unfold mixed
    split
    · exact Phase514.diagonal_one R S (S-1) (Phase514.coeff (pick S (i.val%S) (bandNo S (i.val/S) (i.val%S))) (i.val%S) rho) active valid (coeff_zero _ _ _) i
    · rw [RadialOperator.diagonal_one, Int.cast_one]
  rw [Matrix.det_of_lowerTriangular _ ht]
  simp [hd]

def envelope (rho S b r s : ℕ) : ℝ :=
  (r.descFactorial (S-1) : ℝ) * (rho : ℝ)^(r-(S-1)-s+2*s) *
    sharpFactor b ^ s * (75*(S:ℝ))

theorem active_diagonal (P : Finset ℂ) (hP : ∀ z ∈ P, ‖z‖ ≤ (rho : ℝ))
    (hS : 0 < S) (hs : 3*rho ≤ S) (i : Fin (R*S)) (ha : active i)
    (b : ℕ) (hb : 0 < b) (hu : b ≤ 12) (he : b = bandNo S (i.val/S) (i.val%S)) (hbig : 1000 ≤ rho) (hr : S-1+i.val%S+2*(b*S) ≤ i.val/S) :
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
      obtain ⟨hm,hu3,hdeg,hrad,hrow⟩ := scales S _ rho b (Nat.mod_lt i.val hS) hs
      have h := shifted_jet (pick S (i.val%S) b) (auxSize S (i.val%S)) (S-1)
        (i.val/S) (i.val%S) rho S (Nat.mod_lt i.val (by omega)) (by omega) hbig (by omega)
        hdeg (by omega) c.2 (hP _ c.2.property) hrad c.1 (by have := c.1.isLt; omega)
      rw [← Phase514.jet_action R S (S-1) (Phase514.coeff (pick S (i.val%S) b) (i.val%S) rho) active valid i ha
        (conj (c.2 : ℂ)) (c.2 : ℂ) c.1] at h
      simpa only [jet, mixed, if_pos ha, eval_mono499, envelope, he] using h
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
    (hR : 1 ≤ R) (hS : 7800000 ≤ S) (hrho : 1000 ≤ rho)
    (hs : 3*rho ≤ S) (hcard : 2*(R-1)+(S-1) < Q.card)
    (hbound : ∀ q ∈ Q, ‖pairEval D q‖ ≤ rho)
    (band : Fin (R*S) → ℕ) (hb : ∀ i, active i → 0 < band i)
    (hband : ∀ i, active i → band i ≤ 12) (hidx : ∀ i, band i = bandNo S (i.val/S) (i.val%S))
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
    have h := active_diagonal R S rho active valid P hP (by omega) hs i hi
      (band i) (hb i hi) (hband i hi) (hidx i) hrho (hr i hi)
    rw [hc] at h
    exact h
  · rw [if_neg hi]
    exact (inactive_diagonal R S rho active Q D hD i hi).trans_le
      (Phase484.actual_diagonal_515 Q D R S rho hrho hS (by omega) hbound i)

end


theorem twelve_sections (R S rho : ℕ) (Q : Finset (ℤ × ℤ)) (D : ℕ) (hD : 0 < D)
    (hR : 1 ≤ R) (hS : 7800000 ≤ S) (hrho : 1000 ≤ rho)
    (hs : 3*rho ≤ S) (hcard : 2*(R-1)+(S-1) < Q.card)
    (hbound : ∀ q ∈ Q, ‖pairEval D q‖ ≤ rho) :
    Real.log ((integerRectangularTraceGram Q D S R S).det : ℝ) ≤
      ∑ i : Fin (R*S), Real.log (2*(Q.card : ℝ)*S*
        (if enabled S (i.val/S) (i.val%S) then (envelope rho S (pick S (i.val%S) (bandNo S (i.val/S) (i.val%S))) (i.val/S) (i.val%S))^2
         else Phase484.rowSquareBound rho S (i.val/S) (i.val%S))) := by
  have hv (i : Fin (R*S)) (h : enabled S (i.val/S) (i.val%S)) :=
    valid_band _ _ _ (by omega) h
  exact integer_log_upper R S rho (fun i => enabled S (i.val/S) (i.val%S))
    (fun i h => by have := hv i h; omega) Q D hD hR hS hrho hs hcard hbound
    (fun i => bandNo S (i.val/S) (i.val%S)) (fun _ h => h.1) (fun _ h => h.2) (fun _ => rfl) hv


/-- The selected jet pays the same trace and point-count prefactor as
the radial estimate. Only the squared envelope needs comparison. -/
theorem relative_square (rho S b r s : ℕ) (hp : 0 < rho)
    (hS : 7800000 ≤ S) (hs : 3*rho ≤ S) (hr : S-1+s ≤ r) :
    (envelope rho S b r s)^2 ≤
      Phase484.rowSquareBound rho S r s * ((2*sharpFactor b/(2*Phase484.radialBase S r))^(2*s) * (75*(S:ℝ))^2) := by
  have hb := Phase484.radialBase_pos S r
  have hc : 0 ≤ sharpFactor b := by
    unfold sharpFactor Phase498.sectionConstant
    positivity
  have hd := Phase484.derivative_square_le_515 rho S r (S-1) hp hS (by omega) (by omega) (by omega)
  have hw : sharpFactor b ^ (2*s) ≤
      (Phase484.radialBase S r * (2*sharpFactor b/(2*Phase484.radialBase S r)))^(2*s) := by
    apply pow_le_pow_left₀ hc
    apply le_of_eq
    field_simp
    <;> ring
  have he : envelope rho S b r s ^ 2 =
      sharpFactor b ^ (2*s) * ((r.descFactorial (S-1) : ℝ)^2 *
        (rho : ℝ)^(2*(r+s-(S-1)))) * (75*(S:ℝ))^2 := by
    have e : r-(S-1)-s+2*s = r+s-(S-1) := by omega
    unfold envelope
    rw [e]
    simp only [mul_pow, ← pow_mul, Nat.mul_comm s 2, Nat.mul_comm (r+s-(S-1)) 2]
    ring
  rw [he, Phase434.factorial_term_identity rho r s (S-1) hp (by omega)]
  calc
    _ ≤ (Phase484.radialBase S r * (2*sharpFactor b/(2*Phase484.radialBase S r)))^(2*s) *
        ((rho:ℝ)^(2*(r+s)) * Phase484.cappedFactor rho S r) * (75*(S:ℝ))^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact mul_le_mul hw (mul_le_mul_of_nonneg_left hd (by positivity))
        (by positivity) (le_trans (by positivity) hw)
    _ = _ := by
      unfold Phase484.rowSquareBound
      rw [mul_pow (Phase484.radialBase S r)]
      ring

theorem compare_sections (R S rho : ℕ) (Q : Finset (ℤ × ℤ))
    (hS : 7800000 ≤ S) (hrho : 1000 ≤ rho)
    (hs : 3*rho ≤ S) (hcard : 2*(R-1)+(S-1) < Q.card) :
      ∑ i : Fin (R*S), Real.log (2*(Q.card : ℝ)*S*
        (if enabled S (i.val/S) (i.val%S) then (envelope rho S (pick S (i.val%S) (bandNo S (i.val/S) (i.val%S))) (i.val/S) (i.val%S))^2
         else Phase484.rowSquareBound rho S (i.val/S) (i.val%S))) ≤
      ∑ i : Fin (R*S), Real.log (2*(Q.card : ℝ)*S*
        Phase484.rowSquareBound rho S (i.val/S) (i.val%S) *
        (if enabled S (i.val/S) (i.val%S)
         then (2*sharpFactor (pick S (i.val%S) (bandNo S (i.val/S) (i.val%S)))/(2*Phase484.radialBase S (i.val/S)))^(2*(i.val%S)) * (75*(S:ℝ))^2
         else 1)) := by
  apply Finset.sum_le_sum
  intro i _
  by_cases h : enabled S (i.val/S) (i.val%S)
  · rw [if_pos h, if_pos h, mul_assoc (2*(Q.card : ℝ)*S)]
    have hv := valid_band _ _ _ (by omega) h
    have hc : 0 < Q.card := by omega
    have hb : 0 < bandNo S (i.val/S) (i.val%S) := h.1
    have hf : 0 < (i.val/S).descFactorial (S-1) := by
      exact Nat.pos_of_ne_zero (mt Nat.descFactorial_eq_zero_iff_lt.mp (by omega))
    have hp : 0 < rho := by omega
    apply Real.log_le_log
    · have hm := lt_of_lt_of_le hb (scales S _ rho _ (Nat.mod_lt i.val (by omega : 0 < S)) hs).1
      unfold envelope sharpFactor Phase498.sectionConstant
      positivity
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact relative_square rho S _ _ _ hp hS hs (by omega)
  · rw [if_neg h, if_neg h, mul_one]

/-- Multiplicative correction to each former diagonal bound. -/
theorem corrected_sum (R S rho : ℕ) (Q : Finset (ℤ × ℤ)) (D : ℕ) (hD : 0 < D)
    (hR : 1 ≤ R) (hS : 7800000 ≤ S) (hrho : 1000 ≤ rho)
    (hs : 3*rho ≤ S) (hcard : 2*(R-1)+(S-1) < Q.card)
    (hbound : ∀ q ∈ Q, ‖pairEval D q‖ ≤ rho) :
    Real.log ((integerRectangularTraceGram Q D S R S).det : ℝ) ≤
      ∑ i : Fin (R*S), Real.log (2*(Q.card : ℝ)*S*
        Phase484.rowSquareBound rho S (i.val/S) (i.val%S) *
        (if enabled S (i.val/S) (i.val%S)
         then (2*sharpFactor (pick S (i.val%S) (bandNo S (i.val/S) (i.val%S)))/(2*Phase484.radialBase S (i.val/S)))^(2*(i.val%S)) * (75*(S:ℝ))^2
         else 1)) := by
  exact (twelve_sections R S rho Q D hD hR hS hrho hs hcard hbound).trans
    (compare_sections R S rho Q hS hrho hs hcard)

end
end TenthDiscriminant.Phase515
