import TenthDiscriminant.SharpRadialDetBound
import TenthDiscriminant.AxiomAudit

/-! Phase434: exact row transport for Phase433. The only observation is
the original ordinary jet. The determinant comparison is with the
original integer trace Gram, not a row-normalized or selected matrix. -/
namespace TenthDiscriminant.Phase434
open Polynomial FirstCertificate
open scoped BigOperators ComplexConjugate Classical
set_option autoImplicit false
noncomputable section

def bandIndex (S r : Nat) : Nat := 16*r/S

def bandBase (S r : Nat) : Real :=
  if 49 ≤ bandIndex S r ∧ bandIndex S r < 400 then
    (500001/1000000 : Real)+16/(bandIndex S r-16 : Nat)
  else 1

theorem bandBase_pos (S r : Nat) : 0 < bandBase S r := by
  unfold bandBase
  split_ifs <;> positivity

theorem bandBase_le_one (S r : Nat) : bandBase S r ≤ 1 := by
  unfold bandBase
  split_ifs with h
  · have hn : 33 ≤ bandIndex S r-16 := by omega
    have hd : (33 : Real) ≤ ((bandIndex S r-16 : Nat) : Real) := by exact_mod_cast hn
    have hp : (0 : Real) < ((bandIndex S r-16 : Nat) : Real) := by linarith
    have hdiv : (16 : Real)/((bandIndex S r-16 : Nat) : Real) ≤ 16/33 := by
      apply (div_le_div_iff₀ hp (by norm_num : (0 : Real) < 33)).2
      linarith only [hd]
    linarith only [hdiv]
  · exact le_rfl

/-- All columns use the band bound; outside the band no saving is claimed. -/
theorem banded_ordinary_jet (rho S r s j : Nat) (hrho : 1000 ≤ rho)
    (hs : s < S) (hj : j < S) (hjr : j ≤ r)
    (z : Complex) (hz : ‖z‖ ≤ rho) :
    ‖RadialJetMajorant.jet (rho^2/2 : Nat) r s j z‖ ≤
      bandBase S r^s*(r.descFactorial j : Real)*(rho : Real)^(r+s-j) := by
  unfold bandBase
  split_ifs with h
  · let i := bandIndex S r
    have hi : 49 ≤ i := h.1
    have hprod : i*S ≤ 16*r := by
      dsimp [i,bandIndex]
      exact Nat.div_mul_le_self _ _
    have hS : S ≤ r := by
      have hh := Nat.mul_le_mul_right S hi
      omega
    have hi16 : 16 ≤ i := by omega
    have hp : (0 : Real) < ((i-16 : Nat) : Real) := by
      exact_mod_cast (show 0 < i-16 by omega)
    have hd : (0 : Real) < ((r-j+1 : Nat) : Real) := by positivity
    have hprodj : i*j ≤ 16*r :=
      (Nat.mul_le_mul_left i hj.le).trans hprod
    have hc : (i : Real)*(j : Real) ≤ 16*(r : Real) := by exact_mod_cast hprodj
    have hratio : (j : Real)/(r-j+1 : Nat) ≤ 16/((i-16 : Nat) : Real) := by
      apply (div_le_div_iff₀ hd hp).2
      rw [Nat.cast_sub hi16,Nat.cast_add,Nat.cast_sub hjr]
      push_cast
      nlinarith only [hc]
    exact RadialJetMajorant.ordinary_jet_gain_of_ratio_434 rho r s j
      hrho (by omega) hjr _ (add_le_add_left hratio _) z hz
  · simpa only [one_pow,one_mul] using
      RadialJetMajorant.ordinary_jet_no_loss rho (by omega) r s j hjr z hz

/-- The guarded maximum in derivative depth. This uses the exact
descending factorial factorization, not an asymptotic replacement. -/
theorem falling_ratio_monotone (rho r J j : Nat) (hrho : 0 < rho)
    (hj : j ≤ J) (hguard : rho+J ≤ r+1) :
    (r.descFactorial j : Real)/(rho : Real)^j ≤
      (r.descFactorial J : Real)/(rho : Real)^J := by
  have hjr : j ≤ r := by omega
  have hp₁ : rho^(J-j) ≤ (r-j+1-(J-j))^(J-j) := by
    gcongr <;> omega
  have hp₂ := hp₁.trans (Nat.pow_sub_le_descFactorial (r-j) (J-j))
  have hs := Nat.descFactorial_mul_descFactorial (n:=r) (m:=J) (k:=j) hj
  have hprod : r.descFactorial j * rho^(J-j) ≤ r.descFactorial J := by
    calc
      _ ≤ r.descFactorial j*(r-j).descFactorial (J-j) :=
        Nat.mul_le_mul_left _ hp₂
      _ = _ := by nlinarith only [hs]
  have hprodR : (r.descFactorial j : Real)*(rho : Real)^(J-j) ≤
      (r.descFactorial J : Real) := by exact_mod_cast hprod
  have hr : (0 : Real) < rho := by exact_mod_cast hrho
  have hpow : (rho : Real)^J = (rho : Real)^(J-j)*(rho : Real)^j := by
    rw [← pow_add]
    congr 1
    omega
  apply (div_le_div_iff₀ (pow_pos hr _) (pow_pos hr _)).2
  rw [hpow]
  calc
    _ = ((r.descFactorial j : Real)*(rho : Real)^(J-j))*(rho : Real)^j := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hprodR (pow_nonneg hr.le _)

def derivativeFactor (rho S r : Nat) : Real :=
  if rho+S ≤ r then
    ((r.descFactorial (S-1) : Real)/(rho : Real)^(S-1))^2
  else (max 1 ((r : Real)/rho))^(2*(S-1))

theorem derivativeFactor_pos (rho S r : Nat) (hrho : 0 < rho)
    (hS : 1 ≤ S) : 0 < derivativeFactor rho S r := by
  have hr : (0 : Real) < rho := by exact_mod_cast hrho
  unfold derivativeFactor
  split_ifs with h
  · have hp : 0 < (r+1-(S-1))^(S-1) :=
      pow_pos (by omega) _
    have hf : 0 < r.descFactorial (S-1) :=
      hp.trans_le (Nat.pow_sub_le_descFactorial r (S-1))
    have hfR : (0 : Real) < r.descFactorial (S-1) := by exact_mod_cast hf
    exact pow_pos (div_pos hfR (pow_pos hr _)) _
  · exact pow_pos (lt_of_lt_of_le (by norm_num) (le_max_left _ _)) _

theorem factorial_term_identity (rho r s j : Nat) (hrho : 0 < rho)
    (hj : j ≤ r) :
    (r.descFactorial j : Real)^2*(rho : Real)^(2*(r+s-j)) =
      (rho : Real)^(2*(r+s))*((r.descFactorial j : Real)/(rho : Real)^j)^2 := by
  have hr : (0 : Real) < rho := by exact_mod_cast hrho
  have he : (rho : Real)^(2*(r+s)) =
      (rho : Real)^(2*(r+s-j))*((rho : Real)^j)^2 := by
    rw [← pow_mul,← pow_add]
    congr 1
    omega
  rw [he,div_pow]
  field_simp [hr.ne']
  <;> ring

def rowSquareBound (rho S r s : Nat) : Real :=
  bandBase S r^(2*s)*
    ((rho : Real)^(2*(r+s))*derivativeFactor rho S r)

theorem rowSquareBound_pos (rho S r s : Nat) (hrho : 0 < rho)
    (hS : 1 ≤ S) : 0 < rowSquareBound rho S r s := by
  have hr : (0 : Real) < rho := by exact_mod_cast hrho
  exact mul_pos (pow_pos (bandBase_pos S r) _)
    (mul_pos (pow_pos hr _) (derivativeFactor_pos rho S r hrho hS))

/-- The radial and factorial factors coexist in one inequality on the
same squared jet, so there is no addition of overlapping divisors or
assumption that separate maxima occur at the same column. -/
theorem actual_jet_square (rho S r s j : Nat) (hrho : 1000 ≤ rho)
    (hS : 1 ≤ S) (hs : s < S) (hj : j < S)
    (z : Complex) (hz : ‖z‖ ≤ rho) :
    ‖RadialJetMajorant.jet (rho^2/2 : Nat) r s j z‖^2 ≤
      rowSquareBound rho S r s := by
  have hp : 0 < rho := by omega
  have hb : 0 ≤ bandBase S r^(2*s) := pow_nonneg (bandBase_pos S r).le _
  by_cases hjr : j ≤ r
  · have h := banded_ordinary_jet rho S r s j hrho hs hj hjr z hz
    have hsq : ‖RadialJetMajorant.jet (rho^2/2 : Nat) r s j z‖^2 ≤
        bandBase S r^(2*s)*((r.descFactorial j : Real)^2*
          (rho : Real)^(2*(r+s-j))) := by
      have hx := pow_le_pow_left₀ (norm_nonneg _) h 2
      convert hx using 1
      simp only [mul_pow,← pow_mul,Nat.mul_comm s 2,Nat.mul_comm (r+s-j) 2]
      ring
    apply hsq.trans
    unfold rowSquareBound derivativeFactor
    apply mul_le_mul_of_nonneg_left _ hb
    split_ifs with hg
    · rw [factorial_term_identity rho r s j hp hjr]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_left₀ (by positivity)
        (falling_ratio_monotone rho r (S-1) j hp (by omega) (by omega)) 2
    · exact radial_derivative_term_le rho r s S j hp hjr hj
  · rw [RadialJetMajorant.high_jet_zero _ r s j (by omega) z]
    simpa using (rowSquareBound_pos rho S r s hp hS).le

theorem actual_diagonal (Q : Finset (Int × Int)) (D R S rho : Nat)
    (hrho : 1000 ≤ rho) (hS : 1 ≤ S)
    (hbound : ∀ q ∈ Q, ‖pairEval D q‖ ≤ rho) (i : Fin (R*S)) :
    ((RadialOperator.gram Q D S R S (rho^2/2 : Nat)).map (Int.castRingHom Real)) i i ≤
      2*(Q.card : Real)*S*rowSquareBound rho S (i.val/S) (i.val%S) := by
  let B := rowSquareBound rho S (i.val/S) (i.val%S)
  rw [RadialDetBound.actual_diagonal]
  calc
    _ ≤ 2*∑ j ∈ Finset.range S, ∑ q ∈ Q, B := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro j hj
      apply Finset.sum_le_sum
      intro q hq
      exact actual_jet_square rho S (i.val/S) (i.val%S) j hrho hS
        (Nat.mod_lt _ (by omega)) (Finset.mem_range.mp hj) (pairEval D q) (hbound q hq)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      dsimp only [B]
      ring

/-- Full original determinant transport, before replacing the finite
log sum by uniform integral and rational bounds. -/
theorem integer_log_upper (Q : Finset (Int × Int)) (D R S rho : Nat) (n : Real)
    (hD : 0 < D) (hR : 1 ≤ R) (hS : 1 ≤ S) (hrho : 1000 ≤ rho)
    (hcard : 2*(R-1)+(S-1) < Q.card) (hnpos : 0 < n)
    (hn : (Q.card : Real) ≤ n) (hbound : ∀ q ∈ Q, ‖pairEval D q‖ ≤ rho) :
    Real.log ((integerRectangularTraceGram Q D S R S).det : Real) ≤
      ∑ r ∈ Finset.range R, ∑ s ∈ Finset.range S,
        Real.log (2*n*S*rowSquareBound rho S r s) := by
  let H := (RadialOperator.gram Q D S R S (rho^2/2 : Nat)).map (Int.castRingHom Real)
  have hp : H.PosDef := RadialOperator.real_posDef Q D S R S _ hD hR hS le_rfl hcard
  have hd (i : Fin (R*S)) : 0 < H i i := real_posDef_diagonal_pos _ H hp i
  have hh := real_psd_det_le_diag (R*S) H hp.posSemidef
  have hl := Real.log_le_log hp.det_pos hh
  rw [Real.log_prod Finset.univ _ (fun i hi => (hd i).ne')] at hl
  have hrows : (∑ i : Fin (R*S), Real.log (H i i)) ≤
      ∑ i : Fin (R*S), Real.log (2*n*S*rowSquareBound rho S (i.val/S) (i.val%S)) := by
    apply Finset.sum_le_sum
    intro i hi
    apply Real.log_le_log (hd i)
    have hb := actual_diagonal Q D R S rho hrho hS hbound i
    have hbpos := rowSquareBound_pos rho S (i.val/S) (i.val%S) (by omega) hS
    dsimp only [H]
    apply hb.trans
    gcongr
  rw [rectangular_row_sum R S
    (fun r s => Real.log (2*n*S*rowSquareBound rho S r s))] at hrows
  have he : H.det=((integerRectangularTraceGram Q D S R S).det : Real) := by
    dsimp only [H]
    simpa only [RadialOperator.gram_det] using
      ((Int.castRingHom Real).map_det (RadialOperator.gram Q D S R S (rho^2/2 : Nat))).symm
  rw [he] at hl
  exact hl.trans hrows

/-- Guard controls: the band boundary is exact; derivative monotonicity
without a radius guard is false even on the scalar factorial sequence. -/
theorem band_boundary_control :
    bandBase 16 48 = 1 ∧ bandBase 16 49 < 1 ∧ bandBase 16 400 = 1 := by
  norm_num [bandBase,bandIndex]

theorem missing_radius_guard_control :
    ¬ ((2 : Nat).descFactorial 1 : Real)/(4 : Real)^1 ≤
       ((2 : Nat).descFactorial 2 : Real)/(4 : Real)^2 := by
  norm_num [Nat.descFactorial]

end
end TenthDiscriminant.Phase434

#print axioms TenthDiscriminant.RadialJetMajorant.ordinary_jet_gain_of_ratio_434
#print axioms TenthDiscriminant.Phase434.falling_ratio_monotone
#print axioms TenthDiscriminant.Phase434.actual_jet_square
#print axioms TenthDiscriminant.Phase434.integer_log_upper
#audit_namespace TenthDiscriminant.Phase434
