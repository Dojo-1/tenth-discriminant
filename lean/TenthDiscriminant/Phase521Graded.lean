import TenthDiscriminant.Phase521Transport
import TenthDiscriminant.Phase515Gram

namespace TenthDiscriminant.Phase521
open Matrix Finset Phase515 Polynomial
open scoped Classical ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
variable {n : ℕ} {C : Type} [Fintype C] [DecidableEq C]

def graded (F : Matrix (Fin n) C ℝ) (w : C → ℕ) (P : Finset C) :
    Matrix (Fin n) C ℝ := fun i j => if j ∈ P then F i j / 7^w j else F i j

theorem restore_power (F : Matrix (Fin n) C ℝ) (c : C) (k : ℕ) :
    (gram F).det ≤ 49^k * (gram (changeOne F c (1/7^k))).det := by
  have h := affine (gram (changeOne F c 0)) (fun i => F i c) ((1/7^k)^2)
  have e : changeOne F c 1 = F := by ext; simp [changeOne]
  have h1 := split_det F c 1
  have h0 := split_det F c 0
  rw [e,one_pow] at h1
  rw [zero_pow (by decide : (2:ℕ) ≠ 0)] at h0
  rw [← split_det F c (1/7^k), ← h1, ← h0] at h
  have coef : ((1:ℝ)/7^k)^2 = 1/49^k := by
    rw [div_pow,one_pow,← pow_mul,Nat.mul_comm, pow_mul]
    norm_num
  rw [coef] at h
  have hk : (1:ℝ) ≤ 49^k := one_le_pow₀ (by norm_num)
  have hc : (0:ℝ) ≤ 1 - 1/49^k :=
    sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by simpa using hk))
  have hn := mul_nonneg hc (real_psd_det_nonneg n _ (psd (changeOne F c 0)))
  rw [mul_comm, ← div_le_iff₀ (by positivity : (0:ℝ) < 49^k)]
  rw [show (gram F).det / 49^k = (1/49^k) * (gram F).det by ring]
  exact le_trans (le_add_of_nonneg_right hn) h.symm.le

theorem graded_bound (F : Matrix (Fin n) C ℝ) (w : C → ℕ) (B : Fin n → ℝ)
    (bound : ∀ i, ∑ j, (F i j / 7^w j)^2 ≤ B i) :
    (gram F).det ≤ 49^(∑ j, w j) * ∏ i, B i := by
  have step (P : Finset C) : (gram F).det ≤ 49^(∑ j ∈ P, w j) * (gram (graded F w P)).det := by
    induction P using Finset.induction_on with
    | empty =>
      have e : graded F w ∅ = F := by ext; simp [graded]
      simp [e]
    | @insert c P hc ih =>
      have e : graded F w (insert c P) = changeOne (graded F w P) c (1/7^w c) := by
        ext i j
        by_cases hj : j = c
        · subst j
          simp [graded,changeOne,hc]
          <;> ring
        · simp [graded,changeOne,hj]
      rw [e,sum_insert hc,add_comm (w c),pow_add,mul_assoc]
      exact ih.trans (mul_le_mul_of_nonneg_left (restore_power _ _ _) (by positivity))
  apply (step univ).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (real_psd_det_le_diag n _ (psd (graded F w univ))).trans
  apply prod_le_prod
  · intro i _
    simp only [gram, Matrix.mul_apply, transpose_apply]
    exact sum_nonneg fun _ _ => mul_self_nonneg _
  · intro i _
    simpa [gram, Matrix.mul_apply, graded, pow_two] using bound i

theorem scale_floor (S s rho b : ℕ) (hS : 7800000 ≤ S) (hs : s < S)
    (hr : 64*rho ≤ 17*S) (hb : 3 ≤ b) :
    7*rho ≤ pick S s b * auxSize S s + 1 := by
  have ht : 0 < auxSize S s := by unfold auxSize; omega
  have hu : auxSize S s ≤ S := by unfold auxSize; omega
  have hl : S ≤ 3 * auxSize S s + 2 := by unfold auxSize; omega
  have hmul := Nat.mul_le_mul_right S hb
  have rem := Nat.mod_lt (b*S) ht
  have he := Nat.mod_add_div (b*S) (auxSize S s)
  rw [mul_comm (auxSize S s)] at he
  unfold pick
  rcases le_total (3*b) (b*S / auxSize S s) with h|h
  · rw [min_eq_left h]
    have := Nat.mul_le_mul_right (auxSize S s) (show 9 ≤ 3*b by omega)
    omega
  · rw [min_eq_right h]
    omega

/-- The Phase 515 transformed polynomial, evaluated with the same frozen conjugate. -/
theorem graded_jet (S r s rho k j : ℕ) (hS : 7800000 ≤ S) (hs : s < S)
    (hr : 64*rho ≤ 17*S) (hbig : 1000 ≤ rho) (high : 8*S ≤ r)
    (hj : j < S) (z : ℂ) (hz : ‖z‖ ≤ (rho : ℝ)) :
    let b := pick S s (bandNo S r s)
    ‖((derivative^[j]) (Phase514.row (Phase514.coeff b s rho) (S-1) r s (conj z))).eval z‖ /
      7^(k-(S-1-j)) ≤ envelope rho S b r s / 7^k := by
  let B := bandNo S r s
  let b := pick S s B
  let a := auxSize S s
  let h := S-1-j
  have hB : 3 ≤ B := by
    unfold B bandNo Phase499.indexOfRow
    exact le_min (by decide) ((Nat.le_div_iff_mul_le (by omega : 0 < 2*S)).mpr (by omega))
  have hU : B ≤ 12 := min_le_left _ _
  have v := valid_band S r s (by omega) (show enabled S r s from ⟨by change 0 < B; omega,hU⟩)
  obtain ⟨hb,hu,hd,_,hf⟩ := scales S s rho B hs (by omega)
  change B ≤ b at hb
  change b ≤ 3*B at hu
  change b*a ≤ B*S at hf
  change S-1+s+2*(B*S) ≤ r at v
  have hdsc := shifted_descent b a (S-1) r s rho S hs (by omega) hbig
    (by omega) hd (by omega) z hz h (by unfold h; omega)
  rw [show S-1-h = j by unfold h; omega] at hdsc
  have floor' : 7*rho ≤ b*a+1 := scale_floor S s rho B hS hs hr hB
  have pow : (7*‖z‖)^h ≤ (((b*a+1).ascFactorial h : ℕ) : ℝ) := by
    have hc : 7*‖z‖ ≤ ((b*a+1 : ℕ) : ℝ) :=
      (mul_le_mul_of_nonneg_left hz (by norm_num : (0:ℝ) ≤ 7)).trans (by exact_mod_cast floor')
    exact (pow_le_pow_left₀ (by positivity) hc h).trans (by
      exact_mod_cast (Phase498.power_le_rising (b*a) h))
  have hp : (0:ℝ) < (((b*a+1).ascFactorial h : ℕ) : ℝ) := by
    exact_mod_cast Nat.ascFactorial_pos (b*a) h
  have en : 0 ≤ envelope rho S b r s := by
    unfold envelope sharpFactor Phase498.sectionConstant
    positivity
  have ratio : envelope rho S b r s * ‖z‖^h / (((b*a+1).ascFactorial h : ℕ) : ℝ)
      ≤ envelope rho S b r s / 7^h := by
    apply (div_le_div_iff₀ hp (by positivity)).mpr
    rw [mul_pow] at pow
    apply le_trans _ (mul_le_mul_of_nonneg_left pow en)
    exact le_of_eq (by ring)
  have base := hdsc.trans ratio
  apply (div_le_div_of_nonneg_right base (by positivity : (0:ℝ) ≤ 7^(k-h))).trans
  rw [show envelope rho S b r s / 7^h / 7^(k-h) =
    envelope rho S b r s / (7^h * 7^(k-h)) by ring]
  rw [← pow_add]
  exact div_le_div_of_nonneg_left en (by positivity)
    (pow_le_pow_right₀ (by norm_num) (show k ≤ h + (k-h) by omega))

/-- Compare the exponent saved on high rows to the cost of the real columns. -/
theorem budget (S k N M : ℕ) (hs : 7800000 ≤ S) (hk : k = S/6)
    (rowsHigh : 20*S^2 ≤ N) (points : M ≤ 58*S) :
    17*S^3 + 10*M*k*(k+1) ≤ 10*N*k := by
  have a : 6*k ≤ S := by omega
  have b : S ≤ 6*k+5 := by omega
  have e : 103*S + 580*(k+1) ≤ 200*S := by omega
  have g : 102 * S ≤ 103 * (6*k) := by omega
  have l := Nat.mul_le_mul_right (S^2) g
  have u := Nat.mul_le_mul_right (S*k) e
  have v := Nat.mul_le_mul_right k rowsHigh
  have w := Nat.mul_le_mul_right (k*(k+1)) points
  nlinarith only [l,u,v,w]

end
end TenthDiscriminant.Phase521
#print axioms TenthDiscriminant.Phase521.restore_power
#print axioms TenthDiscriminant.Phase521.graded_bound
#print axioms TenthDiscriminant.Phase521.scale_floor
#print axioms TenthDiscriminant.Phase521.graded_jet
#print axioms TenthDiscriminant.Phase521.budget
