import TenthDiscriminant.Phase520Shell
import TenthDiscriminant.GramHadamard

namespace TenthDiscriminant.Phase521
open Matrix Finset Phase519 Phase518
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

variable {n : ℕ} {C : Type} [Fintype C] [DecidableEq C]

def border (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (t : ℝ) :
    Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
  fromBlocks A (fun i _ => v i) (fun _ j => -(t * v j)) 1

theorem border_det (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (t : ℝ) :
    (border A v t).det = (Matrix.of fun i j => A i j + t * v i * v j).det := by
  unfold border
  rw [det_fromBlocks_one₂₂]
  congr 1
  ext i j
  simp [Matrix.mul_apply]
  <;> ring

theorem affine (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (t : ℝ) :
    (border A v t).det =
      t * (border A v 1).det + (1-t) * (border A v 0).det := by
  let k : Fin n ⊕ Unit := Sum.inr ()
  have e (u : ℝ) : (border A v 0).updateRow k (border A v u k) = border A v u := by
    ext i j
    cases i with
    | inl i => cases j <;> simp [Matrix.updateRow, k, border]
    | inr i => cases i; simp [k]
  have r : border A v t k =
      t • border A v 1 k + (1-t) • border A v 0 k := by
    funext j
    cases j <;> simp [k,border] <;> ring
  calc
    _ = ((border A v 0).updateRow k (border A v t k)).det := by rw [e]
    _ = _ := by
      rw [r, det_updateRow_add, det_updateRow_smul, det_updateRow_smul, e, e]

def gram (F : Matrix (Fin n) C ℝ) := F * F.transpose

theorem psd (F : Matrix (Fin n) C ℝ) : (gram F).PosSemidef := by
  have e : F.conjTranspose = F.transpose := by ext; simp
  unfold gram
  rw [← e]
  exact posSemidef_self_mul_conjTranspose F

def scale (F : Matrix (Fin n) C ℝ) (P : Finset C) : Matrix (Fin n) C ℝ :=
  fun i j => if j ∈ P then F i j / 32 else F i j

def changeOne (F : Matrix (Fin n) C ℝ) (c : C) (a : ℝ) : Matrix (Fin n) C ℝ :=
  fun i j => if j = c then a * F i j else F i j

theorem split_det (F : Matrix (Fin n) C ℝ) (c : C) (a : ℝ) :
    (gram (changeOne F c a)).det =
      (border (gram (changeOne F c 0)) (fun i => F i c) (a^2)).det := by
  rw [border_det]
  congr 1
  ext i j
  simp only [gram, Matrix.mul_apply, transpose_apply, of_apply]
  rw [← add_sum_erase _ _ (mem_univ c), ← add_sum_erase univ
    (fun k => changeOne F c 0 i k * changeOne F c 0 j k) (mem_univ c)]
  have eq : (∑ k ∈ univ.erase c, changeOne F c a i k * changeOne F c a j k) =
      ∑ k ∈ univ.erase c, changeOne F c 0 i k * changeOne F c 0 j k := by
    apply sum_congr rfl
    intro k hk
    simp [changeOne, (mem_erase.mp hk).1]
  rw [eq]
  simp [changeOne]
  <;> ring

theorem one_column (F : Matrix (Fin n) C ℝ) (c : C) :
    (gram F).det ≤ 1024 * (gram (changeOne F c (1/32))).det := by
  have h := affine (gram (changeOne F c 0)) (fun i => F i c) ((1/32)^2)
  have e : changeOne F c 1 = F := by ext; simp [changeOne]
  have h1 := split_det F c 1
  have h0 := split_det F c 0
  rw [e,one_pow] at h1
  rw [zero_pow (by decide : (2:ℕ) ≠ 0)] at h0
  rw [← split_det F c (1/32), ← h1, ← h0] at h
  linarith only [h, real_psd_det_nonneg n _ (psd (changeOne F c 0))]

theorem restore (F : Matrix (Fin n) C ℝ) (P : Finset C) :
    (gram F).det ≤ 1024^P.card * (gram (scale F P)).det := by
  induction P using Finset.induction_on with
  | empty =>
    have e : scale F ∅ = F := by ext; simp [scale]
    simp [e]
  | @insert c P hc ih =>
    have e : scale F (insert c P) = changeOne (scale F P) c (1/32) := by
      ext i j
      by_cases hj : j = c
      · subst j
        simp [scale,changeOne,hc]
        <;> ring
      · simp [scale,changeOne,hj]
    rw [e,Finset.card_insert_of_not_mem hc,pow_succ,mul_assoc]
    exact ih.trans (mul_le_mul_of_nonneg_left (one_column _ _) (by positivity))

theorem diagonal_cost (F : Matrix (Fin n) C ℝ) (P : Finset C) (i : Fin n) :
    gram (scale F P) i i = gram F i i - (1023/1024) * ∑ c ∈ P, F i c ^ 2 := by
  simp only [gram, Matrix.mul_apply, transpose_apply]
  have e : (∑ c ∈ P, F i c ^ 2) = ∑ c : C, if c ∈ P then F i c ^ 2 else 0 := by
    rw [← Finset.sum_filter]
    simp
  rw [e, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro c _
  by_cases h : c ∈ P <;> simp [scale,h] <;> ring

theorem transport (F : Matrix (Fin n) C ℝ) (P : Finset C) (B : Fin n → ℝ)
    (bound : ∀ i, gram F i i - (1023/1024) * (∑ c ∈ P, F i c ^ 2) ≤ B i) :
    (gram F).det ≤ 1024^P.card * ∏ i, B i := by
  apply (restore F P).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (real_psd_det_le_diag n _ (psd (scale F P))).trans
  apply prod_le_prod
  · intro i _
    simp only [gram, Matrix.mul_apply, transpose_apply]
    exact sum_nonneg fun _ _ => mul_self_nonneg _
  · intro i _
    rw [diagonal_cost]
    exact bound i

/-- All high degrees, with no stride requirement. -/
theorem ellipse_det (D : ℕ) (lo : 873600000 ≤ D) (hi : D < 895745041)
    (r : Fin n → ℕ) (gap : ∀ i, orders D + 2 * Phase485.S28 D ≤ r i) :
    (gram (rows (z D) r (orders D))).det ≤ (1024:ℝ)^2748 * (1/50)^n := by
  obtain ⟨hs,_,_,_,hr,_⟩ := Phase516.stronger_dimensions_873600000 D lo
  let p : ℤ × ℤ := (Phase516.radius516 D, 0)
  have he : ‖point D p‖ = (Phase516.radius516 D : ℝ) := by
    simp [point, p]
  have hm : p ∈ ellipse D := by
    apply mem_filter.mpr
    exact ⟨by simp [Phase519.box, p], he.le⟩
  let b : ↥(ellipse D) := ⟨p, hm⟩
  have hb : ‖z D b‖ = (Phase516.radius516 D : ℝ) := he

  have hbpos : 0 < ‖z D b‖ := by
    rw [hb]
    exact_mod_cast (show 0 < Phase516.radius516 D by omega)
  let P := columns (orders D) (Phase520.kept D)
  let V := rows (z D) r (orders D)
  have hc : P.card ≤ 2748 := by
    unfold P
    rw [column_count]
    have := Phase520.shell_count D lo hi
    omega
  have bound (i : Fin n) : gram V i i - (1023/1024) * (∑ c ∈ P, V i c ^ 2) ≤ 1/50 := by
    have pos := energy_pos (z D) (r i) (orders D) b hbpos
    have mass : (981/1000:ℝ) ≤ ∑ c ∈ P, V i c ^ 2 := by
      unfold P V
      rw [projected (z D) r (orders D) i _ pos]
      apply (le_div_iff₀ pos).mpr
      exact Phase517.shell_share univ (discard D) (fun a => ‖z D a‖) D (r i)
        (orders D) lo (gap i) (fun a _ => ⟨norm_nonneg _, (mem_filter.mp a.property).2⟩)
        ⟨b,mem_univ _,hb⟩ (subset_univ _) (box_count D lo hi)
        (fun a ha => le_trans (mul_le_mul_of_nonneg_left (log_guard D lo hi)
          (sq_nonneg _)) (mem_filter.mp ha).2)
    have unit : gram V i i = 1 := unit_diagonal (z D) r (orders D) i pos
    linarith only [unit,mass]
  have h := transport V P (fun _ => 1/50) bound
  rw [prod_const,card_univ,Fintype.card_fin] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 1024) hc) (by positivity))

end
end TenthDiscriminant.Phase521
#print axioms TenthDiscriminant.Phase521.border_det
#print axioms TenthDiscriminant.Phase521.affine
#print axioms TenthDiscriminant.Phase521.psd
#print axioms TenthDiscriminant.Phase521.split_det
#print axioms TenthDiscriminant.Phase521.one_column
#print axioms TenthDiscriminant.Phase521.restore
#print axioms TenthDiscriminant.Phase521.diagonal_cost
#print axioms TenthDiscriminant.Phase521.transport
#print axioms TenthDiscriminant.Phase521.ellipse_det
