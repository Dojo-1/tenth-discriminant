import TenthDiscriminant.Phase518Gram

namespace TenthDiscriminant.Phase519
open Finset FirstCertificate FirstCertificate.Tuned Phase408 RadialCutoff
open scoped Classical
noncomputable section

def point (D : ℕ) (p : ℤ × ℤ) : ℂ :=
  (p.1 : ℂ) + (p.2 : ℂ) * (Real.sqrt D : ℂ) * Complex.I

def box (D : ℕ) : Finset (ℤ × ℤ) :=
  Icc (-(Phase516.radius516 D : ℤ)) (Phase516.radius516 D : ℤ) ×ˢ
    Icc (-69 : ℤ) 69

def ellipse (D : ℕ) := (box D).filter fun p => ‖point D p‖ ≤ Phase516.radius516 D

def z (D : ℕ) (a : ↥(ellipse D)) := point D a.val

def discard (D : ℕ) : Finset ↥(ellipse D) :=
  univ.filter fun a => (Phase516.radius516 D : ℝ)^2 * 21 ≤
    (Phase485.S28 D : ℝ) * ((Phase516.radius516 D : ℝ)^2 - ‖z D a‖^2)

def orders (D : ℕ) := Phase485.S28 D - 1
def size (D : ℕ) := (2 * Phase485.S28 D + 171) / 172
def degree (D : ℕ) (i : Fin (size D)) :=
  orders D + 2 * Phase485.S28 D + 172 * i.val

theorem box_count (D : ℕ) (lo : 873600000 ≤ D) (hi : D < 895745041) :
    (discard D).card ≤ D := by
  have hr := (Phase516.stronger_dimensions_873600000 D lo).2.2.2.2.2
  unfold Phase485.S28 R envelopeR at hr
  calc
    _ ≤ (univ : Finset ↥(ellipse D)).card := card_le_card (subset_univ _)
    _ = (ellipse D).card := by simp
    _ ≤ (box D).card := card_le_card (filter_subset _ _)
    _ ≤ D := by
      rw [box, card_product, Int.card_Icc, Int.card_Icc]
      norm_num
      rw [show (139 : ℤ).toNat = 139 by rfl]
      omega

theorem log_guard (D : ℕ) (lo : 873600000 ≤ D) (hi : D < 895745041) :
    Real.log D ≤ 21 := by
  have hp : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hu : (D : ℝ) ≤ 2^30 := by
    exact_mod_cast (show D ≤ 2^30 by norm_num; omega)
  apply (Real.log_le_log hp hu).trans
  rw [Real.log_pow]
  norm_num
  linarith [Real.log_two_lt_d9]

/-- The remaining counting obligation is stated for the actual filtered columns. -/
theorem ellipse_gram (D : ℕ) (lo : 873600000 ≤ D) (hi : D < 895745041)
    (shell : (univ \ discard D).card ≤ 1374) :
    let V := Phase518.rows (z D) (degree D) (orders D)
    30 * (size D : ℝ) < ∑ i, ∑ j ∈ univ.erase i, ((V * V.transpose) i j)^2 := by
  dsimp only
  obtain ⟨hs,_,_,_,hr,_⟩ := Phase516.stronger_dimensions_873600000 D lo
  let p : ℤ × ℤ := (Phase516.radius516 D, 0)
  have he : ‖point D p‖ = (Phase516.radius516 D : ℝ) := by
    simp [point, p]
  have hm : p ∈ ellipse D := by
    apply mem_filter.mpr
    exact ⟨by simp [box, p], he.le⟩
  let b : ↥(ellipse D) := ⟨p, hm⟩
  have hb : ‖z D b‖ = (Phase516.radius516 D : ℝ) := he
  have keep : 0 < (univ \ discard D).card := by
    apply card_pos.mpr
    refine ⟨b, mem_sdiff.mpr ⟨mem_univ _, ?_⟩⟩
    intro h
    have h' := (mem_filter.mp h).2
    rw [hb, sub_self, mul_zero] at h'
    have hpos : (0 : ℝ) < Phase516.radius516 D := by
      exact_mod_cast (show 0 < Phase516.radius516 D by omega)
    exact (not_le_of_gt (by positivity)) h'
  have g := Phase518.gram_bound (z D) (degree D) (orders D) D (discard D)
    lo (fun i => Nat.le_add_right _ _)
    (fun a => (mem_filter.mp a.property).2) ⟨b,hb⟩ (box_count D lo hi) keep
    (fun a ha => le_trans (mul_le_mul_of_nonneg_left (log_guard D lo hi)
      (sq_nonneg _)) (mem_filter.mp ha).2)
  rw [Fintype.card_fin] at g
  have hn : (90698 : ℝ) ≤ size D := by
    exact_mod_cast (show 90698 ≤ size D by unfold size; omega)
  have hh : (((univ \ discard D).card : ℕ) : ℝ) ≤ 1374 := by exact_mod_cast shell
  by_contra! h
  have hn' : 0 < (size D : ℝ) := by linarith
  have bad := g.trans (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl (size D : ℝ)) h) (by positivity))
  have worse := bad.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)) (by positivity))
  nlinarith only [worse, mul_le_mul_of_nonneg_right hn hn'.le, hn']

end
end TenthDiscriminant.Phase519

#print axioms TenthDiscriminant.Phase519.box_count
#print axioms TenthDiscriminant.Phase519.log_guard
#print axioms TenthDiscriminant.Phase519.ellipse_gram
