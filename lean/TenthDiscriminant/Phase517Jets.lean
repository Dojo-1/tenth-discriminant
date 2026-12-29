import TenthDiscriminant.Phase516Concentration
import TenthDiscriminant.Phase516Domain

namespace TenthDiscriminant.Phase517
open Finset FirstCertificate
noncomputable section

/-- Squared magnitude of the ordinary h-th derivative of z^r at |z| = x.
The falling factorial includes the factor h! of an ordinary jet. -/
def jet (r h : ℕ) (x : ℝ) : ℝ :=
  ((r.descFactorial h : ℝ) * x^(r-h))^2

/-- Cross multiplication also covers the centre of the ellipse. -/
theorem adjacent (r h : ℕ) (hh : h < r) (x : ℝ) :
    ((r-h : ℕ) : ℝ)^2 * jet r h x = x^2 * jet r (h+1) x := by
  have step : x^(r-h) = x^(r-(h+1)) * x := by
    rw [← pow_succ, show r-(h+1)+1 = r-h by omega]
  unfold jet
  rw [step, Nat.descFactorial_succ, Nat.cast_mul]
  ring

/-- The factor 17/128 is the radius guard divided by the degree gap.
No sampling or asymptotic approximation is needed. -/
theorem jet_decay (D r h : ℕ) (large : 873600000 ≤ D)
    (gap : h + 2 * Phase485.S28 D ≤ r)
    (x : ℝ) (hx : 0 ≤ x) (inside : x ≤ Phase516.radius516 D) :
    jet r h x ≤ (18/1000:ℝ) * jet r (h+1) x := by
  obtain ⟨hs,_,_,_,_,hguard⟩ := Phase516.stronger_dimensions_873600000 D large
  have hh : h < r := by omega
  have pos : (0:ℝ) < ((r-h : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < r-h by omega)
  have size : 128 * (Phase516.radius516 D : ℝ) ≤ 17 * ((r-h : ℕ) : ℝ) := by
    exact_mod_cast (show 128 * Phase516.radius516 D ≤ 17 * (r-h) by omega)
  have ratio : x ≤ (17/128:ℝ) * ((r-h : ℕ) : ℝ) := by linarith
  have bound : x^2 ≤ (18/1000:ℝ) * ((r-h : ℕ) : ℝ)^2 := by
    apply (pow_le_pow_left₀ hx ratio 2).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
  apply le_of_mul_le_mul_left _ (pow_pos pos 2)
  rw [adjacent r h hh x]
  have nextPos : 0 ≤ jet r (h+1) x := sq_nonneg _
  linarith only [mul_le_mul_of_nonneg_right bound nextPos]

/-- Sum over points before summing over orders. The same nonnegative
weight at a point must be used at every derivative order. -/
theorem top_share {α : Type} (P : Finset α) (x w : α → ℝ)
    (D r m : ℕ) (large : 873600000 ≤ D)
    (gap : m + 2 * Phase485.S28 D ≤ r)
    (inside : ∀ a ∈ P, 0 ≤ x a ∧ x a ≤ Phase516.radius516 D)
    (weights : ∀ a ∈ P, 0 ≤ w a) :
    (982/1000:ℝ) * (∑ j ∈ range (m+1), ∑ a ∈ P, w a * jet r (m-j) (x a)) ≤
      ∑ a ∈ P, w a * jet r m (x a) := by
  let E := fun j : ℕ => ∑ a ∈ P, w a * jet r (m-j) (x a)
  have positive (j : ℕ) : 0 ≤ E j :=
    sum_nonneg fun a ha => mul_nonneg (weights a ha) (sq_nonneg _)
  have decay (j : ℕ) (hj : j < m) : E (j+1) ≤ (18/1000:ℝ) * E j := by
    unfold E
    rw [mul_sum]
    apply sum_le_sum
    intro a ha
    have step := jet_decay D r (m-(j+1)) large (by omega) (x a)
      (inside a ha).1 (inside a ha).2
    rw [show m-(j+1)+1 = m-j by omega] at step
    exact (mul_le_mul_of_nonneg_left step (weights a ha)).trans_eq (mul_left_comm _ _ _)
  change (982/1000:ℝ) * (∑ j ∈ range (m+1), E j) ≤ E 0
  linarith only [Phase516.derivative_tail E m positive decay]

/-- A point at squared radial fraction y loses a factor D² once the
relative deficit times S reaches log D. -/
theorem radial_loss (D S k : ℕ) (hd : 0 < D) (gap : 2*S ≤ k)
    (y : ℝ) (hy : 0 ≤ y) (hu : y ≤ 1)
    (outside : Real.log D ≤ S * (1-y)) :
    y^k ≤ 1/(D:ℝ)^2 := by
  have hD : (0:ℝ) < D := by exact_mod_cast hd
  have hk : 2*(S:ℝ) ≤ k := by exact_mod_cast gap
  have tangent : y ≤ Real.exp (y-1) := by
    linarith only [Real.add_one_le_exp (y-1)]
  have exponent : (k:ℝ)*(y-1) ≤ -(2 * Real.log D) := by
    linarith only [outside, mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hu)]
  calc
    _ ≤ Real.exp (y-1)^k := pow_le_pow_left₀ hy tangent k
    _ = Real.exp ((k:ℝ)*(y-1)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (-(2 * Real.log D)) := Real.exp_le_exp.mpr exponent
    _ = 1/(D:ℝ)^2 := by
      rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log hD, one_div, pow_two]

/-- Compare directly with the boundary jet. The shell test uses squared
radii, so no square roots or nonzero jet assumptions enter the proof. -/
theorem outside_jet (D S r m : ℕ) (hd : 0 < D) (gap : m + 2*S ≤ r)
    (x ρ : ℝ) (hr : 0 < ρ) (inside : x^2 ≤ ρ^2)
    (outside : ρ^2 * Real.log D ≤ S * (ρ^2-x^2)) :
    jet r m x ≤ (1/(D:ℝ)^2) * jet r m ρ := by
  have hr2 := pow_pos hr 2
  have deficit : Real.log D ≤ S * (1-x^2/ρ^2) := by
    rw [← div_self (ne_of_gt hr2), ← sub_div, ← mul_div_assoc]
    exact (le_div_iff₀ hr2).mpr (by linarith only [outside])
  have loss := radial_loss D S (r-m) hd (by omega) (x^2/ρ^2)
    (div_nonneg (sq_nonneg _) hr2.le) ((div_le_one hr2).mpr inside) deficit
  rw [div_pow] at loss
  have power := (div_le_iff₀ (pow_pos hr2 (r-m))).mp loss
  unfold jet
  rw [mul_pow, mul_pow, ← pow_mul x, ← pow_mul ρ, Nat.mul_comm (r-m) 2,
    pow_mul x 2, pow_mul ρ 2]
  exact (mul_le_mul_of_nonneg_left power (sq_nonneg _)).trans_eq (mul_left_comm _ _ _)

/-- For counting measure, one boundary point pays for all discarded
points. The conclusion compares with the entire unnormalised row. -/
theorem shell_share {α : Type} [DecidableEq α] (P Q : Finset α) (x : α → ℝ)
    (D r m : ℕ) (large : 873600000 ≤ D)
    (gap : m + 2 * Phase485.S28 D ≤ r)
    (inside : ∀ a ∈ P, 0 ≤ x a ∧ x a ≤ Phase516.radius516 D)
    (boundary : ∃ a ∈ P, x a = Phase516.radius516 D)
    (subset : Q ⊆ P) (count : Q.card ≤ D)
    (outside : ∀ a ∈ Q, (Phase516.radius516 D : ℝ)^2 * Real.log D ≤
      Phase485.S28 D * ((Phase516.radius516 D : ℝ)^2 - (x a)^2)) :
    (981/1000:ℝ) * (∑ j ∈ range (m+1), ∑ a ∈ P, jet r (m-j) (x a)) ≤
      ∑ a ∈ P \ Q, jet r m (x a) := by
  have top := top_share P x (fun _ => 1) D r m large gap inside (by intros; norm_num)
  simp only [one_mul] at top
  obtain ⟨b,hb,eq⟩ := boundary
  obtain ⟨_,_,_,_,hr,_⟩ := Phase516.stronger_dimensions_873600000 D large
  have pos : (0:ℝ) < Phase516.radius516 D := by
    exact_mod_cast (show 0 < Phase516.radius516 D by omega)
  have anchor : jet r m (Phase516.radius516 D) ≤ ∑ a ∈ P, jet r m (x a) := by
    rw [← eq]
    exact single_le_sum (f := fun a => jet r m (x a)) (fun _ _ => sq_nonneg _) hb
  have cost := Phase516.excluded_mass Q (fun _ => 1/(D:ℝ)^2) D
    (by omega) count (fun _ _ => le_rfl)
  have lost : (∑ a ∈ Q, jet r m (x a)) ≤ (1/1000:ℝ) * ∑ a ∈ P, jet r m (x a) := by
    refine le_trans ?_ (mul_le_mul cost anchor (sq_nonneg _) (by norm_num))
    rw [sum_mul]
    apply sum_le_sum
    intro a ha
    obtain ⟨hx,hρ⟩ := inside a (subset ha)
    exact outside_jet D _ r m (by omega) gap _ _ pos
      (pow_le_pow_left₀ hx hρ 2) (outside a ha)
  have split := sum_sdiff subset (f := fun a => jet r m (x a))
  have nn : 0 ≤ ∑ a ∈ P, jet r m (x a) := sum_nonneg fun _ _ => sq_nonneg _
  linarith only [top,lost,split,nn]

end
end TenthDiscriminant.Phase517

#print axioms TenthDiscriminant.Phase517.adjacent
#print axioms TenthDiscriminant.Phase517.jet_decay
#print axioms TenthDiscriminant.Phase517.top_share
#print axioms TenthDiscriminant.Phase517.radial_loss
#print axioms TenthDiscriminant.Phase517.outside_jet
#print axioms TenthDiscriminant.Phase517.shell_share
