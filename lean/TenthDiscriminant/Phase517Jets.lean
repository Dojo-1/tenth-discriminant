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

end
end TenthDiscriminant.Phase517

#print axioms TenthDiscriminant.Phase517.adjacent
#print axioms TenthDiscriminant.Phase517.jet_decay
#print axioms TenthDiscriminant.Phase517.top_share
