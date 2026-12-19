import TenthDiscriminant.RadialOperator

/-! Boundary-adapted ordinary jets. The change of basis is over the reals.
The original integer Gram is retained for all arithmetic arguments. -/
namespace TenthDiscriminant.Phase498
open Matrix Polynomial
noncomputable section
set_option autoImplicit false

def weight (a : ℤ) (m r s t : ℕ) : ℝ :=
  ((-a)^t * (s.choose t : ℤ) : ℤ) *
    ((r.descFactorial m : ℝ) / ((r-t).descFactorial m : ℝ))

def row (a : ℤ) (m r s : ℕ) (w : ℂ) : ℂ[X] :=
  ∑ t ∈ Finset.range (s+1),
    C (weight a m r s t : ℂ) * (X^(r-t)*C w^(s-t))

private theorem falling_ne {m r : ℕ} (h : m ≤ r) :
    (r.descFactorial m : ℂ) ≠ 0 := by
  exact_mod_cast (show r.descFactorial m ≠ 0 from
    mt Nat.descFactorial_eq_zero_iff_lt.mp (not_lt.mpr h))

theorem top_derivative (a : ℤ) (m r s : ℕ) (w : ℂ) (h : m+s ≤ r) :
    (derivative^[m]) (row a m r s w) =
      C (r.descFactorial m : ℂ) * RadialOperator.polynomial a w (r-m) s := by
  unfold row
  rw [iterate_derivative_sum, RadialOperator.polynomial_expansion,
    min_eq_right (show s ≤ r-m by omega), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  have ht' : t ≤ s := by have := Finset.mem_range.mp ht; omega
  have hn := falling_ne (m := m) (r := r-t) (by omega)
  have he : (weight a m r s t : ℂ) * ((r-t).descFactorial m : ℂ) =
      (r.descFactorial m : ℂ) * (((-a)^t*(s.choose t : ℤ) : ℤ) : ℂ) := by
    unfold weight
    push_cast
    field_simp <;> ring
  rw [iterate_derivative_C_mul, ← map_pow, mul_comm (X^(r-t) : ℂ[X]),
    iterate_derivative_C_mul, iterate_derivative_X_pow_eq_C_mul,
    show r-t-m = r-m-t by omega, zsmul_eq_mul]
  have hc := congrArg (C : ℂ →+* ℂ[X]) he
  rw [map_mul, map_mul, map_intCast] at hc
  calc
    _ = (C (weight a m r s t : ℂ) * C ((r-t).descFactorial m : ℂ)) *
        (X^(r-m-t) * C (w^(s-t))) := by ring
    _ = _ := by rw [hc]; ring

theorem lower_at_zero (a : ℤ) (m r s : ℕ) (w : ℂ) (h : m+s ≤ r)
    (j : ℕ) (hj : j < m) :
    ((derivative^[j]) (row a m r s w)).eval 0 = 0 := by
  unfold row
  rw [iterate_derivative_sum, eval_finset_sum]
  apply Finset.sum_eq_zero
  intro t ht
  have ht' := Finset.mem_range.mp ht
  rw [iterate_derivative_C_mul, ← map_pow, mul_comm (X^(r-t) : ℂ[X]),
    iterate_derivative_C_mul, iterate_derivative_X_pow_eq_C_mul]
  simp [zero_pow (show r-t-j ≠ 0 by omega)]

def target (S r s t : Nat) : Nat := (r-t)*S+(s-t)

def matrix (R S m : ℕ) (a : ℤ) (active : Fin (R*S) → Prop)
    [DecidablePred active] : Matrix (Fin (R*S)) (Fin (R*S)) ℝ :=
  fun i j => if active i then
    ∑ t ∈ Finset.range (i.val%S+1),
      if j.val=target S (i.val/S) (i.val%S) t then
        weight a m (i.val/S) (i.val%S) t else 0
    else if i = j then 1 else 0

theorem term_bounds (R S : Nat) (i : Fin (R*S)) (t : Nat)
    (ht : t ≤ min (i.val/S) (i.val%S)) :
    t ≤ i.val/S ∧ t ≤ i.val%S ∧ i.val%S-t < S := by
  have hS : 0 < S := by
    by_contra h
    have hz : S=0 := by omega
    have hi := i.isLt
    simp [hz] at hi
  have hs := Nat.mod_lt i.val hS
  exact ⟨ht.trans (min_le_left _ _),ht.trans (min_le_right _ _),by omega⟩

private theorem target_lt (R S : Nat) (i : Fin (R*S)) (t : Nat)
    (ht : t ≤ min (i.val/S) (i.val%S)) (hpos : 0 < t) :
    target S (i.val/S) (i.val%S) t < i.val := by
  obtain ⟨hr,hs,_⟩ := term_bounds R S i t ht
  have hm : (i.val/S-t)*S ≤ (i.val/S)*S :=
    Nat.mul_le_mul_right S (Nat.sub_le _ _)
  have he : (i.val/S)*S+i.val%S=i.val := Nat.div_add_mod' _ _
  unfold target
  omega

theorem target_in_range (R S : Nat) (i : Fin (R*S)) (t : Nat)
    (ht : t ≤ min (i.val/S) (i.val%S)) :
    target S (i.val/S) (i.val%S) t < R*S := by
  by_cases hz : t=0
  · subst t
    simpa [target,Nat.div_add_mod'] using i.isLt
  · exact (target_lt R S i t ht (by omega)).trans i.isLt

def targetFin (R S : Nat) (i : Fin (R*S)) (t : Nat) : Fin (R*S) :=
  ⟨target S (i.val/S) (i.val%S) (min t (min (i.val/S) (i.val%S))),
    target_in_range R S i _ (min_le_right _ _)⟩

theorem targetFin_labels (R S : Nat) (i : Fin (R*S)) (t : Nat)
    (ht : t ≤ min (i.val/S) (i.val%S)) :
    (targetFin R S i t).val/S=i.val/S-t ∧
      (targetFin R S i t).val%S=i.val%S-t := by
  have hs := (term_bounds R S i t ht).2.2
  have hS : 0 < S := by omega
  simp only [targetFin,min_eq_left ht,target]
  constructor
  · rw [Nat.mul_comm (i.val/S-t) S,Nat.mul_add_div hS]
    simp [Nat.div_eq_of_lt hs]
  · exact Nat.mul_add_mod_of_lt hs


variable (R S m : ℕ) (a : ℤ) (active : Fin (R*S) → Prop) [DecidablePred active]
variable (valid : ∀ i, active i → m+i.val%S ≤ i.val/S)
include valid

theorem lower_triangular :
    (matrix R S m a active).BlockTriangular
      (OrderDual.toDual : Fin (R*S) → OrderDual (Fin (R*S))) := by
  intro i j hij
  have hij' : i.val < j.val := by simpa using hij
  unfold matrix
  by_cases ha : active i
  · rw [if_pos ha]
    have hv := valid i ha
    apply Finset.sum_eq_zero
    intro t ht
    have := Finset.mem_range.mp ht
    by_cases hz : t=0
    · subst t
      simp [target,Nat.div_add_mod',ne_of_gt hij']
    · have hl := target_lt R S i t (by omega) (by omega)
      simp [ne_of_gt (hl.trans hij')]
  · simp [ha, show i ≠ j by omega]

theorem diagonal_one (i : Fin (R*S)) : matrix R S m a active i i = 1 := by
  unfold matrix
  by_cases ha : active i
  · rw [if_pos ha]
    have hv := valid i ha
    rw [Finset.sum_eq_single 0]
    · have hn : ((i.val/S).descFactorial m : ℝ) ≠ 0 := by
        exact_mod_cast (show (i.val/S).descFactorial m ≠ 0 from
          mt Nat.descFactorial_eq_zero_iff_lt.mp (by omega))
      simp [target,Nat.div_add_mod',weight,div_self hn]
    · intro t ht ht0
      have := Finset.mem_range.mp ht
      have hl := target_lt R S i t (by omega) (by omega)
      simp [ne_of_gt hl]
    · simp
  · simp [ha]

theorem determinant_one : (matrix R S m a active).det = 1 := by
  rw [Matrix.det_of_lowerTriangular _ (lower_triangular R S m a active valid)]
  simp [diagonal_one R S m a active valid]

theorem gram_det (G : Matrix (Fin (R*S)) (Fin (R*S)) ℝ) :
    (matrix R S m a active * G * (matrix R S m a active).transpose).det = G.det := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    determinant_one R S m a active valid, one_mul, mul_one]

theorem polynomial_action (i : Fin (R*S)) (ha : active i) (w : ℂ) :
    ∑ h : Fin (R*S), C (matrix R S m a active i h : ℂ) *
      (X^(h.val/S)*C w^(h.val%S)) = row a m (i.val/S) (i.val%S) w := by
  have hv := valid i ha
  simp only [matrix, if_pos ha, Complex.ofReal_sum, map_sum, Finset.sum_mul, row]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t ht
  have := Finset.mem_range.mp ht
  have ht' : t ≤ min (i.val/S) (i.val%S) := by omega
  have he (h : Fin (R*S)) : h.val=target S (i.val/S) (i.val%S) t ↔ h=targetFin R S i t := by
    rw [← Fin.ext_iff]
    simp only [targetFin, min_eq_left ht']
  obtain ⟨hr,hs⟩ := targetFin_labels R S i t ht'
  rw [Finset.sum_eq_single (targetFin R S i t)]
  · rw [if_pos ((he _).mpr rfl), hr, hs]
  · intro j _ hj
    rw [if_neg (mt (he j).mp hj)]
    simp
  · simp

theorem jet_action (i : Fin (R*S)) (ha : active i) (w z : ℂ) (j : ℕ) :
    ∑ h : Fin (R*S), (matrix R S m a active i h : ℂ) *
      ((derivative^[j]) (X^(h.val/S)*C w^(h.val%S))).eval z =
      ((derivative^[j]) (row a m (i.val/S) (i.val%S) w)).eval z := by
  rw [← polynomial_action R S m a active valid i ha w,iterate_derivative_sum,eval_finset_sum]
  simp only [iterate_derivative_C_mul,eval_mul,eval_C]

end
end TenthDiscriminant.Phase498
