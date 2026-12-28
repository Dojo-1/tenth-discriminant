import TenthDiscriminant.Phase514Rotation
import TenthDiscriminant.Phase514Binomial

/-! Boundary-adapted ordinary jets. The change of basis is over the reals.
The original integer Gram is retained for all arithmetic arguments. -/
namespace TenthDiscriminant.Phase514
open Matrix Polynomial
noncomputable section
set_option autoImplicit false

/-- Differentiating X^(r-t) m times produces a falling factorial.
The ratio compensates for that change so each term has the same multiplier. -/
def weight (a : ℕ → ℝ) (m r s t : ℕ) : ℝ :=
  a t *
    ((r.descFactorial m : ℝ) / ((r-t).descFactorial m : ℝ))

def row (a : ℕ → ℝ) (m r s : ℕ) (w : ℂ) : ℂ[X] :=
  ∑ t ∈ Finset.range (s+1),
    C (weight a m r s t : ℂ) * (X^(r-t)*C w^(s-t))

private theorem falling_ne {m r : ℕ} (h : m ≤ r) :
    (r.descFactorial m : ℂ) ≠ 0 := by
  exact_mod_cast (show r.descFactorial m ≠ 0 from
    mt Nat.descFactorial_eq_zero_iff_lt.mp (not_lt.mpr h))

def evalR (a : ℕ → ℝ) (s : ℕ) (x : ℝ) := ∑ t ∈ Finset.range (s+1), a t * x^(s-t)

theorem top_derivative (a : ℕ → ℝ) (m r s : ℕ) (w z : ℂ) (x : ℝ)
    (h : m+s ≤ r) (hz : z*w = (x:ℂ)) :
    ((derivative^[m]) (row a m r s w)).eval z =
      (r.descFactorial m : ℂ) * z^(r-m-s) * (evalR a s x:ℂ) := by
  unfold row evalR
  rw [iterate_derivative_sum,eval_finset_sum,Complex.ofReal_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  have ht' : t ≤ s := by have := Finset.mem_range.mp ht; omega
  have hn := falling_ne (m := m) (r := r-t) (by omega)
  have he : (weight a m r s t : ℂ) * ((r-t).descFactorial m : ℂ) =
      (r.descFactorial m : ℂ) * (a t : ℂ) := by
    unfold weight
    push_cast
    field_simp <;> ring
  rw [iterate_derivative_C_mul, ← map_pow, mul_comm (X^(r-t) : ℂ[X]),
    iterate_derivative_C_mul, iterate_derivative_X_pow_eq_C_mul]
  simp only [eval_mul,eval_pow,eval_X,eval_C,Complex.ofReal_mul,Complex.ofReal_pow]
  rw [← hz, mul_pow, show r-t-m=r-m-s+(s-t) by omega,pow_add]
  linear_combination z^(r-m-s)*z^(s-t)*w^(s-t) * he

theorem lower_at_zero (a : ℕ → ℝ) (m r s : ℕ) (w : ℂ) (h : m+s ≤ r)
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

/-- Offset t sends (r,s) to (r-t,s-t). This preserves r-s and puts every
positive offset strictly earlier in the flattened row order. -/
def target (S r s t : Nat) : Nat := (r-t)*S+(s-t)

def matrix (R S m : ℕ) (a : ℕ → ℝ) (active : Fin (R*S) → Prop)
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


variable (R S m : ℕ) (a : ℕ → ℝ) (active : Fin (R*S) → Prop) [DecidablePred active]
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

theorem diagonal_one (h0 : a 0 = 1) (i : Fin (R*S)) : matrix R S m a active i i = 1 := by
  unfold matrix
  by_cases ha : active i
  · rw [if_pos ha]
    have hv := valid i ha
    rw [Finset.sum_eq_single 0]
    · have hn : ((i.val/S).descFactorial m : ℝ) ≠ 0 := by
        exact_mod_cast (show (i.val/S).descFactorial m ≠ 0 from
          mt Nat.descFactorial_eq_zero_iff_lt.mp (by omega))
      simp [target,Nat.div_add_mod',weight,h0,div_self hn]
    · intro t ht ht0
      have := Finset.mem_range.mp ht
      have hl := target_lt R S i t (by omega) (by omega)
      simp [ne_of_gt hl]
    · simp
  · simp [ha]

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
    rw [Fin.ext_iff]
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

omit valid
open Finset
/-- Expand the averaged monic polynomial in descending powers. The offset
zero coefficient is one, which preserves the diagonal of the row map. -/
def coeff (k s rho t : ℕ) : ℝ :=
  average k s (fun j => (-((rho:ℝ)^2))^t * j.choose t)

theorem coeff_zero (k s rho : ℕ) : coeff k s rho 0 = 1 := by
  have hp := layer_pos k s
  simp [coeff,average,sq, hp.ne']

theorem expansion (s j : ℕ) (hj : j ≤ s) (v x : ℝ) :
    (∑ t ∈ range (s+1), ((-v)^t * j.choose t) * x^(s-t)) = piece s j v x := by
  unfold piece
  rw [show x-v = -v+x by ring,add_pow,mul_sum]
  symm
  calc
    _ = ∑ t ∈ range (j+1), ((-v)^t * j.choose t) * x^(s-t) := by
      apply sum_congr rfl
      intro t ht
      have := mem_range.mp ht
      rw [show s-t=s-j+(j-t) by omega,pow_add]
      ring
    _ = _ := sum_subset (range_mono (by omega)) (by
      intro t _ ht
      rw [Nat.choose_eq_zero_of_lt (by simp only [mem_range] at ht; omega)]
      simp)

theorem eval_coeff (k s rho : ℕ) (x : ℝ) :
    evalR (coeff k s rho) s x = average k s (fun j => piece s j ((rho:ℝ)^2) x) := by
  unfold evalR coeff average
  simp only [div_mul_eq_mul_div,Finset.sum_mul,← Finset.sum_div]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro V hv
  rw [sum_comm]
  apply sum_congr rfl
  intro U _
  exact expansion s (V \ U).card ((card_le_card sdiff_subset).trans_eq (mem_powersetCard.mp hv).2) _ _

/-- Convert the exact binomial denominator into a power saving.
The price 75N covers the factor dim + 1 uniformly for every s < N. -/
theorem full_max (b s rho N : ℕ) (hb : 0 < b) (hu : b ≤ 36) (hr : 1000 ≤ rho)
    (hs : s < N) {x : ℝ} (hx : 0 ≤ x) (hv : x ≤ (rho:ℝ)^2) :
    x^(b*s) * |evalR (coeff b s rho) s x| ≤
      ((rho:ℝ)^2)^((b+1)*s) * (reduced b)^s * (75*(N:ℝ)) := by
  rw [eval_coeff]
  have hrp : 0 < rho := by omega
  refine (rotation b s _ _ (by positivity) hx hv).trans ?_
  have hp := layer_pos b s
  have h := binomial (2*b+1) s (by omega)
  rw [show 2*b+1+1=2*b+2 by omega] at h
  change 1 ≤ ((dim b s).choose s:ℝ) * (Phase498.sectionConstant (2*b+1))^s * ((dim b s:ℝ)+1) at h
  rw [← layer_card b s] at h
  have hN : ((dim b s:ℕ):ℝ)+1 ≤ 75*(N:ℝ) := by
    exact_mod_cast (show dim b s+1 ≤ 75*N by unfold dim; nlinarith)
  have hc : 0 ≤ Phase498.sectionConstant (2*b+1) := by unfold Phase498.sectionConstant; positivity
  have hred := hc.trans (improve b hb hu)
  have hh : 1 ≤ ((layer b s).card:ℝ) * (reduced b)^s * (75*(N:ℝ)) :=
    h.trans (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc (improve b hb hu) s)
      hp.le) hN (by positivity) (by positivity))
  apply (div_le_iff₀ hp).mpr
  exact (le_mul_of_one_le_right (by positivity) hh).trans_eq (by ring)

open Phase498 (sectionConstant power_le_rising jet_descent)
open scoped ComplexConjugate
set_option maxHeartbeats 12000000
theorem shifted_scalar (b S d s rho N : ℕ) (hN : s < N) (h12 : b ≤ 36) (hbig : 1000 ≤ rho) (hb : 0 < b) (hs : s ≤ S)
    (hd : 2*(b*S) ≤ d) {u x : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hx : 0 ≤ x) (hxr : x ≤ (rho : ℝ)) :
    (u*x)^d * |evalR (coeff b s rho) s (u*x^2)| ≤
      (rho : ℝ)^(d+2*s) * (reduced b)^s * (75*(N:ℝ)) * u^(b*S) := by
  have hr := hx.trans hxr
  have hu0 := hu.1
  have hv : u*x^2 ≤ (rho : ℝ)^2 :=
    (mul_le_of_le_one_left (sq_nonneg x) hu.2).trans (pow_le_pow_left₀ hx hxr 2)
  have hux : u*x ≤ (rho : ℝ) := (mul_le_of_le_one_left hx hu.2).trans hxr
  have hpow := full_max b s rho N hb h12 hbig hN (show 0 ≤ u*x^2 by positivity) hv
  have he : 2*(b*S)+(d-2*(b*S)) = d := by omega
  have ht := Nat.mul_le_mul_left b hs
  have he' : b*s+(b*S-b*s) = b*S := by omega
  calc
    _ = u^(b*S) * (u*x)^(d-2*(b*S)) * (u*x^2)^(b*S-b*s) *
        ((u*x^2)^(b*s) * |evalR (coeff b s rho) s (u*x^2)|) := by
      conv_lhs => rw [← he, pow_add, pow_mul]
      have hsplit : (u*x^2)^(b*S) = (u*x^2)^(b*s) * (u*x^2)^(b*S-b*s) := by
        rw [← pow_add, he']
      have hsq : ((u*x)^2)^(b*S) = u^(b*S)*(u*x^2)^(b*S) := by
        rw [← mul_pow]
        congr 1
        ring
      rw [hsq,hsplit]
      ring
    _ ≤ u^(b*S) * (rho : ℝ)^(d-2*(b*S)) * ((rho : ℝ)^2)^(b*S-b*s) *
        (((rho : ℝ)^2)^((b+1)*s) * (reduced b)^s * (75*(N:ℝ))) := by
      apply mul_le_mul _ hpow (mul_nonneg (by positivity) (abs_nonneg _)) (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hux _) (by positivity))
        (pow_le_pow_left₀ (by positivity) hv _) (by positivity) (by positivity)
    _ = _ := by
      rw [pow_mul ((rho : ℝ)^2) (b+1) s, ← pow_mul (rho : ℝ) 2 (b*S-b*s),
        ← pow_mul (rho : ℝ) 2 (b+1), ← pow_mul (rho : ℝ) (2*(b+1)) s]
      have hex : d-2*(b*S) + 2*(b*S-b*s) + 2*(b+1)*s = d+2*s := by
        rw [show 2*(b+1)*s = 2*(b*s)+2*s by ring]
        omega
      rw [← hex, pow_add (rho : ℝ), pow_add (rho : ℝ)]
      ring

/-- The PHB-V estimate for the actual compensated ordinary jets, with
w fixed to the conjugate of the endpoint along the entire segment. -/
theorem shifted_descent (b S m r s rho N : ℕ) (hN : s < N) (h12 : b ≤ 36) (hbig : 1000 ≤ rho) (hb : 0 < b) (hs : s ≤ S)
    (hr : m+s+2*(b*S) ≤ r) (z : ℂ) (hz : ‖z‖ ≤ (rho : ℝ))
    (h : ℕ) (hh : h ≤ m) :
    ‖((derivative^[m-h]) (row (coeff b s rho) m r s (conj z))).eval z‖ ≤
      ((r.descFactorial m : ℝ) * (rho : ℝ)^(r-m-s+2*s) * (reduced b)^s * (75*(N:ℝ))) *
        ‖z‖^h / (((b*S+1).ascFactorial h : ℕ) : ℝ) := by
  let A := (r.descFactorial m : ℝ) * (rho : ℝ)^(r-m-s+2*s) * (reduced b)^s * (75*(N:ℝ))
  have ht : ∀ u ∈ Set.Icc (0:ℝ) 1,
      ‖((derivative^[m]) (row (coeff b s rho) m r s (conj z))).eval ((u:ℂ)*z)‖ ≤ A*u^(b*S) := by
    intro u hu
    have he : (u:ℂ)*z*conj z = ((u*‖z‖^2:ℝ):ℂ) := by
      rw [mul_assoc,Complex.mul_conj']
      push_cast
      rfl
    rw [top_derivative _ _ _ _ _ _ _ (by omega) he, norm_mul,norm_mul,Complex.norm_natCast,
      norm_pow,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hu.1,
      Complex.norm_real,Real.norm_eq_abs]
    have hsc := shifted_scalar b S (r-m-s) s rho N hN h12 hbig hb hs (by omega) hu (norm_nonneg z) hz
    have hmul := mul_le_mul_of_nonneg_left hsc (Nat.cast_nonneg (α := ℝ) (r.descFactorial m))
    unfold A
    rw [mul_assoc (r.descFactorial m : ℝ) ((u*‖z‖)^(r-m-s))]
    refine hmul.trans_eq ?_
    ring
  have hd := jet_descent _ z (b*S) m A (lower_at_zero (coeff b s rho) m r s (conj z) (by omega)) ht h hh 1 ⟨zero_le_one, le_rfl⟩
  simpa [A] using hd

theorem shifted_jet (b S m r s rho N : ℕ) (hN : s < N) (h12 : b ≤ 36) (hbig : 1000 ≤ rho) (hb : 0 < b) (hs : s ≤ S)
    (hr : m+s+2*(b*S) ≤ r) (z : ℂ) (hz : ‖z‖ ≤ (rho : ℝ))
    (hsmall : rho ≤ S) (j : ℕ) (hj : j ≤ m) :
    ‖((derivative^[j]) (row (coeff b s rho) m r s (conj z))).eval z‖ ≤
      (r.descFactorial m : ℝ) * (rho : ℝ)^(r-m-s+2*s) * (reduced b)^s * (75*(N:ℝ)) := by
  have hd := shifted_descent b S m r s rho N hN h12 hbig hb hs hr z hz (m-j) (by omega)
  rw [show m-(m-j) = j by omega] at hd
  apply hd.trans
  have hpos : (0 : ℝ) < ((b*S+1).ascFactorial (m-j) : ℝ) := by
    exact_mod_cast Nat.ascFactorial_pos (b*S) (m-j)
  apply (div_le_iff₀ hpos).mpr
  have hc : 0 ≤ reduced b := by unfold reduced sectionConstant; positivity
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hbs : S ≤ b*S := by simpa using Nat.mul_le_mul_right S hb
  have hnat : rho^(m-j) ≤ (b*S+1).ascFactorial (m-j) :=
    (Nat.pow_le_pow_left (show rho ≤ b*S+1 by omega) _).trans (power_le_rising _ _)
  exact (pow_le_pow_left₀ (norm_nonneg z) hz (m-j)).trans (by exact_mod_cast hnat)

end
end TenthDiscriminant.Phase514
