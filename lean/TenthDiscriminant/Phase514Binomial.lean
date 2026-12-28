import TenthDiscriminant.Phase498Bridge
open Finset
namespace TenthDiscriminant.Phase514
noncomputable section
set_option maxHeartbeats 6000000

theorem adjacent (n i : ℕ) (hi : i < n) :
    n.choose (i+1)*(i+1) = n.choose i*(n-i) := by
  have ha := Nat.choose_mul_factorial_mul_factorial (show i+1 ≤ n by omega)
  have hb := Nat.choose_mul_factorial_mul_factorial hi.le
  rw [Nat.factorial_succ] at ha
  have he : (n-i).factorial = (n-i)*(n-(i+1)).factorial := by
    conv_lhs => rw [show n-i = n-(i+1)+1 by omega, Nat.factorial_succ]
    rw [show n-(i+1)+1 = n-i by omega]
  rw [he] at hb
  apply Nat.eq_of_mul_eq_mul_right (show 0 < i.factorial*(n-(i+1)).factorial by positivity)
  calc
    _ = n.factorial := by rw [← ha]; ring
    _ = _ := by rw [← hb]; ring

def mass (a n i : ℕ) := n.choose i * a^(n-i)
theorem mode (a n s i : ℕ) (hn : n = (a+1)*s) (hi : i ≤ n) :
    mass a n i ≤ mass a n s := by
  have hs : s ≤ n := by nlinarith
  have hr (j : ℕ) (hj : j < n) :
      mass a n (j+1)*((j+1)*a) = mass a n j*(n-j) := by
    unfold mass
    have he : a^(n-j) = a^(n-(j+1))*a := by rw [← pow_succ, show n-(j+1)+1=n-j by omega]
    rw [he]
    calc
      _ = (n.choose (j+1)*(j+1))*(a^(n-(j+1))*a) := by ring
      _ = _ := by rw [adjacent n j hj]; ring
  by_cases h : i ≤ s
  · have aux (t : ℕ) (ht : t ≤ s) : mass a n (s-t) ≤ mass a n s := by
      induction t with
      | zero => simp
      | succ t ih =>
        let j := s-(t+1)
        have hj : j < s := by unfold j; omega
        have hle : (j+1)*a ≤ n-j := by
          have hmul := Nat.mul_le_mul_right a (show j+1 ≤ s by omega)
          nlinarith [Nat.sub_add_cancel (show j ≤ n by omega)]
        have h1 := Nat.mul_le_mul_left (mass a n (j+1)) hle
        rw [hr j (by omega)] at h1
        have hh := Nat.le_of_mul_le_mul_right h1 (show 0 < n-j by omega)
        rw [show j+1=s-t by unfold j; omega] at hh
        exact hh.trans (ih (by omega))
    simpa [Nat.sub_sub_self h] using aux (s-i) (by omega)
  · have aux (t : ℕ) (ht : s+t ≤ n) : mass a n (s+t) ≤ mass a n s := by
      induction t with
      | zero => simp
      | succ t ih =>
        let j := s+t
        have hj : j < n := by unfold j; omega
        have hle : n-j ≤ (j+1)*a := by
          have hmul := Nat.mul_le_mul_right a (show s ≤ j+1 by unfold j; omega)
          nlinarith [Nat.sub_add_cancel hj.le, show s ≤ j by unfold j; omega]
        have h1 := Nat.mul_le_mul_left (mass a n (j+1)) hle
        rw [hr j hj] at h1
        exact (Nat.le_of_mul_le_mul_right h1 (show 0 < n-j by omega)).trans (ih (by omega))
    simpa [Nat.add_sub_of_le (le_of_not_ge h)] using aux (i-s) (by omega)

theorem binomial (a s : ℕ) (ha : 0 < a) :
    (1:ℝ) ≤ (((a+1)*s).choose s:ℝ) * (Phase498.sectionConstant a)^s * ((((a+1)*s:ℕ):ℝ)+1) := by
  let n := (a+1)*s
  have hm : (a+1)^n ≤ (n+1)*mass a n s := by
    rw [Nat.add_comm a 1,add_pow]
    have he : (∑ i ∈ range (n+1), mass a n i) ≤ ∑ _i ∈ range (n+1), mass a n s :=
      sum_le_sum (fun i hi => mode a n s i rfl (by have := mem_range.mp hi; omega))
    simp only [sum_const,card_range,smul_eq_mul] at he
    simpa [mass, mul_comm] using he
  have h : ((a:ℝ)+1)^n ≤ ((n:ℝ)+1)*(n.choose s*(a:ℝ)^(n-s)) := by
    unfold mass at hm
    exact_mod_cast hm
  have h1 : n-s = a*s := by unfold n; rw [add_mul,one_mul,Nat.add_sub_cancel]
  have h2 : ((a:ℝ)+1)^n = ((a:ℝ)+1)^(a*s)*((a:ℝ)+1)^s := by
    rw [← pow_add]; congr 1; unfold n; ring
  rw [h1,h2] at h
  change (1:ℝ) ≤ (n.choose s:ℝ) * (Phase498.sectionConstant a)^s * ((n:ℝ)+1)
  unfold Phase498.sectionConstant
  rw [div_pow, ← pow_mul, div_pow]
  field_simp
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith only [h]

def reduced (k : ℕ) : ℝ := 1/2 * Phase498.sectionConstant k

theorem improve (k : ℕ) (hk : 0 < k) (hu : k ≤ 36) :
    Phase498.sectionConstant (2*k+1) ≤ reduced k := by
  interval_cases k <;> norm_num [reduced, Phase498.sectionConstant]
end
end TenthDiscriminant.Phase514
