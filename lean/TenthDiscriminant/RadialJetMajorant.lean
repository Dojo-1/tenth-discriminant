import TenthDiscriminant.RadialOperator
import TenthDiscriminant.LogEnclosure

/-! Quantitative radial observations. The polynomial and its ordinary derivatives
are the production RadialOperator objects. No new Gram or divisor is introduced.
Phase118 preregistration: 7378fa5557d5ab13139295cf945e4d81ab4815c2.
The global determinant aggregation and actual-field cutoff are later obligations. -/
open Polynomial
open scoped BigOperators ComplexConjugate Classical
namespace TenthDiscriminant.RadialJetMajorant
set_option autoImplicit false
noncomputable section

/-- Every Leibniz term, including terms whose descending factorial is zero. -/
def coefficient (r s j : Nat) (h : Real) : Real :=
  ∑ k ∈ Finset.range (s+1),
    (s.choose k : Real) * (j.descFactorial k : Real) *
      ((r-s).descFactorial (j-k) : Real) * h^(s-k)

/-- Actual ordinary Z-derivative, holding W fixed before setting W=conjugate Z. -/
def jet (a : Int) (r s j : Nat) (z : Complex) : Complex :=
  ((derivative^[j]) (RadialOperator.polynomial a (conj z) r s)).eval z

private theorem sum_same_support {A : Type*} [AddCommMonoid A]
    (f : Nat → A) (n m : Nat)
    (hn : ∀ k, n < k → f k=0) (hm : ∀ k, m < k → f k=0) :
    ∑ k ∈ Finset.range (n+1), f k = ∑ k ∈ Finset.range (m+1), f k := by
  have extend (a b : Nat) (ha : ∀ k, a < k → f k=0) :
      ∑ k ∈ Finset.range (a+1), f k = ∑ k ∈ Finset.range (a+b+1), f k := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro k hk hka
    apply ha k
    have := Finset.mem_range.not.mp hka
    omega
  rw [extend n m hn, extend m n hm, Nat.add_comm m n]

private theorem choose_falling (j s k : Nat) :
    j.choose k * s.descFactorial k = s.choose k * j.descFactorial k := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
  ring

private theorem falling_ratio (r s j k : Nat) (hj : j ≤ r) (hk : k ≤ j) :
    ((r-s).descFactorial (j-k) : Real) * (j.descFactorial k : Real) ≤
      (r.descFactorial j : Real) * ((j : Real)/(r-j+1 : Nat))^k := by
  have hd : (0 : Real) < (r-j+1 : Nat) := by positivity
  have hlow : (r-j+1)^k ≤ (r-(j-k)).descFactorial k := by
    have h := Nat.pow_sub_le_descFactorial (r-(j-k)) k
    have he : r-(j-k)+1-k=r-j+1 := by omega
    simpa only [he] using h
  have ha := Nat.descFactorial_le (j-k) (Nat.sub_le r s)
  have hsplit := Nat.descFactorial_mul_descFactorial (n:=r) (m:=j) (k:=j-k)
    (Nat.sub_le j k)
  have he : j-(j-k)=k := by omega
  rw [he] at hsplit
  have hprod : (r-s).descFactorial (j-k) * (r-j+1)^k ≤ r.descFactorial j := by
    calc
      _ ≤ r.descFactorial (j-k) * (r-(j-k)).descFactorial k := Nat.mul_le_mul ha hlow
      _ = _ := by nlinarith only [hsplit]
  have hprod' : ((r-s).descFactorial (j-k) : Real) * (r-j+1 : Nat)^k ≤
      (r.descFactorial j : Real) := by exact_mod_cast hprod
  have hjpow : (j.descFactorial k : Real) ≤ (j : Real)^k := by
    exact_mod_cast Nat.descFactorial_le_pow j k
  rw [div_pow, ← mul_div_assoc]
  apply (le_div_iff₀ (pow_pos hd k)).2
  calc
    _ = (((r-s).descFactorial (j-k) : Real) * (r-j+1 : Nat)^k) *
        (j.descFactorial k : Real) := by ring
    _ ≤ (r.descFactorial j : Real) * (j : Real)^k :=
      mul_le_mul hprod' hjpow (by positivity) (by positivity)

/-- The denominator is positive because j≤r; no term is omitted. -/
theorem coefficient_bound (r s j : Nat) (h : Real) (hh : 0 ≤ h) (hj : j ≤ r) :
    coefficient r s j h ≤
      (r.descFactorial j : Real) * (h+(j : Real)/(r-j+1 : Nat))^s := by
  unfold coefficient
  calc
    _ ≤ ∑ k ∈ Finset.range (s+1), (s.choose k : Real) *
        ((r.descFactorial j : Real) * ((j : Real)/(r-j+1 : Nat))^k) * h^(s-k) := by
      apply Finset.sum_le_sum
      intro k hk
      by_cases hkj : k ≤ j
      · have hr := falling_ratio r s j k hj hkj
        have he := mul_le_mul_of_nonneg_left hr (show (0 : Real) ≤ s.choose k by positivity)
        have hf := mul_le_mul_of_nonneg_right he (pow_nonneg hh (s-k))
        convert hf using 1 <;> ring
      · rw [Nat.descFactorial_of_lt (by omega : j < k)]
        simp only [Nat.cast_zero, mul_zero, zero_mul]
        positivity
    _ = _ := by
      rw [add_comm h, add_pow, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      ring

/-- All orders, over any commutative ring; these are ordinary derivatives. -/
theorem linear_power_derivative {A : Type*} [CommRing A] (w b : A) (s j : Nat) :
    (derivative^[j]) ((X*C w-C b)^s) =
      C ((s.descFactorial j : A)*w^j) * (X*C w-C b)^(s-j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, derivative_C_mul, derivative_pow]
    simp only [derivative_sub, derivative_mul, derivative_X, derivative_C,
      one_mul, mul_zero, sub_zero]
    rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ]
    have he : s-(j+1)=s-j-1 := by omega
    rw [he]
    simp only [map_mul]
    ring

/-- Exact Leibniz expansion with every column retained, even beyond the degree. -/
theorem leibniz_jet {A : Type*} [CommRing A] (a : Int) (r s j : Nat)
    (hrs : s ≤ r) (w z : A) :
    ((derivative^[j]) (RadialOperator.polynomial a w r s)).eval z =
      ∑ k ∈ Finset.range (s+1),
        ((s.choose k * j.descFactorial k * (r-s).descFactorial (j-k) : Nat) : A) *
          z^(r-s-(j-k)) * w^k * (z*w-(a : A))^(s-k) := by
  rw [RadialOperator.polynomial, min_eq_right hrs]
  simp only [Nat.sub_self, pow_zero, mul_one]
  rw [iterate_derivative_mul]
  simp only [eval_finset_sum, eval_smul, iterate_derivative_X_pow_eq_C_mul,
    linear_power_derivative, eval_mul, eval_pow, eval_C, eval_X, eval_sub]
  have hf (k : Nat) :
      j.choose k • (((((r-s).descFactorial (j-k) : A)*z^(r-s-(j-k))) *
        (((s.descFactorial k : A)*w^k)*(z*w-(a : A))^(s-k)))) =
        ((s.choose k * j.descFactorial k * (r-s).descFactorial (j-k) : Nat) : A) *
          z^(r-s-(j-k)) * w^k * (z*w-(a : A))^(s-k) := by
    rw [nsmul_eq_mul]
    have hc : (j.choose k : A)*(s.descFactorial k : A)=
        (s.choose k : A)*(j.descFactorial k : A) := by
      simpa only [Nat.cast_mul] using
        congrArg (fun n : Nat => (n : A)) (choose_falling j s k)
    push_cast
    calc
      _ = ((j.choose k : A)*(s.descFactorial k : A))*
          ((r-s).descFactorial (j-k) : A)*z^(r-s-(j-k))*w^k*(z*w-(a : A))^(s-k) := by ring
      _ = _ := by rw [hc]
  simp_rw [hf]
  apply sum_same_support
  · intro k hk
    simp [Nat.descFactorial_of_lt hk]
  · intro k hk
    simp [Nat.choose_eq_zero_of_lt hk]

theorem opposite_jet {A : Type*} [CommRing A] (a : Int) (r s j : Nat)
    (hrs : r ≤ s) (w z : A) :
    ((derivative^[j]) (RadialOperator.polynomial a w r s)).eval z =
      (r.descFactorial j : A)*w^(s-r+j)*(z*w-(a : A))^(r-j) := by
  rw [RadialOperator.polynomial, min_eq_left hrs]
  simp only [Nat.sub_self, pow_zero, one_mul]
  rw [← map_pow, iterate_derivative_C_mul, linear_power_derivative]
  simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X]
  rw [pow_add]
  ring

theorem coefficient_one (r s j : Nat) (hrs : s ≤ r) :
    coefficient r s j 1=(r.descFactorial j : Real) := by
  have h := leibniz_jet (A:=Real) 0 r s j hrs 1 1
  have hp : RadialOperator.polynomial 0 (1 : Real) r s=X^r := by
    simp [RadialOperator.polynomial, min_eq_right hrs, ← pow_add, Nat.sub_add_cancel hrs]
  rw [hp, iterate_derivative_X_pow_eq_C_mul] at h
  simpa [coefficient, Nat.cast_mul] using h.symm

theorem coefficient_no_loss (r s j : Nat) (h : Real) (hrs : s ≤ r)
    (hh : 0 ≤ h) (h1 : h ≤ 1) : coefficient r s j h ≤ (r.descFactorial j : Real) := by
  rw [← coefficient_one r s j hrs]
  unfold coefficient
  apply Finset.sum_le_sum
  intro k hk
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh h1 (s-k)) (by positivity)

private theorem power_accounting (r s j k : Nat) (hrs : s ≤ r) (hj : j ≤ r)
    (hk : k ≤ s) (hkj : k ≤ j) (hrem : j-k ≤ r-s) (rho h : Real) :
    rho^(r-s-(j-k))*rho^k*(h*rho^2)^(s-k) = h^(s-k)*rho^(r+s-j) := by
  rw [mul_pow, ← pow_mul]
  calc
    _ = h^(s-k)*(rho^(r-s-(j-k))*rho^k*rho^(2*(s-k))) := by ring
    _ = _ := by
      rw [← pow_add, ← pow_add]
      congr 2
      omega

private theorem norm_le_coefficient (a : Int) (r s j : Nat) (hrs : s ≤ r)
    (hj : j ≤ r) (rho h : Real) (hrho : 0 ≤ rho) (hh : 0 ≤ h)
    (z : Complex) (hz : ‖z‖ ≤ rho)
    (hc : ‖z*conj z-(a : Complex)‖ ≤ h*rho^2) :
    ‖jet a r s j z‖ ≤ coefficient r s j h * rho^(r+s-j) := by
  unfold jet
  rw [leibniz_jet a r s j hrs, coefficient, Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro k hk
  have hks : k ≤ s := by have := Finset.mem_range.mp hk; omega
  by_cases hkj : k ≤ j
  · by_cases hrem : j-k ≤ r-s
    · simp only [norm_mul, norm_pow, RCLike.norm_natCast, Complex.norm_conj,
        Nat.cast_mul]
      have hp := power_accounting r s j k hrs hj hks hkj hrem rho h
      calc
        _ = ((s.choose k : Real)*(j.descFactorial k : Real)*
            ((r-s).descFactorial (j-k) : Real))*
            (‖z‖^(r-s-(j-k))*‖z‖^k*‖z*conj z-(a : Complex)‖^(s-k)) := by ring
        _ ≤ ((s.choose k : Real)*(j.descFactorial k : Real)*
            ((r-s).descFactorial (j-k) : Real))*
            (rho^(r-s-(j-k))*rho^k*(h*rho^2)^(s-k)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hza := pow_le_pow_left₀ (norm_nonneg z) hz (r-s-(j-k))
          have hzk := pow_le_pow_left₀ (norm_nonneg z) hz k
          have hqc := pow_le_pow_left₀ (norm_nonneg (z*conj z-(a : Complex))) hc (s-k)
          have hzz := mul_le_mul hza hzk (by positivity) (by positivity)
          exact mul_le_mul hzz hqc (by positivity) (by positivity)
        _ = _ := by rw [hp]; ring
    · rw [Nat.descFactorial_of_lt (by omega : r-s < j-k)]
      simp
  · rw [Nat.descFactorial_of_lt (by omega : j < k)]
    simp

/-- Integer rounding is included; radius5 already prevents an exact-half claim. -/
theorem centered_disc (rho : Nat) (hrho : 5 ≤ rho) (z : Complex) (hz : ‖z‖ ≤ rho) :
    ‖z*conj z-((rho^2/2 : Nat) : Complex)‖ ≤ (13/25 : Real)*(rho : Real)^2 := by
  have hmod := Nat.mod_lt (rho^2) (by decide : 0 < 2)
  have hdiv := Nat.mod_add_div (rho^2) 2
  have hlo : 2*(rho^2/2) ≤ rho^2 := by omega
  have hhi : rho^2 ≤ 2*(rho^2/2)+1 := by omega
  have hlo' : 2*((rho^2/2 : Nat) : Real) ≤ (rho : Real)^2 := by exact_mod_cast hlo
  have hhi' : (rho : Real)^2 ≤ 2*((rho^2/2 : Nat) : Real)+1 := by exact_mod_cast hhi
  have hrho' : (5 : Real) ≤ rho := by exact_mod_cast hrho
  have hn0 : 0 ≤ ‖z‖^2 := sq_nonneg ‖z‖
  have hn1 : ‖z‖^2 ≤ (rho : Real)^2 := by nlinarith [norm_nonneg z]
  have he : z*conj z-((rho^2/2 : Nat) : Complex) =
      ((‖z‖^2-((rho^2/2 : Nat) : Real) : Real) : Complex) := by
    rw [Complex.mul_conj']
    push_cast
    rfl
  rw [he, Complex.norm_real, Real.norm_eq_abs]
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg ((rho : Real)-5)]

private theorem center_int (rho : Nat) (hrho : 5 ≤ rho) (z : Complex) (hz : ‖z‖ ≤ rho) :
    ‖z*conj z-(((rho^2/2 : Nat) : Int) : Complex)‖ ≤ (13/25 : Real)*(rho : Real)^2 := by
  simpa using centered_disc rho hrho z hz

/-- The old uniform envelope is retained, also for r<s and at the origin. -/
theorem ordinary_jet_no_loss (rho : Nat) (hrho : 5 ≤ rho) (r s j : Nat) (hj : j ≤ r)
    (z : Complex) (hz : ‖z‖ ≤ rho) :
    ‖jet (rho^2/2 : Nat) r s j z‖ ≤ (r.descFactorial j : Real)*(rho : Real)^(r+s-j) := by
  by_cases hrs : s ≤ r
  · exact (norm_le_coefficient _ r s j hrs hj rho (13/25) (by positivity)
      (by norm_num) z hz (center_int rho hrho z hz)).trans
      (mul_le_mul_of_nonneg_right (coefficient_no_loss r s j (13/25) hrs
        (by norm_num) (by norm_num)) (by positivity))
  · have hsr : r ≤ s := by omega
    unfold jet
    rw [opposite_jet _ r s j hsr]
    simp only [norm_mul, norm_pow, RCLike.norm_natCast, Complex.norm_conj]
    have hc := center_int rho hrho z hz
    have hpow : (13/25 : Real)^(r-j) ≤ 1 := by
      simpa using pow_le_pow_left₀ (by norm_num : (0 : Real) ≤ 13/25)
        (by norm_num : (13/25 : Real) ≤ 1) (r-j)
    calc
      _ ≤ (r.descFactorial j : Real)*(rho : Real)^(s-r+j)*
          ((13/25 : Real)*(rho : Real)^2)^(r-j) := by gcongr
      _ = (r.descFactorial j : Real)*(13/25 : Real)^(r-j)*
          (rho : Real)^(r+s-j) := by
        rw [mul_pow, ← pow_mul]
        have he : s-r+j+2*(r-j)=r+s-j := by omega
        calc
          _ = (r.descFactorial j : Real)*(13/25 : Real)^(r-j)*
              ((rho : Real)^(s-r+j)*(rho : Real)^(2*(r-j))) := by ring
          _ = _ := by rw [← pow_add, he]
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left hpow
          (show (0 : Real) ≤ r.descFactorial j by positivity)
        have h' := mul_le_mul_of_nonneg_right h
          (show (0 : Real) ≤ (rho : Real)^(r+s-j) by positivity)
        simpa only [mul_one] using h'

/-- High derivatives vanish for the actual polynomial, without any radius guard. -/
theorem high_jet_zero (a : Int) (r s j : Nat) (hj : r < j) (z : Complex) :
    jet a r s j z=0 := by
  unfold jet
  rw [RadialOperator.polynomial_expansion]
  simp only [iterate_derivative_sum, iterate_derivative_smul, eval_finset_sum, eval_smul]
  apply Finset.sum_eq_zero
  intro t ht
  have hd : r-t < j := by omega
  have he : (X^(r-t)*C (conj z)^(s-t) : Complex[X]) =
      C ((conj z)^(s-t))*X^(r-t) := by simp [mul_comm]
  rw [he, iterate_derivative_C_mul, iterate_derivative_X_pow_eq_C_mul,
    Nat.descFactorial_of_lt hd]
  simp

/-- All derivative columns in the eligible rows obtain the same radial saving. -/
theorem ordinary_jet_gain (rho : Nat) (hrho : 5 ≤ rho) (S r s j : Nat)
    (hS : 1 ≤ S) (hs : s < S) (hj : j < S) (hr : 9*S ≤ r)
    (z : Complex) (hz : ‖z‖ ≤ rho) :
    ‖jet (rho^2/2 : Nat) r s j z‖ ≤
      (13/20 : Real)^s*(r.descFactorial j : Real)*(rho : Real)^(r+s-j) := by
  have hrs : s ≤ r := by omega
  have hjr : j ≤ r := by omega
  have hd : (0 : Real) < (r-j+1 : Nat) := by positivity
  have hratio : (j : Real)/(r-j+1 : Nat) ≤ 1/8 := by
    apply (div_le_iff₀ hd).2
    have h : 8*j ≤ r-j+1 := by omega
    have h' : (8 : Real)*j ≤ (r-j+1 : Nat) := by exact_mod_cast h
    nlinarith
  have hbase : (13/25 : Real)+(j : Real)/(r-j+1 : Nat) ≤ 13/20 := by linarith
  have hp : ((13/25 : Real)+(j : Real)/(r-j+1 : Nat))^s ≤ (13/20 : Real)^s :=
    pow_le_pow_left₀ (by positivity) hbase s
  calc
    _ ≤ coefficient r s j (13/25)*(rho : Real)^(r+s-j) :=
      norm_le_coefficient _ r s j hrs hjr rho (13/25) (by positivity) (by norm_num)
        z hz (center_int rho hrho z hz)
    _ ≤ ((r.descFactorial j : Real)*
        ((13/25 : Real)+(j : Real)/(r-j+1 : Nat))^s)*(rho : Real)^(r+s-j) :=
      mul_le_mul_of_nonneg_right (coefficient_bound r s j (13/25) (by norm_num) hjr)
        (by positivity)
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hp (show (0 : Real) ≤ r.descFactorial j by positivity))
        (show (0 : Real) ≤ (rho : Real)^(r+s-j) by positivity)
      convert h using 1 <;> ring

theorem logarithm_gain : (43/100 : Real) ≤ Real.log (20/13 : Real) := by
  have hc : checkPositiveLogBounds 2 (20/13) 0 (43/100) (44/100)=true := by
    norm_num [checkPositiveLogBounds, binaryLogLowerRat, binaryLogUpperRat,
      oddLogPrefixRat, oddLogRemainderRat, Finset.sum_range_succ]
  have h := (checkPositiveLogBounds_sound 2 (20/13) 0 (43/100) (44/100) hc).1
  push_cast at h
  exact h

/-- Exact rectangular row savings, before division by the positive scale R²S. -/
theorem scale_gain (R S : Nat) (hS : 100 ≤ S) (hlo : 25*S ≤ R) (hhi : R ≤ 26*S) :
    (R^2*S : Nat)/ (100 : Real) ≤
      (R-9*S : Nat)*(S : Real)*(S-1 : Nat)*Real.log (20/13 : Real) := by
  have hS' : (100 : Real) ≤ S := by exact_mod_cast hS
  have hlo' : (25 : Real)*S ≤ R := by exact_mod_cast hlo
  have hhi' : (R : Real) ≤ 26*S := by exact_mod_cast hhi
  have h9 : 9*S ≤ R := by omega
  have h1 : 1 ≤ S := by omega
  rw [Nat.cast_sub h9, Nat.cast_sub h1]
  push_cast
  have hR0 : (0 : Real) ≤ (R : Real)-9*S := by nlinarith
  have hSm1 : (0 : Real) ≤ (S : Real)-1 := by linarith
  have hpart : (16*(S : Real))*(S : Real)*(99/100*(S : Real)) ≤
      ((R : Real)-9*S)*S*((S : Real)-1) := by
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_right (by nlinarith : 16*(S : Real) ≤ (R : Real)-9*S)
        (by positivity)
    · nlinarith
    · positivity
    · positivity
  have hprod := mul_le_mul hpart logarithm_gain (by norm_num : (0 : Real) ≤ 43/100)
    (by positivity : 0 ≤ ((R : Real)-9*S)*S*((S : Real)-1))
  have hR2 : (R : Real)^2 ≤ 676*(S : Real)^2 := by
    have h := mul_le_mul hhi' hhi' (show (0 : Real) ≤ R by positivity)
      (show (0 : Real) ≤ 26*(S : Real) by positivity)
    nlinarith only [h]
  have hup := mul_le_mul_of_nonneg_right hR2 (show (0 : Real) ≤ S by positivity)
  nlinarith [pow_nonneg (show (0 : Real) ≤ S by positivity) 3]

theorem endpoint_separation (u : Real) (hu : 245813/10000 ≤ u) :
    (4/5*u-823/1000)+1862561/10000000000 ≤ 999997/1000000*u-5739/1000 := by
  linarith

theorem coefficient_controls : coefficient 1 1 1 (13/25)=1 ∧
    ¬(coefficient 1 1 1 (13/25) ≤ (13/25 : Real)) := by
  norm_num [coefficient, Finset.sum_range_succ, Nat.descFactorial]

theorem zero_s_control (r j : Nat) : coefficient r 0 j (13/25)=(r.descFactorial j : Real) := by
  simp [coefficient]

theorem ordinary_controls :
    (RadialOperator.polynomial 3 (1 : Int) 1 1).eval 0 = -3 ∧
    ((derivative^[1]) (RadialOperator.polynomial 3 (1 : Int) 1 1)).eval 1=1 ∧
    ((derivative^[2]) (RadialOperator.polynomial 3 (1 : Int) 2 1)).eval 1=2 := by
  norm_num [RadialOperator.polynomial, Function.iterate_succ_apply, derivative_sub,
    derivative_mul, derivative_pow, eval_mul, eval_sub]

theorem rounding_control : (5^2/2 : Nat)=12 ∧
    ((5^2 : Nat)-(5^2/2 : Nat) : Real)/25=13/25 ∧ (1/2 : Real)<13/25 := by norm_num

theorem single_column_control (R : Nat) :
    (R-9*1 : Nat)*(1 : Real)*(1-1 : Nat)*Real.log (20/13 : Real)=0 := by norm_num

theorem negative_endpoint_control :
    ¬(4/5*(2458/100 : Real)-823/1000 < 999997/1000000*(2458/100)-5739/1000) := by
  norm_num


/-! Phase132: additional sharper lemmas. All preceding declarations remain
    byte-for-byte untouched; the source still acts on the same original jets. -/

/-- Exact integer center, including odd rho: the maximum deviation from
    floor(rho²/2) is at most (rho²+1)/2, hence 101/200 at rho>=10. -/
theorem centered_disc_sharp (rho : Nat) (hrho : 10 ≤ rho)
    (z : Complex) (hz : ‖z‖ ≤ rho) :
    ‖z*conj z-((rho^2/2 : Nat) : Complex)‖ ≤
      (101/200 : Real)*(rho : Real)^2 := by
  have hmod := Nat.mod_lt (rho^2) (by decide : 0 < 2)
  have hdiv := Nat.mod_add_div (rho^2) 2
  have hlo : 2*(rho^2/2) ≤ rho^2 := by omega
  have hhi : rho^2 ≤ 2*(rho^2/2)+1 := by omega
  have hlo' : 2*((rho^2/2 : Nat) : Real) ≤ (rho : Real)^2 := by exact_mod_cast hlo
  have hhi' : (rho : Real)^2 ≤ 2*((rho^2/2 : Nat) : Real)+1 := by exact_mod_cast hhi
  have hrho' : (10 : Real) ≤ rho := by exact_mod_cast hrho
  have hn0 : 0 ≤ ‖z‖^2 := sq_nonneg ‖z‖
  have hn1 : ‖z‖^2 ≤ (rho : Real)^2 := by nlinarith [norm_nonneg z]
  have hr2 : (100 : Real) ≤ (rho : Real)^2 := by
    nlinarith [sq_nonneg ((rho : Real)-10)]
  have he : z*conj z-((rho^2/2 : Nat) : Complex) =
      ((‖z‖^2-((rho^2/2 : Nat) : Real) : Real) : Complex) := by
    rw [Complex.mul_conj']
    push_cast
    rfl
  rw [he, Complex.norm_real, Real.norm_eq_abs]
  apply abs_le.mpr
  constructor <;> nlinarith

private theorem center_int_sharp (rho : Nat) (hrho : 10 ≤ rho)
    (z : Complex) (hz : ‖z‖ ≤ rho) :
    ‖z*conj z-(((rho^2/2 : Nat) : Int) : Complex)‖ ≤
      (101/200 : Real)*(rho : Real)^2 := by
  simpa using centered_disc_sharp rho hrho z hz

/-- Sharper gain for every ordinary derivative column of the old
    production radial frame. No new rows, points, or Gram are introduced. -/
theorem ordinary_jet_gain_sharp (rho : Nat) (hrho : 10 ≤ rho)
    (S r s j : Nat) (hS : 1 ≤ S) (hs : s < S) (hj : j < S)
    (hr : 9*S ≤ r) (z : Complex) (hz : ‖z‖ ≤ rho) :
    ‖jet (rho^2/2 : Nat) r s j z‖ ≤
      (63/100 : Real)^s*(r.descFactorial j : Real)*(rho : Real)^(r+s-j) := by
  have hrs : s ≤ r := by omega
  have hjr : j ≤ r := by omega
  have hd : (0 : Real) < (r-j+1 : Nat) := by positivity
  have hratio : (j : Real)/(r-j+1 : Nat) ≤ 1/8 := by
    apply (div_le_iff₀ hd).2
    have h : 8*j ≤ r-j+1 := by omega
    have h' : (8 : Real)*j ≤ (r-j+1 : Nat) := by exact_mod_cast h
    nlinarith
  have hbase : (101/200 : Real)+(j : Real)/(r-j+1 : Nat) ≤ 63/100 := by
    linarith
  have hp : ((101/200 : Real)+(j : Real)/(r-j+1 : Nat))^s ≤
      (63/100 : Real)^s :=
    pow_le_pow_left₀ (by positivity) hbase s
  calc
    _ ≤ coefficient r s j (101/200)*(rho : Real)^(r+s-j) :=
      norm_le_coefficient _ r s j hrs hjr rho (101/200)
        (by positivity) (by norm_num)
        z hz (center_int_sharp rho hrho z hz)
    _ ≤ ((r.descFactorial j : Real)*
        ((101/200 : Real)+(j : Real)/(r-j+1 : Nat))^s)*(rho : Real)^(r+s-j) :=
      mul_le_mul_of_nonneg_right
        (coefficient_bound r s j (101/200) (by norm_num) hjr) (by positivity)
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hp
          (show (0 : Real) ≤ r.descFactorial j by positivity))
        (show (0 : Real) ≤ (rho : Real)^(r+s-j) by positivity)
      convert h using 1 <;> ring

/-- The existing numerical-log verifier proves this rational lower bracket,
    independently of any floating-point approximation. -/
theorem logarithm_gain_sharp :
    (9/20 : Real) ≤ Real.log (100/63 : Real) := by
  have hc : checkPositiveLogBounds 4 (100/63) 0 (9/20) (47/100)=true := by
    norm_num [checkPositiveLogBounds,binaryLogLowerRat,binaryLogUpperRat,
      oddLogPrefixRat,oddLogRemainderRat,Finset.sum_range_succ]
  have h := (checkPositiveLogBounds_sound 4 (100/63) 0 (9/20) (47/100) hc).1
  push_cast at h
  exact h

/-- At the real outer boundary z=11, odd-radius integer rounding produces
    121-floor(121/2)=61>121/2; the origin is NOT the counterexample.
    This exact real check accompanies centered_disc_sharp's complex claim. -/
theorem sharp_rounding_negative_control :
    ¬ (((11^2 : Nat) : Real)-((11^2/2 : Nat) : Real) ≤
      (1/2 : Real)*11^2) := by
  norm_num


/-- Conservative new normalized saving. The factor 1/40 comes from
    the complete interval 25S<=R<=26S, not one chosen aspect ratio. -/
theorem scale_gain_sharp (R S : Nat)
    (hS : 100 ≤ S) (hlo : 25*S ≤ R) (hhi : R ≤ 26*S) :
    (11/1000 : Real)*(R^2*S : Nat) ≤
      (R-9*S : Nat)*(S : Real)*(S-1 : Nat)*
        Real.log (100/63 : Real) := by
  have hS' : (100 : Real) ≤ S := by exact_mod_cast hS
  have hlo' : (25 : Real)*S ≤ R := by exact_mod_cast hlo
  have hhi' : (R : Real) ≤ 26*S := by exact_mod_cast hhi
  have h9 : 9*S ≤ R := by omega
  have h1 : 1 ≤ S := by omega
  rw [Nat.cast_sub h9, Nat.cast_sub h1]
  push_cast
  have htr : (0 : Real) ≤ (R : Real)-9*S := by linarith
  have hSm1 : (0 : Real) ≤ (S : Real)-1 := by linarith
  have hS0 : (0 : Real) ≤ S := by positivity
  have hS99 : (99/100 : Real)*S ≤ (S : Real)-1 := by linarith
  have hquad : (R : Real)^2 ≤ 40*((R : Real)-9*S)*S := by
    let t : Real := (R : Real)-25*S
    have ht0 : (0 : Real) ≤ t := by dsimp [t]; linarith
    have ht1 : t ≤ S := by dsimp [t]; linarith
    have hts : (S : Real)*t ≤ (S : Real)^2 := by
      nlinarith [mul_nonneg hS0 (show (0 : Real) ≤ S-t by linarith)]
    have ht2 : t^2 ≤ (S : Real)^2 := by
      nlinarith [mul_nonneg (show (0 : Real) ≤ S-t by linarith)
        (show (0 : Real) ≤ S+t by linarith)]
    dsimp [t] at hts ht2
    nlinarith only [hts, ht2]
  have hsc : (R : Real)^2*S ≤ 40*((R : Real)-9*S)*S^2 := by
    have h := mul_le_mul_of_nonneg_right hquad hS0
    nlinarith only [h]
  calc
    (11/1000 : Real)*((R : Real)^2*S) ≤
        ((R : Real)^2*S)*(891/80000 : Real) := by
          have h : (11/1000 : Real) ≤ 891/80000 := by norm_num
          nlinarith [mul_nonneg (show (0 : Real) ≤ (R : Real)^2*S by positivity)
            (show (0 : Real) ≤ (891/80000 : Real)-(11/1000) by norm_num)]
    _ ≤ (40*((R : Real)-9*S)*S^2)*(891/80000 : Real) := by
      exact mul_le_mul_of_nonneg_right hsc (by norm_num)
    _ = ((R : Real)-9*S)*S*((99/100 : Real)*S)*(9/20 : Real) := by ring
    _ ≤ ((R : Real)-9*S)*S*((S : Real)-1)*(9/20 : Real) := by
      gcongr
    _ ≤ ((R : Real)-9*S)*S*((S : Real)-1)*Real.log (100/63 : Real) := by
      exact mul_le_mul_of_nonneg_left logarithm_gain_sharp
        (by positivity)


/-! Phase434: expose a stronger, explicitly rounded center and a general
row-ratio bound using the very same ordinary derivative norm proof. -/
theorem centered_disc_tight_434 (rho : Nat) (hrho : 1000 ≤ rho)
    (z : Complex) (hz : ‖z‖ ≤ rho) :
    ‖z*conj z-((rho^2/2 : Nat) : Complex)‖ ≤
      (500001/1000000 : Real)*(rho : Real)^2 := by
  have hmod := Nat.mod_lt (rho^2) (by decide : 0 < 2)
  have hdiv := Nat.mod_add_div (rho^2) 2
  have hlo : 2*(rho^2/2) ≤ rho^2 := by omega
  have hhi : rho^2 ≤ 2*(rho^2/2)+1 := by omega
  have hlo' : 2*((rho^2/2 : Nat) : Real) ≤ (rho : Real)^2 := by exact_mod_cast hlo
  have hhi' : (rho : Real)^2 ≤ 2*((rho^2/2 : Nat) : Real)+1 := by exact_mod_cast hhi
  have hrho' : (1000 : Real) ≤ rho := by exact_mod_cast hrho
  have hn0 : 0 ≤ ‖z‖^2 := sq_nonneg ‖z‖
  have hn1 : ‖z‖^2 ≤ (rho : Real)^2 := by nlinarith [norm_nonneg z]
  have hr2 : (1000000 : Real) ≤ (rho : Real)^2 := by
    nlinarith [sq_nonneg ((rho : Real)-1000)]
  have he : z*conj z-((rho^2/2 : Nat) : Complex) =
      ((‖z‖^2-((rho^2/2 : Nat) : Real) : Real) : Complex) := by
    rw [Complex.mul_conj']
    push_cast
    rfl
  rw [he, Complex.norm_real, Real.norm_eq_abs]
  apply abs_le.mpr
  constructor <;> nlinarith


/-- Uniform coefficient majorant on an arbitrary permitted radial band.
The old jet, polynomial, and center are unchanged. -/
theorem ordinary_jet_gain_of_ratio_434 (rho r s j : Nat)
    (hrho : 1000 ≤ rho) (hrs : s ≤ r) (hjr : j ≤ r) (b : Real)
    (hb : (500001/1000000 : Real)+(j : Real)/(r-j+1 : Nat) ≤ b)
    (z : Complex) (hz : ‖z‖ ≤ rho) :
    ‖jet (rho^2/2 : Nat) r s j z‖ ≤
      b^s*(r.descFactorial j : Real)*(rho : Real)^(r+s-j) := by
  have hc : ‖z*conj z-(((rho^2/2 : Nat) : Int) : Complex)‖ ≤
      (500001/1000000 : Real)*(rho : Real)^2 := by
    simpa using centered_disc_tight_434 rho hrho z hz
  have hp : ((500001/1000000 : Real)+(j : Real)/(r-j+1 : Nat))^s ≤ b^s :=
    pow_le_pow_left₀ (by positivity) hb s
  calc
    _ ≤ coefficient r s j (500001/1000000)*(rho : Real)^(r+s-j) :=
      norm_le_coefficient _ r s j hrs hjr rho (500001/1000000)
        (by positivity) (by norm_num) z hz hc
    _ ≤ ((r.descFactorial j : Real)*
        ((500001/1000000 : Real)+(j : Real)/(r-j+1 : Nat))^s)*(rho : Real)^(r+s-j) :=
      mul_le_mul_of_nonneg_right
        (coefficient_bound r s j (500001/1000000) (by norm_num) hjr) (by positivity)
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hp
          (show (0 : Real) ≤ r.descFactorial j by positivity))
        (show (0 : Real) ≤ (rho : Real)^(r+s-j) by positivity)
      convert h using 1 <;> ring

/-! Phase442: the positive finite-sampling expansion is an identity of
the original coefficient, not a new polynomial observation. -/
namespace Phase442

private theorem shifted_eval (r s j : Nat) (h : Real) :
    ((derivative^[j]) ((X : Real[X])^(r-s)*(X-C (1-h))^s)).eval 1 =
      coefficient r s j h := by
  have hp : (X-C (1-h) : Real[X]) = X*C (1 : Real)-C (1-h) := by simp
  have ht (k : Nat) :
      (j.choose k •
        ((derivative^[j-k]) ((X : Real[X])^(r-s)) *
         (derivative^[k]) ((X-C (1-h))^s))).eval 1 =
      (s.choose k : Real)*(j.descFactorial k : Real)*
        ((r-s).descFactorial (j-k) : Real)*h^(s-k) := by
    rw [eval_smul,eval_mul,iterate_derivative_X_pow_eq_C_mul,hp,linear_power_derivative]
    simp only [eval_mul,eval_C,eval_pow,eval_X,eval_sub,one_pow,mul_one,one_mul,
      nsmul_eq_mul,sub_sub_cancel]
    have hc : (j.choose k : Real)*(s.descFactorial k : Real)=
        (s.choose k : Real)*(j.descFactorial k : Real) := by
      simpa only [Nat.cast_mul] using
        congrArg (fun n : Nat => (n : Real)) (choose_falling j s k)
    calc
      _ = ((j.choose k : Real)*(s.descFactorial k : Real))*
          ((r-s).descFactorial (j-k) : Real)*h^(s-k) := by ring
      _ = _ := by rw [hc]
  rw [iterate_derivative_mul,eval_finset_sum]
  simp_rw [ht]
  unfold coefficient
  apply sum_same_support
  · intro k hk
    simp [Nat.descFactorial_of_lt hk]
  · intro k hk
    simp [Nat.choose_eq_zero_of_lt hk]

/-- Expand the shifted product with nonnegative coefficients when
0<=h<=1. This polynomial identity itself does not need those signs. -/
private theorem shifted_decomposition (r s : Nat) (h : Real) (hrs : s ≤ r) :
    (X : Real[X])^(r-s)*(X-C (1-h))^s =
      ∑ k ∈ Finset.range (s+1),
        C ((s.choose k : Real)*h^(s-k)*(1-h)^k)*
          ((X : Real[X])^(r-k)*(X-C 1)^k) := by
  have hsum : C (1-h)+C h = (1 : Real[X]) := by
    rw [← map_add]
    simp
  have he : (X-C (1-h) : Real[X]) = C (1-h)*(X-C 1)+C h*X := by
    rw [mul_sub,map_one,mul_one,sub_add_eq_add_sub,← add_mul,hsum,one_mul]
  rw [he,add_pow,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hks : k ≤ s := by have := Finset.mem_range.mp hk; omega
  have h₁ : (C (1-h)*(X-C 1) : Real[X])^k =
      C ((1-h)^k)*(X-C 1)^k := by rw [mul_pow,map_pow]
  have h₂ : (C h*X : Real[X])^(s-k) =
      C (h^(s-k))*X^(s-k) := by rw [mul_pow,map_pow]
  have hcast : (s.choose k : Real[X]) = C (s.choose k : Real) := by simp
  have hc : C ((s.choose k : Real)*h^(s-k)*(1-h)^k) =
      C (s.choose k : Real)*C (h^(s-k))*C ((1-h)^k) := by simp
  have hpow : (X : Real[X])^(r-s)*X^(s-k)=X^(r-k) := by
    rw [← pow_add]
    congr 1 <;> omega
  rw [h₁,h₂,hcast,hc]
  calc
    _ = C (s.choose k : Real)*C (h^(s-k))*C ((1-h)^k)*
        ((X : Real[X])^(r-s)*X^(s-k))*(X-C 1)^k := by ring
    _ = _ := by rw [hpow]; ring

private theorem coefficient_at_zero (r k j : Nat) :
    coefficient r k j 0 =
      (j.descFactorial k : Real)*((r-k).descFactorial (j-k) : Real) := by
  unfold coefficient
  rw [Finset.sum_eq_single k]
  · simp
  · intro b hb hne
    have hlt : b < k := by have := Finset.mem_range.mp hb; omega
    rw [zero_pow (by omega : k-b ≠ 0)] <;> ring
  · simp

/-- Exact expansion of the existing ordinary Leibniz coefficient. -/
theorem coefficient_positive_expansion (r s j : Nat) (h : Real) (hrs : s ≤ r) :
    coefficient r s j h =
      ∑ k ∈ Finset.range (s+1),
        (s.choose k : Real)*h^(s-k)*(1-h)^k*
          (j.descFactorial k : Real)*((r-k).descFactorial (j-k) : Real) := by
  rw [← shifted_eval r s j h,shifted_decomposition r s h hrs,
    iterate_derivative_sum,eval_finset_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [iterate_derivative_C_mul,eval_mul,eval_C]
  have he : ((derivative^[j]) ((X : Real[X])^(r-k)*(X-C 1)^k)).eval 1 =
      coefficient r k j 0 := by
    simpa only [sub_zero] using shifted_eval r k j 0
  rw [he,coefficient_at_zero]
  ring

/-- The probability of retaining k specified elements in sampling
without replacement is bounded by the with-replacement product.
Cross multiply first, so the lemma also handles zero factors. -/
theorem desc_ratio_cross (r j k : Nat) (hj : j ≤ r) :
    (j.descFactorial k : Real)*(r : Real)^k ≤
      (r.descFactorial k : Real)*(j : Real)^k := by
  have hjr : (j : Real) ≤ r := by exact_mod_cast hj
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk : k+1 ≤ j
    · have hstep : ((j-k : Nat) : Real)*(r : Real) ≤
          ((r-k : Nat) : Real)*(j : Real) := by
        rw [Nat.cast_sub (show k ≤ j by omega),Nat.cast_sub (show k ≤ r by omega)]
        nlinarith only [mul_nonneg (show (0 : Real) ≤ k by positivity)
          (sub_nonneg.mpr hjr)]
      simp only [Nat.descFactorial_succ,Nat.cast_mul,pow_succ]
      calc
        _ = ((j.descFactorial k : Real)*(r : Real)^k)*
            (((j-k : Nat) : Real)*(r : Real)) := by ring
        _ ≤ ((r.descFactorial k : Real)*(j : Real)^k)*
            (((r-k : Nat) : Real)*(j : Real)) :=
          mul_le_mul ih hstep (by positivity) (by positivity)
        _ = _ := by ring
    · rw [Nat.descFactorial_of_lt (show j < k+1 by omega),Nat.cast_zero,zero_mul]
      positivity

private theorem normalized_term_le (r j k : Nat) (hr : 0 < r) (hj : j ≤ r) :
    (j.descFactorial k : Real)*((r-k).descFactorial (j-k) : Real) ≤
      (r.descFactorial j : Real)*((j : Real)/(r : Real))^k := by
  have hrR : (0 : Real) < r := by exact_mod_cast hr
  by_cases hk : k ≤ j
  · have hs : ((r-k).descFactorial (j-k) : Real)*(r.descFactorial k : Real) =
        (r.descFactorial j : Real) := by
      exact_mod_cast (Nat.descFactorial_mul_descFactorial (n:=r) (m:=j) (k:=k) hk)
    rw [div_pow,← mul_div_assoc]
    apply (le_div_iff₀ (pow_pos hrR k)).2
    calc
      _ = ((r-k).descFactorial (j-k) : Real)*
          ((j.descFactorial k : Real)*(r : Real)^k) := by ring
      _ ≤ ((r-k).descFactorial (j-k) : Real)*
          ((r.descFactorial k : Real)*(j : Real)^k) :=
        mul_le_mul_of_nonneg_left (desc_ratio_cross r j k hj) (by positivity)
      _ = _ := by rw [← mul_assoc,hs]
  · rw [Nat.descFactorial_of_lt (show j < k by omega),Nat.cast_zero,zero_mul]
    positivity

/-- Sharper uniform coefficient on the original polynomial.
No independence assumption and no change of derivative convention. -/
theorem coefficient_sharp (r s j : Nat) (h : Real) (hr : 0 < r)
    (hrs : s ≤ r) (hj : j ≤ r) (hh : 0 ≤ h) (hh1 : h ≤ 1) :
    coefficient r s j h ≤
      (r.descFactorial j : Real)*(h+(1-h)*((j : Real)/(r : Real)))^s := by
  rw [coefficient_positive_expansion r s j h hrs]
  calc
    _ ≤ ∑ k ∈ Finset.range (s+1),
        (s.choose k : Real)*h^(s-k)*(1-h)^k*
          ((r.descFactorial j : Real)*((j : Real)/(r : Real))^k) := by
      apply Finset.sum_le_sum
      intro k _
      have hweight : 0 ≤ (s.choose k : Real)*h^(s-k)*(1-h)^k :=
        mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hh _))
          (pow_nonneg (sub_nonneg.mpr hh1) _)
      have hm := mul_le_mul_of_nonneg_left (normalized_term_le r j k hr hj) hweight
      convert hm using 1 <;> ring
    _ = _ := by
      rw [add_comm h,add_pow,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [mul_pow]
      ring

/-- Transport the new coefficient estimate through the already
checked actual ordinary-jet norm inequality and rounded center. -/
theorem ordinary_jet_gain (rho r s j : Nat) (hrho : 1000 ≤ rho)
    (hr : 0 < r) (hrs : s ≤ r) (hjr : j ≤ r) (b : Real)
    (hb : (500001/1000000 : Real)+(1-500001/1000000)*((j : Real)/(r : Real)) ≤ b)
    (z : Complex) (hz : ‖z‖ ≤ rho) :
    ‖jet (rho^2/2 : Nat) r s j z‖ ≤
      b^s*(r.descFactorial j : Real)*(rho : Real)^(r+s-j) := by
  have hc : ‖z*conj z-(((rho^2/2 : Nat) : Int) : Complex)‖ ≤
      (500001/1000000 : Real)*(rho : Real)^2 := by
    simpa using centered_disc_tight_434 rho hrho z hz
  have hp : ((500001/1000000 : Real)+(1-500001/1000000)*
      ((j : Real)/(r : Real)))^s ≤ b^s :=
    pow_le_pow_left₀ (add_nonneg (by norm_num) (mul_nonneg (by norm_num) (by positivity))) hb s
  calc
    _ ≤ coefficient r s j (500001/1000000)*(rho : Real)^(r+s-j) :=
      norm_le_coefficient _ r s j hrs hjr rho (500001/1000000)
        (by positivity) (by norm_num) z hz hc
    _ ≤ ((r.descFactorial j : Real)*
        ((500001/1000000 : Real)+(1-500001/1000000)*
          ((j : Real)/(r : Real)))^s)*(rho : Real)^(r+s-j) :=
      mul_le_mul_of_nonneg_right
        (coefficient_sharp r s j (500001/1000000) hr hrs hjr (by norm_num) (by norm_num))
        (by positivity)
    _ ≤ _ := by
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hp
          (show (0 : Real) ≤ r.descFactorial j by positivity))
        (show (0 : Real) ≤ (rho : Real)^(r+s-j) by positivity)
      convert hm using 1 <;> ring

/-- Hostile boundary control: all derivatives can hit the marked
radial factor, so a uniform multiplier h^s would be false. -/
theorem missing_derivative_loss_control :
    ¬ coefficient 1 1 1 (1/2 : Real) ≤ ((1 : Nat).descFactorial 1 : Real)*(1/2 : Real)^1 := by
  norm_num [coefficient,Finset.sum_range_succ,Nat.descFactorial,Nat.choose]

end Phase442

end
end TenthDiscriminant.RadialJetMajorant
