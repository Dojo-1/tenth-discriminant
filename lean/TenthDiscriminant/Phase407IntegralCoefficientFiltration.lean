import TenthDiscriminant.Phase228CombinedBasis
import TenthDiscriminant.BinaryNullBidirectionalTraceGram
import TenthDiscriminant.FactorialPrimeMass
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Nat.Choose.Dvd

/-!
Phase407: integral coefficient filtration for actual ordinary jets.
No division in the coefficient ring, no Hasse replacement of observations.
The five-floor truncation is exactly the weight used by Phase406.
Candidate Lean source, exact-head compilation required.
-/
namespace TenthDiscriminant.Phase407
open Polynomial
open scoped BigOperators
open TenthDiscriminant.Phase228
set_option autoImplicit false

section Filter
variable {A : Type*} [CommRing A]

/-- Every coefficient of degree j loses at most floor(j/p) units of
the row budget. The definition uses Nat truncated subtraction. -/
def CoeffBudget (p k : Nat) (P : A[X]) : Prop :=
  ∀ j : Nat, (p : A)^(k-j/p) ∣ P.coeff j

theorem budget_zero (p : Nat) (P : A[X]) : CoeffBudget p 0 P := by
  intro j
  simp

theorem floor_add_le (p i j : Nat) (hp : 0 < p) :
    i/p+j/p ≤ (i+j)/p := by
  apply (Nat.le_div_iff_mul_le hp).2
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.div_mul_le_self i p) (Nat.div_mul_le_self j p)

theorem budget_mul {p k l : Nat} {P Q : A[X]}
    (hp : 0 < p) (hP : CoeffBudget p k P)
    (hQ : CoeffBudget p l Q) : CoeffBudget p (k+l) (P*Q) := by
  intro j
  rw [Polynomial.coeff_mul]
  apply Finset.dvd_sum
  intro uv huv
  have he := Finset.mem_antidiagonal.mp huv
  have hdiv := floor_add_le p uv.1 uv.2 hp
  rw [he] at hdiv
  have hpow : k+l-j/p ≤ (k-uv.1/p)+(l-uv.2/p) := by omega
  obtain ⟨x,hx⟩ := hP uv.1
  obtain ⟨y,hy⟩ := hQ uv.2
  apply dvd_trans (pow_dvd_pow (p : A) hpow)
  refine ⟨x*y,?_⟩
  rw [hx,hy,pow_add]
  ring

theorem budget_pow_one {p : Nat} {P : A[X]}
    (hp : 0 < p) (h : CoeffBudget p 1 P) (k : Nat) :
    CoeffBudget p k (P^k) := by
  induction k with
  | zero => simpa only [pow_zero] using budget_zero p (1 : A[X])
  | succ k ih =>
    rw [pow_succ]
    exact budget_mul hp ih h

theorem budget_constant {p : Nat} {a : A} (h : (p : A) ∣ a) :
    CoeffBudget p 1 (C a) := by
  intro j
  by_cases hj : j = 0
  · subst j
    simpa using h
  · rw [Polynomial.coeff_C_ne_zero hj]
    exact dvd_zero _

/-- Shifted Frobenius defect: the constant term is the actual sample
congruence, the middle coefficients are divisible by p, and at degree
p the filtration has exhausted its one unit of budget. -/
theorem budget_odd_shift (p : Nat) (hp : p.Prime) (z w : A)
    (hz : (p : A) ∣ z^p-w) :
    CoeffBudget p 1 (taylor z (X^p-C w)) := by
  intro j
  by_cases hj : p ≤ j
  · have hdiv : 1 ≤ j/p := (Nat.le_div_iff_mul_le hp.pos).2 (by simpa using hj)
    simp [show 1-j/p = 0 by omega]
  · have hlt : j < p := by omega
    have hdiv : j/p = 0 := Nat.div_eq_of_lt hlt
    rw [hdiv, Nat.sub_zero, pow_one]
    by_cases hj0 : j = 0
    · subst j
      rw [taylor_coeff_zero]
      simpa using hz
    · have hcoeff : (taylor z (X^p-C w)).coeff j =
          z^(p-j)*(p.choose j : A) := by
        change ((taylorAlgHom z) (X^p-C w)).coeff j = _
        rw [map_sub,map_pow]
        change (((taylor z X)^p)-taylor z (C w)).coeff j = _
        rw [taylor_X,taylor_C,coeff_sub,coeff_X_add_C_pow,
          coeff_C_ne_zero hj0,sub_zero]
      obtain ⟨u,hu⟩ := hp.dvd_choose_self hj0 hlt
      rw [hcoeff,hu,Nat.cast_mul]
      exact ⟨z^(p-j)*(u : A),by ring⟩

/-- The actual binary null polynomial: only degrees zero and one
must be even. In particular no claim of even Hasse coefficient at
degree two is made. -/
theorem budget_binary_shift (z : A) (hz : (2 : A) ∣ z^4-z^2) :
    CoeffBudget 2 1 (taylor z (X^4-X^2)) := by
  intro j
  by_cases hj : 2 ≤ j
  · have hdiv : 1 ≤ j/2 := by omega
    simp [show 1-j/2 = 0 by omega]
  · have hh : j=0 ∨ j=1 := by omega
    rcases hh with h|h
    · subst j
      rw [show (1 : Nat)-0/2=1 by decide, pow_one, taylor_coeff_zero]
      simpa using hz
    · subst j
      have hcoeff : (taylor z (X^4-X^2)).coeff 1 = 4*z^3-2*z := by
        change ((taylorAlgHom z) (X^4-X^2)).coeff 1 = _
        rw [map_sub,map_pow,map_pow]
        change (((taylor z X)^4)-((taylor z X)^2)).coeff 1 = _
        rw [taylor_X,coeff_sub,coeff_X_add_C_pow,coeff_X_add_C_pow]
        norm_num <;> ring
      rw [show (1 : Nat)-1/2=1 by decide, pow_one, hcoeff]
      simpa only [Nat.cast_ofNat] using
        (show (2 : A) ∣ 4*z^3-2*z from ⟨2*z^3-z,by ring⟩)

end Filter

/-- Exact, deliberately truncated, Phase406 derivative weight. -/
def fiveWeight (p j : Nat) : Nat :=
  ∑ e ∈ Finset.Ico 2 7, j/p^e

theorem factorial_fiveWeight_dvd (p j : Nat) [Fact p.Prime] :
    p^(j/p+fiveWeight p j) ∣ j.factorial := by
  classical
  have hp := (Fact.out : p.Prime)
  rw [hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero j),
    Nat.factorization_def _ hp]
  let b := max 7 (j+1)
  have hb : Nat.log p j < b := by
    have h := Nat.log_le_self p j
    dsimp [b]
    omega
  rw [padicValNat_factorial hb]
  have hs : Finset.Ico 1 7 ⊆ Finset.Ico 1 b := by
    intro e he
    have h := Finset.mem_Ico.mp he
    exact Finset.mem_Ico.mpr ⟨h.1,lt_of_lt_of_le h.2 (le_max_left _ _)⟩
  have hsum : (∑ e ∈ Finset.Ico 1 7, j/p^e) =
      j/p+fiveWeight p j := by
    have hI : Finset.Ico 1 7 = insert 1 (Finset.Ico 2 7) := by decide
    simp only [fiveWeight,hI,Finset.sum_insert (by decide : 1 ∉ Finset.Ico 2 7),pow_one]
  rw [← hsum]
  exact Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)

section Ordinary
variable {A : Type*} [CommRing A]

/-- Return from the Taylor diagnostic to the actual ordinary derivative
via the factorial identity. This is not a new Hasse observation. -/
theorem ordinary_from_budget (p k j : Nat) [Fact p.Prime]
    (z : A) (P : A[X]) (h : CoeffBudget p k (taylor z P)) :
    (p : A)^(k+fiveWeight p j) ∣ (derivative^[j] P).eval z := by
  have he : (derivative^[j] P).eval z =
      (j.factorial : A)*(taylor z P).coeff j := by
    rw [← factorial_smul_hasseDeriv,taylor_coeff]
    simp [LinearMap.smul_apply,eval_smul,nsmul_eq_mul]
  obtain ⟨u,hu⟩ := factorial_fiveWeight_dvd p j
  obtain ⟨v,hv⟩ := h j
  have hk : k+fiveWeight p j ≤ j/p+fiveWeight p j+(k-j/p) := by omega
  rw [he,hu,Nat.cast_mul,Nat.cast_pow,hv]
  apply dvd_trans (pow_dvd_pow (p : A) hk)
  refine ⟨(u : A)*v,?_⟩
  rw [pow_add]
  ring

/-- Multiply vertical and horizontal factors inside one actual source
polynomial, then recover the joint row/column divisor. -/
theorem ordinary_joint_from_shifted_factors (p k l j : Nat) [Fact p.Prime]
    (z : A) (B F : A[X]) (c : A)
    (hF : CoeffBudget p 1 (taylor z F)) (hc : (p : A) ∣ c) :
    (p : A)^(k+l+fiveWeight p j) ∣
      (derivative^[j] (B*F^k*(C c)^l)).eval z := by
  have hp := (Fact.out : p.Prime).pos
  apply ordinary_from_budget p (k+l) j z
  have hC : CoeffBudget p 1 (taylor z (C c)) := by
    rw [taylor_C]
    exact budget_constant hc
  have hpow (P : A[X]) (m : Nat) :
      taylor z (P^m) = (taylor z P)^m := by
    exact map_pow (taylorAlgHom z) P m
  rw [taylor_mul,taylor_mul,hpow,hpow]
  have hB := budget_zero p (taylor z B)
  have hBF := budget_mul hp hB (budget_pow_one hp hF k)
  have hBFC := budget_mul hp hBF (budget_pow_one hp hC l)
  simpa only [zero_add] using hBFC
end Ordinary

/-- Actual odd-prime compact Phase228 source action, with the old
vertical/horizontal weights and the new ordinary-jet column weight.
Every integral point and derivative order is retained. -/
theorem odd_original_joint_jet_dvd
    (D R S p : Nat) [Fact p.Prime]
    (hp2 : p ≠ 2) (hnonsquare : ¬ IsSquare (-(D : ZMod p)))
    (i : Fin (R*S)) (a : Int × Int) (j : Nat) :
    (p : Zsqrtd (-(D : Int))) ^
      (rectangularBasisExponent R S p i+
        horizontalBasisExponent R S p i+fiveWeight p j) ∣
    zsqrtdJetTransform (combinedBasisMatrix R S p)
      (rectangularCanonicalJet D R S) i a j := by
  change _ ∣ ∑ h : Fin (R*S), (combinedBasisMatrix R S p i h) •
    pairZsqrtdEquiv D (integerDerivativeRow D (h.val/S) (h.val%S) j a)
  rw [combinedBasisMatrix_original_integer_jet_compact D R S p
    (Fact.out : p.Prime).two_le i a j]
  let z := pairZsqrtdEquiv D a
  let w := star z
  have hv : (p : Zsqrtd (-(D : Int))) ∣ z^p-w := by
    simpa [z,w] using pair_frobenius_congruence_zsqrtd D p a
      (integerPair_frobenius_of_nonsquare D p hp2 hnonsquare a)
  have hh : (p : Zsqrtd (-(D : Int))) ∣ w^(p*p)-w := by
    simpa [z,w] using
      Phase226.horizontal_zsqrtd_frobenius_squared D p hp2 hnonsquare a
  exact ordinary_joint_from_shifted_factors p
    (rectangularBasisExponent R S p i)
    (horizontalBasisExponent R S p i) j z
    (X^(i.val/S-p*rectangularBasisExponent R S p i) *
      C w^(i.val%S-(p*p)*horizontalBasisExponent R S p i))
    (X^p-C w) (w^(p*p)-w)
    (budget_odd_shift p (Fact.out : p.Prime) z w hv) hh

/-- Actual binary bidirectional Phase331 source action. The trace
factor of two is NOT included in this jet statement. -/
theorem binary_original_joint_jet_dvd (D R S : Nat)
    (i : Fin (R*S)) (a : Int × Int) (j : Nat) :
    (2 : Zsqrtd (-(D : Int))) ^
      (binaryNullBidirectionalExponent R S i+fiveWeight 2 j) ∣
    zsqrtdJetTransform (binaryNullBidirectionalBasisMatrix R S)
      (rectangularCanonicalJet D R S) i a j := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  change _ ∣ ∑ h : Fin (R*S), (binaryNullBidirectionalBasisMatrix R S i h) •
    pairZsqrtdEquiv D (integerDerivativeRow D (h.val/S) (h.val%S) j a)
  rw [binaryNullBidirectionalBasisMatrix_integerDerivativeRow_action]
  let z := pairZsqrtdEquiv D a
  let w := star z
  let k := binaryNullBasisExponent R S i
  let l := binaryNullHorizontalExponent R S i
  let r := i.val/S
  let s := i.val%S
  have hz : (2 : Zsqrtd (-(D : Int))) ∣ z^4-z^2 :=
    binaryNull_value_dvd_zsqrtd D a
  have hw : (2 : Zsqrtd (-(D : Int))) ∣ w^4-w^2 := by
    simpa only [w,z,pairZsqrtd_conj] using
      binaryNull_value_dvd_zsqrtd D (pairConj a)
  have h := ordinary_joint_from_shifted_factors 2 k l j z
    (X^(r-4*k)*C (w^(s-4*l))) (X^4-X^2) (w^4-w^2)
    (budget_binary_shift z hz) hw
  have he :
      (X^(r-4*k)*C (w^(s-4*l))*(X^4-X^2)^k*
        (C (w^4-w^2))^l : (Zsqrtd (-(D : Int)))[X]) =
      (X^(r-4*k)*(X^4-X^2)^k)*
        C (w^(s-4*l)*(w^4-w^2)^l) := by
    simp only [map_mul,map_pow]
    <;> ring
  rw [he] at h
  simpa only [binaryNullBidirectionalExponent,k,l,r,s,z,w] using h

end TenthDiscriminant.Phase407

#print axioms TenthDiscriminant.Phase407.budget_mul
#print axioms TenthDiscriminant.Phase407.factorial_fiveWeight_dvd
#print axioms TenthDiscriminant.Phase407.odd_original_joint_jet_dvd
#print axioms TenthDiscriminant.Phase407.binary_original_joint_jet_dvd
