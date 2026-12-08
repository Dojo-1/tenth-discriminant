import TenthDiscriminant.Phase394WeightedColumnGram
import TenthDiscriminant.Phase331JointBinaryOddProduct315
import TenthDiscriminant.Phase209OrbitSum

/-!
Phase406, research candidate. The one trace-two factor and the residual
column weights are combined in a SINGLE factorization. The original source
quotient, folded evaluation identity, and injection lower bound are still
explicit proof obligations. No claim of a 256^4 field theorem.
-/
namespace TenthDiscriminant.Phase406
open scoped BigOperators Classical
open TenthDiscriminant.Phase394
open TenthDiscriminant.Phase323
open TenthDiscriminant.Phase331
set_option autoImplicit false
noncomputable section

/-- The factor 2 per row belongs to the original trace metric; it must
occur exactly once in the binary determinant budget. -/
theorem binary_joint_row_column_det_dvd {n : Nat} {κ : Type*}
    [Fintype κ] [DecidableEq κ]
    (G U : Matrix (Fin n) (Fin n) Int) (A : Matrix (Fin n) κ Int)
    (b : κ → Int) (a : Fin n → Nat) (w : κ → Nat) (I : Nat)
    (hU : U.det = 1)
    (hfactor : U * G * U.transpose =
      Matrix.diagonal (fun i => (2 : Int)^a i) *
        (Matrix.diagonal (fun _ : Fin n => (2 : Int)) *
          weightedGram A b 2 w) *
        Matrix.diagonal (fun i => (2 : Int)^a i))
    (hmin : ∀ f : Fin n → κ, Function.Injective f →
      I ≤ ∑ i : Fin n, w (f i)) :
    (2 : Int)^(n + 2*((∑ i : Fin n, a i)+I)) ∣ G.det := by
  classical
  obtain ⟨v,hv⟩ := weightedGram_det_dvd A b (2 : Int) w I hmin
  have hd := congrArg Matrix.det hfactor
  simp only [Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose,
    hU, one_mul, mul_one] at hd
  have hpow : (∏ i : Fin n, (2 : Int)^a i) =
      (2 : Int)^(∑ i : Fin n, a i) := by
    simpa using (Finset.prod_pow_eq_pow_sum Finset.univ a (2 : Int))
  have htwo : (∏ _i : Fin n, (2 : Int)) = (2 : Int)^n := by simp
  rw [hpow,htwo,hv] at hd
  refine ⟨v,?_⟩
  calc
    G.det =
      (2 : Int)^(∑ i : Fin n, a i) *
        ((2 : Int)^n * ((2 : Int)^(2*I)*v)) *
        (2 : Int)^(∑ i : Fin n, a i) := hd
    _ = (2 : Int)^(n + 2*((∑ i : Fin n, a i)+I))*v := by
      rw [show n + 2*((∑ i : Fin n, a i)+I) =
          (∑ i : Fin n, a i)+n+2*I+(∑ i : Fin n, a i) by omega]
      simp only [pow_add]
      ring

/-- A folded representative occupies one real slot or one of two
nonreal channels. This defines the capacity, not a rank assertion. -/
abbrev FoldPoint (Q : Finset (Int × Int)) :=
  (↥(Q.filter (fun q => q.2 = 0))) ⊕
    (↥(Q.filter (fun q => 0 < q.2)) × Fin 2)

abbrev FoldSlot (Q : Finset (Int × Int)) (J : Nat) :=
  Fin J × FoldPoint Q

/-- Coprimality combines the *replacement* exponent at each odd prime,
not the old and new exponent independently. For a zero extra budget,
fall back to the existing Phase323 local theorem. Nonzero budgets and
the improved binary local divisor remain explicit premises. -/
theorem joint_replaced_prime_product_dvd
    (Q : Finset (Int × Int)) (D R S : Nat)
    [Fact ((D : Int)%4=3)] (hsq : Squarefree D)
    (hc : NumberField.classNumber
      (QuadraticField (((D : Int)+1)/4)) = 1)
    (hRcut : (R : Int) < ((D : Int)+1)/4)
    (I2 : Nat) (I : Nat → Nat)
    (hbinary : (2 : Int)^(jointBinaryGramExponent R S+2*I2) ∣
      (integerRectangularTraceGram Q D S R S).det)
    (hlocal : ∀ p ∈ oddPrimesBelow R, I p ≠ 0 →
      (p : Int)^(2*(extendedOddValuationWeight R S p+I p)) ∣
        (integerRectangularTraceGram Q D S R S).det) :
    ((2^(jointBinaryGramExponent R S+2*I2) *
      ∏ p ∈ oddPrimesBelow R,
        p^(2*(extendedOddValuationWeight R S p+I p)) : Nat) : Int) ∣
      (integerRectangularTraceGram Q D S R S).det := by
  classical
  let P := oddPrimesBelow R
  have hnot : 2 ∉ P := by simp [P, oddPrimesBelow]
  have hprime : ∀ p ∈ P, p.Prime := by
    intro p hp
    exact (Finset.mem_filter.mp hp).2.1
  have hloc : ∀ p ∈ P,
      (p : Int)^(2*(extendedOddValuationWeight R S p+I p)) ∣
        (integerRectangularTraceGram Q D S R S).det := by
    intro p hp
    by_cases hz : I p = 0
    · letI : Fact p.Prime := ⟨hprime p hp⟩
      have hp2 : p ≠ 2 := (Finset.mem_filter.mp hp).2.2
      have hpR : p < R := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
      have hpRi : (p : Int) < R := by exact_mod_cast hpR
      simpa only [hz,add_zero] using
        extended_local_dvd_of_classNumber_one
          Q D S R S p hsq hp2 (hpRi.trans hRcut) hc
    · exact hlocal p hp hz
  exact binaryOddLocalProduct_dvd P
    (fun p => 2*(extendedOddValuationWeight R S p+I p))
    (jointBinaryGramExponent R S+2*I2)
    (integerRectangularTraceGram Q D S R S).det
    hnot hprime hloc hbinary

end
end TenthDiscriminant.Phase406

#print axioms TenthDiscriminant.Phase406.binary_joint_row_column_det_dvd
#print axioms TenthDiscriminant.Phase406.joint_replaced_prime_product_dvd
