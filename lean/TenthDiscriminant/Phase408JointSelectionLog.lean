import TenthDiscriminant.Phase408ExactSelection
import TenthDiscriminant.Phase408DirectUpper256
import TenthDiscriminant.Phase408RowLower256

/-! Phase408: one replacement prime product and its log on the same
positive original Gram. Research source, compilation pending. -/
namespace TenthDiscriminant.Phase408
open scoped BigOperators Classical
open TenthDiscriminant.Phase406 TenthDiscriminant.Phase407
open TenthDiscriminant.Phase323 TenthDiscriminant.Phase331
open TenthDiscriminant.FirstCertificate
set_option autoImplicit false
noncomputable section

def selectedOddSet : Finset Nat := insert 3 (insert 5 oddHorizontalPrimes)

def selectedPrimes : Finset Nat := insert 2 selectedOddSet

theorem selectedOddSet_iff (p : Nat) :
    p ∈ selectedOddSet ↔ selectedOddHorizontalPrime p := by
  simp [selectedOddSet,selectedOddHorizontalPrime]

theorem selectedOddSet_props (p : Nat) (hp : p ∈ selectedOddSet) :
    p.Prime ∧ p ≠ 2 ∧ p ≤ 41 := by
  simp [selectedOddSet,oddHorizontalPrimes] at hp
  rcases hp with h|h|h|h|h|h|h|h|h|h|h|h <;> subst p <;> decide

theorem selectedOddSet_subset (R : Nat) (hR : 41 < R) :
    selectedOddSet ⊆ oddPrimesBelow R := by
  intro p hp
  obtain ⟨hprime,hne,hsmall⟩ := selectedOddSet_props p hp
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (hsmall.trans_lt hR),hprime,hne⟩

def extraOddCost (R S C p : Nat) : Nat :=
  if p ∈ selectedOddSet then selectionCost (R*S) C p else 0

def extraMass (R S C : Nat) : Real :=
  (2*selectionCost (R*S) C 2 : Nat)*Real.log 2 +
    ∑ p ∈ oddPrimesBelow R,
      ((2*extraOddCost R S C p : Nat)*Real.log (p : Real))

def replacedPrimeFactor (R S C : Nat) : Nat :=
  2^(jointBinaryGramExponent R S+2*selectionCost (R*S) C 2) *
    ∏ p ∈ oddPrimesBelow R,
      (p^(2*(extendedOddValuationWeight R S p+extraOddCost R S C p)))

/-- The extra contribution is attached only at the selected odd
primes, after the exact same-source joint divisors are proved. -/
theorem replaced_original_factor_dvd (D rho R S : Nat)
    [Fact ((D : Int)%4=3)] (hsq : Squarefree D)
    (hc : NumberField.classNumber (QuadraticField (((D : Int)+1)/4))=1)
    (hD : 0 < D) (hRcut : (R : Int) < ((D : Int)+1)/4)
    (hC : 0 < (ellipsePairs D rho).card)
    (hcap : R*S ≤ (ellipsePairs D rho).card*S) :
    (replacedPrimeFactor R S (ellipsePairs D rho).card : Int) ∣
      (integerRectangularTraceGram (ellipsePairs D rho) D S R S).det := by
  classical
  let Q := ellipsePairs D rho
  let C := Q.card
  have hb := binary_original_selection_dvd D rho S R S hD hC hcap
  have hl (p : Nat) (hp : p ∈ oddPrimesBelow R)
      (hn : extraOddCost R S C p ≠ 0) :
      (p : Int)^(2*(extendedOddValuationWeight R S p+
        extraOddCost R S C p)) ∣
        (integerRectangularTraceGram Q D S R S).det := by
    have hs : p ∈ selectedOddSet := by
      by_contra h
      exact hn (by simp [extraOddCost,h])
    letI : Fact p.Prime := ⟨(Finset.mem_filter.mp hp).2.1⟩
    have hp2 := (Finset.mem_filter.mp hp).2.2
    have hpR := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
    have hpRi : (p : Int) < R := by exact_mod_cast hpR
    have hns := smallPrime_nonsquare_of_classNumber_one
      D p hsq hp2 (hpRi.trans hRcut) hc
    simpa only [extraOddCost,if_pos hs,C,Q] using
      odd_original_selection_dvd D rho S R S p hD hp2 hns
        ((selectedOddSet_iff p).1 hs) hC hcap
  exact joint_replaced_prime_product_dvd Q D R S hsq hc hRcut
    (selectionCost (R*S) C 2) (extraOddCost R S C) hb hl

theorem replacedPrimeFactor_pos (R S C : Nat) :
    0 < replacedPrimeFactor R S C := by
  unfold replacedPrimeFactor
  apply mul_pos (pow_pos (by decide : (0 : Nat) < 2) _)
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (Finset.mem_filter.mp hp).2.1.pos _

/-- All log credits come from ONE replacement factor. -/
theorem log_replacedPrimeFactor (R S C : Nat) :
    Real.log (replacedPrimeFactor R S C : Real) =
      (jointBinaryGramExponent R S : Real)*Real.log 2+
        jointOddMass R S+extraMass R S C := by
  classical
  unfold replacedPrimeFactor
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_prod,Nat.cast_ofNat]
  have hpos : ∀ p ∈ oddPrimesBelow R, (0 : Real) < p := by
    intro p hp
    exact_mod_cast (Finset.mem_filter.mp hp).2.1.pos
  have hprod : (∏ p ∈ oddPrimesBelow R,
      ((p : Real)^(2*(extendedOddValuationWeight R S p+extraOddCost R S C p)))) ≠ 0 :=
    (Finset.prod_pos (fun p hp => pow_pos (hpos p hp) _)).ne'
  rw [Real.log_mul (pow_ne_zero _ (by norm_num : (2 : Real) ≠ 0)) hprod,
    Real.log_pow,Real.log_prod]
  · unfold jointOddMass extraMass
    simp only [Real.log_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
      mul_add,add_mul,Finset.sum_add_distrib]
    ring
  · intro p hp
    exact (pow_pos (hpos p hp) _).ne'

theorem joint_selection_log_of_pos (D rho R S : Nat)
    [Fact ((D : Int)%4=3)] (hsq : Squarefree D)
    (hc : NumberField.classNumber (QuadraticField (((D : Int)+1)/4))=1)
    (hD : 0 < D) (hRcut : (R : Int) < ((D : Int)+1)/4)
    (hC : 0 < (ellipsePairs D rho).card)
    (hcap : R*S ≤ (ellipsePairs D rho).card*S)
    (hdet : 0 < (integerRectangularTraceGram (ellipsePairs D rho) D S R S).det) :
    (jointBinaryGramExponent R S : Real)*Real.log 2+
        jointOddMass R S+extraMass R S (ellipsePairs D rho).card ≤
      Real.log ((integerRectangularTraceGram (ellipsePairs D rho) D S R S).det : Real) := by
  let C := (ellipsePairs D rho).card
  have hdvd := replaced_original_factor_dvd D rho R S
    hsq hc hD hRcut hC hcap
  have hle := Int.le_of_dvd hdet hdvd
  have hpos : (0 : Real) < replacedPrimeFactor R S C := by
    exact_mod_cast replacedPrimeFactor_pos R S C
  have hleR : (replacedPrimeFactor R S C : Real) ≤
      ((integerRectangularTraceGram (ellipsePairs D rho) D S R S).det : Real) := by
    exact_mod_cast hle
  have hlog := Real.log_le_log hpos hleR
  rwa [log_replacedPrimeFactor] at hlog

end
end TenthDiscriminant.Phase408

#print axioms TenthDiscriminant.Phase408.replaced_original_factor_dvd
#print axioms TenthDiscriminant.Phase408.joint_selection_log_of_pos
