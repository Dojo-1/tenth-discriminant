import TenthDiscriminant.Phase388SchwarzReflection
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.NumberField.Discriminant.Defs

/-! The complex character for the negative prime discriminant `-p`, with
the conductor and the reciprocity comparison kept explicit. -/

namespace TenthDiscriminant.Phase403

open scoped NumberTheorySymbols

variable {p : ℕ} [hp : Fact p.Prime]

noncomputable def primeDiscriminantCharacter (p : ℕ) [Fact p.Prime] :
    DirichletCharacter ℂ p :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

theorem primeDiscriminantCharacter_sq :
    (primeDiscriminantCharacter p) ^ 2 = 1 :=
  ((quadraticChar_isQuadratic (ZMod p)).comp (Int.castRingHom ℂ)).sq_eq_one

theorem primeDiscriminantCharacter_ne_one (h : p ≠ 2) :
    primeDiscriminantCharacter p ≠ 1 :=
  (MulChar.ringHomComp_ne_one_iff Int.cast_injective).mpr
    (quadraticChar_ne_one (by simpa [ZMod.ringChar_zmod_n] using h))

theorem primeDiscriminantCharacter_conductor (h : p ≠ 2) :
    (primeDiscriminantCharacter p).conductor = p := by
  have hd := (primeDiscriminantCharacter p).conductor_dvd_level
  rcases (Nat.dvd_prime hp.out).mp hd with he | he
  · exact (primeDiscriminantCharacter_ne_one h
      ((DirichletCharacter.eq_one_iff_conductor_eq_one hp.out.ne_zero).mpr he)).elim
  · exact he

theorem primeDiscriminantCharacter_apply_int (a : ℤ) :
    primeDiscriminantCharacter p (a : ZMod p) = (legendreSym p a : ℂ) := by
  simp [primeDiscriminantCharacter, legendreSym]

theorem primeDiscriminantCharacter_odd (hp4 : p % 4 = 3) :
    primeDiscriminantCharacter p (-1) = -1 := by
  have h2 : p ≠ 2 := by omega
  have h := primeDiscriminantCharacter_apply_int (p := p) (-1)
  rw [legendreSym.at_neg_one h2, ZMod.χ₄_nat_three_mod_four hp4] at h
  simpa using h

theorem primeDiscriminantCharacter_at_odd_nat (hp4 : p % 4 = 3) {n : ℕ} (hn : Odd n) :
    primeDiscriminantCharacter p n = (J(-(p : ℤ) | n) : ℂ) := by
  rw [← Int.cast_natCast, primeDiscriminantCharacter_apply_int]
  rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.neg _ hn]
  have hp2 : p % 2 = 1 := by omega
  have hn2 := Nat.odd_iff.mp hn
  have hrec := jacobiSym.quadratic_reciprocity_if hp2 hn2
  rcases Nat.odd_mod_four_iff.mp hn2 with hn4 | hn4
  · rw [ZMod.χ₄_nat_one_mod_four hn4, one_mul]
    simpa [hn4] using congrArg (fun z : ℤ => (z : ℂ)) hrec
  · rw [ZMod.χ₄_nat_three_mod_four hn4, neg_one_mul]
    rw [if_pos ⟨hp4, hn4⟩] at hrec
    rw [← hrec, neg_neg]

theorem primeDiscriminantCharacter_at_two (h2 : p ≠ 2) :
    primeDiscriminantCharacter p 2 = (ZMod.χ₈ p : ℂ) := by
  have h := primeDiscriminantCharacter_apply_int (p := p) 2
  rw [legendreSym.at_two h2] at h
  simpa using h

theorem actual_prime_discriminant_character
    (K : Type*) [Field K] [NumberField K] [NeZero p]
    (hD : NumberField.discr K = -(p : ℤ)) (hp4 : p % 4 = 3) :
    ∃ χ : DirichletCharacter ℂ p,
      χ.conductor = (NumberField.discr K).natAbs ∧ χ ^ 2 = 1 ∧ χ ≠ 1 ∧
      χ (-1) = -1 ∧
      (∀ n : ℕ, Odd n → χ n = (J(NumberField.discr K | n) : ℂ)) ∧
      χ 2 = (ZMod.χ₈ p : ℂ) ∧
      (∀ s : ℝ, (DirichletCharacter.LFunction χ (s : ℂ)).im = 0) := by
  have h2 : p ≠ 2 := by omega
  have hnon := primeDiscriminantCharacter_ne_one h2
  refine ⟨primeDiscriminantCharacter p, ?_, primeDiscriminantCharacter_sq, hnon,
    primeDiscriminantCharacter_odd hp4, ?_, primeDiscriminantCharacter_at_two h2, ?_⟩
  · simpa [hD] using primeDiscriminantCharacter_conductor h2
  · intro n hn
    rw [hD]
    exact primeDiscriminantCharacter_at_odd_nat hp4 hn
  · exact Phase388.quadratic_LFunction_im_zero _ primeDiscriminantCharacter_sq hnon

#print axioms primeDiscriminantCharacter_conductor
#print axioms actual_prime_discriminant_character

end TenthDiscriminant.Phase403
