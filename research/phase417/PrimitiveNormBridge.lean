import TenthDiscriminant.OddPrimeTwo
import Mathlib.Data.Nat.Prime.Defs

/-!
Phase417 research candidate (NOT imported into the active determinant root).
Sparse primitive-norm witness returns to the existing actual-field
small-prime nonsquare theorem. The strict norm window is essential.
Requires a fresh Lean build and independent review.
-/
namespace TenthDiscriminant.Phase417
open TenthDiscriminant
set_option autoImplicit false
noncomputable section

/-- Bezout transport into the residue field, with no characteristic-zero
cast cancellation. -/
private theorem bezout_residue (a b : Int) (p : Nat)
    (hprim : IsCoprime a b) :
    ∃ u v : ZMod p, u*(a : ZMod p)+v*(b : ZMod p)=1 := by
  obtain ⟨u,v,huv⟩ := hprim
  refine ⟨(u : ZMod p),(v : ZMod p),?_⟩
  have hh := congrArg (fun z : Int => (z : ZMod p)) huv
  push_cast at hh
  exact hh

/-- In the admissible mod-eight chart, a primitive norm is odd.
This is the actual binary exception, not division by two in ZMod 2. -/
theorem primitive_norm_not_even (D : Nat) (a b : Int)
    (h8 : D%8=3) (hprim : IsCoprime a b) :
    ¬ (2 : Int) ∣ principalNorm (D : Int) a b := by
  intro hdvd
  have hm : (((D : Int)+1)/4)%2=1 := by omega
  have hk : ∃ k : Int, ((D : Int)+1)/4=2*k+1 :=
    ⟨(((D : Int)+1)/4)/2,by omega⟩
  obtain ⟨k,hk⟩ := hk
  have hmcast : ((((D : Int)+1)/4 : Int) : ZMod 2)=1 := by
    rw [hk]
    push_cast <;> norm_num
  have hn := (ZMod.intCast_zmod_eq_zero_iff_dvd
    (principalNorm (D : Int) a b) 2).2 hdvd
  have hz : (a : ZMod 2)^2+(a : ZMod 2)*(b : ZMod 2)+(b : ZMod 2)^2=0 := by
    simpa only [principalNorm,Int.cast_add,Int.cast_mul,Int.cast_pow,
      hmcast,one_mul] using hn
  have hfinite : ∀ A B : ZMod 2, A^2+A*B+B^2=0 → A=0 ∧ B=0 := by decide
  obtain ⟨ha,hb⟩ := hfinite _ _ hz
  obtain ⟨u,v,huv⟩ := bezout_residue a b 2 hprim
  rw [ha,hb] at huv
  norm_num at huv

/-- A prime divisor of a primitive norm produces a completed-square root.
The residue denominator is proved nonzero from the original Bezout relation.
The statement itself does not need an odd-prime premise; its use in the
small-prime class-number bridge does. -/
theorem primitive_norm_divisor_isSquare (D p : Nat) [Fact p.Prime]
    (a b : Int) (h4 : (D : Int)%4=3) (hprim : IsCoprime a b)
    (hdvd : (p : Int) ∣ principalNorm (D : Int) a b) :
    IsSquare (-(D : ZMod p)) := by
  have hn := (ZMod.intCast_zmod_eq_zero_iff_dvd
    (principalNorm (D : Int) a b) p).2 hdvd
  have hpoly :
      (a : ZMod p)^2+(a : ZMod p)*(b : ZMod p)+
        ((((D : Int)+1)/4 : Int) : ZMod p)*(b : ZMod p)^2=0 := by
    simpa only [principalNorm,Int.cast_add,Int.cast_mul,Int.cast_pow] using hn
  have hb : (b : ZMod p) ≠ 0 := by
    intro hb
    have ha2 : (a : ZMod p)^2=0 := by simpa [hb] using hpoly
    have ha : (a : ZMod p)=0 := by simpa [pow_two] using ha2
    obtain ⟨u,v,huv⟩ := bezout_residue a b p hprim
    rw [ha,hb] at huv
    simp at huv
  have hfour := congrArg (fun z : Int => (z : ZMod p))
    (principalNorm_four (D : Int) a b h4)
  push_cast at hfour
  rw [hn] at hfour
  simp only [mul_zero] at hfour
  have hsum : (2*(a : ZMod p)+(b : ZMod p))^2+
      (D : ZMod p)*(b : ZMod p)^2=0 := hfour.symm
  let z : ZMod p := (2*(a : ZMod p)+(b : ZMod p))/(b : ZMod p)
  have hz : z^2=-(D : ZMod p) := by
    dsimp [z]
    rw [div_pow]
    apply (div_eq_iff (pow_ne_zero 2 hb)).2
    linear_combination hsum
  exact ⟨z,by simpa only [pow_two] using hz.symm⟩

/-- The strict primitive prime window, directly returning to the existing
actual-field inertness theorem. No Heegner classification or determinant
bound is imported as a premise. -/
theorem primitive_norm_prime_of_classNumber_one
    (D n : Nat) [Fact ((D : Int)%4=3)] (hsq : Squarefree D)
    (hD : 7<D)
    (hc : NumberField.classNumber (QuadraticField (((D : Int)+1)/4))=1)
    (a b : Int) (hprim : IsCoprime a b)
    (hn : principalNorm (D : Int) a b=(n : Int))
    (hn1 : 1<n) (hwindow : (n : Int)<(((D : Int)+1)/4)^2) :
    n.Prime := by
  by_contra hnp
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  letI : Fact p.Prime := ⟨hp⟩
  have hpdvd : p ∣ n := Nat.minFac_dvd n
  have hpdvdInt : (p : Int) ∣ (n : Int) := by exact_mod_cast hpdvd
  have hnormDvd : (p : Int) ∣ principalNorm (D : Int) a b := by
    rwa [hn]
  have h8 := halfOrder_classNumber_one_mod_eight D hsq hD hc
  have hp2 : p ≠ 2 := by
    intro he
    have hd : (2 : Int) ∣ principalNorm (D : Int) a b := by
      simpa only [he,Nat.cast_ofNat] using hnormDvd
    exact primitive_norm_not_even D a b h8 hprim hd
  have hpsqNat : p^2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hpsq : (p : Int)^2 ≤ (n : Int) := by exact_mod_cast hpsqNat
  have hsmall : (p : Int)<((D : Int)+1)/4 := by
    by_contra hnot
    have hge : ((D : Int)+1)/4 ≤ (p : Int) := le_of_not_gt hnot
    have hm : 0 ≤ ((D : Int)+1)/4 := by omega
    have hp0 : 0 ≤ (p : Int) := by positivity
    have hmul := mul_nonneg (sub_nonneg.mpr hge) (add_nonneg hp0 hm)
    nlinarith only [hpsq,hwindow,hmul]
  exact smallPrime_nonsquare_of_classNumber_one D p hsq hp2 hsmall hc
    (primitive_norm_divisor_isSquare D p a b Fact.out hprim hnormDvd)

/-- The boundary equality cannot replace the strict upper condition. -/
theorem boundary_control :
    principalNorm 163 40 1=1681 ∧ ¬ Nat.Prime 1681 ∧ IsCoprime (40 : Int) 1 := by
  refine ⟨by norm_num [principalNorm],?_,?_⟩
  · exact Nat.not_prime_of_dvd_of_lt (m := 41) (by decide) (by decide) (by decide)
  · exact ⟨0,1,by norm_num⟩

end
end TenthDiscriminant.Phase417

#print axioms TenthDiscriminant.Phase417.primitive_norm_not_even
#print axioms TenthDiscriminant.Phase417.primitive_norm_divisor_isSquare
#print axioms TenthDiscriminant.Phase417.primitive_norm_prime_of_classNumber_one
