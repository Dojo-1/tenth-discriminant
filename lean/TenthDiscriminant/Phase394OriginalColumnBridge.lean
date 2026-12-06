import TenthDiscriminant.Phase228CombinedBasis
import TenthDiscriminant.Phase394WeightedColumnGram

/-! Conditional bridge to the actual original Phase228 source.
The remaining column quotient and selection weight premises are explicit.
Research candidate, not compiled; no field endpoint follows here. -/

namespace TenthDiscriminant.Phase394

open scoped BigOperators
open TenthDiscriminant.Phase228
set_option autoImplicit false
noncomputable section

/-- All original derivative orders, original points, and both channels. -/
abbrev Slot (Q : Finset (Int × Int)) (J : Nat) :=
  Fin J × Q × Fin 2

def jetChannel {D : Nat} (v : Zsqrtd (-(D : Int))) (c : Fin 2) : Int :=
  if c = 0 then v.re else v.im

def traceWeight (D : Nat) (c : Fin 2) : Int :=
  if c = 0 then 2 else 2*(D : Int)

def slotEvaluation {n : Nat} (Q : Finset (Int × Int)) (D J : Nat)
    (V : Fin n → Int × Int → Nat → Zsqrtd (-(D : Int))) :
    Matrix (Fin n) (Slot Q J) Int :=
  fun i c => jetChannel (V i c.2.1 c.1) c.2.2

private theorem sumSlots (Q : Finset (Int × Int)) (J : Nat)
    (f : Nat → Int × Int → Fin 2 → Int) :
    (∑ c : Slot Q J, f c.1 c.2.1 c.2.2) =
      ∑ j ∈ Finset.range J, ∑ a ∈ Q, ∑ c : Fin 2, f j a c := by
  classical
  simp only [Slot, Fintype.sum_prod_type]
  calc
    _ = ∑ j : Fin J, ∑ a ∈ Q, ∑ c : Fin 2, f j a c := by
      apply Finset.sum_congr rfl
      intro j hj
      exact Finset.sum_coe_sort Q (fun a => ∑ c : Fin 2, f j a c)
    _ = _ := Fin.sum_univ_eq_sum_range
      (fun j => ∑ a ∈ Q, ∑ c : Fin 2, f j a c) J

/-- Actual normalized jets retain every original slot. An additional
column factor is represented by a witness at each actual observation,
not by dividing the Gram entries or replacing the metric. -/
theorem zsqrtdJetGram_eq_weightedGram {n : Nat}
    (Q : Finset (Int × Int)) (D J : Nat)
    (V W : Fin n → Int × Int → Nat → Zsqrtd (-(D : Int)))
    (p : Int) (w : Nat → Nat)
    (hcol : ∀ i a j, a ∈ Q → j ∈ Finset.range J →
      V i a j = (p^w j) • W i a j) :
    zsqrtdJetGram Q D J V =
      weightedGram (slotEvaluation Q D J W)
        (fun c => traceWeight D c.2.2) p (fun c => w c.1) := by
  classical
  ext i l
  unfold weightedGram
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, slotEvaluation]
  rw [sumSlots Q J (fun j a c =>
      jetChannel (W i a j) c * (p^(2*w j)*traceWeight D c) *
        jetChannel (W l a j) c)]
  unfold zsqrtdJetGram
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro a ha
  rw [hcol i a j ha hj, hcol l a j ha hj, Fin.sum_univ_two,
    show 2*w j = w j+w j by omega, pow_add]
  generalize p^w j = k
  simp [zsqrtdTrace, jetChannel, traceWeight, zsmul_eq_mul] <;> ring

/-- Actual Phase228 source return, conditional on the extra normalized
column witnesses and a valid injection-weight bound. The proven row
factors include BOTH the vertical and horizontal Frobenius exponents.
No classification, surrogate determinant or extra prime budget. -/
theorem combined_original_gram_joint_column_dvd
    (Q : Finset (Int × Int)) (D J R S p : Nat)
    [Fact p.Prime] (hp2 : p ≠ 2)
    (hnonsquare : ¬ IsSquare (-(D : ZMod p)))
    (w : Nat → Nat) (I : Nat)
    (W : Fin (R*S) → Int × Int → Nat → Zsqrtd (-(D : Int)))
    (hcol : ∀ i a j, a ∈ Q → j ∈ Finset.range J →
      combinedNormalizedJet D R S p hp2 hnonsquare i a j =
        ((p : Int)^w j) • W i a j)
    (hmin : ∀ f : Fin (R*S) → Slot Q J, Function.Injective f →
      I ≤ ∑ i : Fin (R*S), w (f i).1) :
    (p : Int)^(2*((∑ i : Fin (R*S),
      (rectangularBasisExponent R S p i+horizontalBasisExponent R S p i))+I))
      ∣ (integerRectangularTraceGram Q D J R S).det := by
  let U := combinedBasisMatrix R S p
  let d : Fin (R*S) → Int := fun i =>
    (p : Int)^(rectangularBasisExponent R S p i+horizontalBasisExponent R S p i)
  let N := combinedNormalizedJet D R S p hp2 hnonsquare
  have hU : U.det = 1 :=
    combinedBasisMatrix_det R S p (Fact.out : p.Prime).two_le
  have hN := zsqrtdJetGram_eq_weightedGram Q D J N W (p : Int) w hcol
  have hf :
      U * integerRectangularTraceGram Q D J R S * U.transpose =
        Matrix.diagonal d *
          weightedGram (slotEvaluation Q D J W)
            (fun c => traceWeight D c.2.2) (p : Int) (fun c => w c.1) *
          Matrix.diagonal d := by
    calc
      _ = zsqrtdJetGram Q D J
          (zsqrtdJetTransform U (rectangularCanonicalJet D R S)) := by
            rw [zsqrtdJetGram_transform]
            change U * integerRectangularTraceGram Q D J R S * U.transpose =
              U * zsqrtdJetGram Q D J (fun i a j =>
                pairZsqrtdEquiv D
                  (integerDerivativeRow D (i.val / S) (i.val % S) j a)) *
                U.transpose
            rw [zsqrtdJetGram_canonical]
      _ = Matrix.diagonal d * zsqrtdJetGram Q D J N *
          Matrix.diagonal d := by
            apply zsqrtdJetGram_scale
            intro i a j ha hj
            exact combinedTransformedJet_scale D R S p hp2 hnonsquare i a j
      _ = _ := by rw [hN]
  exact joint_row_column_det_dvd
    (integerRectangularTraceGram Q D J R S) U
    (slotEvaluation Q D J W) (fun c => traceWeight D c.2.2)
    (p : Int) (fun i => rectangularBasisExponent R S p i+
      horizontalBasisExponent R S p i) (fun c => w c.1) I
    hU hf hmin

end
end TenthDiscriminant.Phase394

#print axioms TenthDiscriminant.Phase394.zsqrtdJetGram_eq_weightedGram
#print axioms TenthDiscriminant.Phase394.combined_original_gram_joint_column_dvd
