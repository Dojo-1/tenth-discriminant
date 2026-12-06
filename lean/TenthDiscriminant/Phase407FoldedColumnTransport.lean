import TenthDiscriminant.Phase407IntegralCoefficientFiltration
import TenthDiscriminant.Phase406JointColumnReplacement
import TenthDiscriminant.Phase209WholeGramFold
import Mathlib.Data.Fintype.BigOperators

/-!
Phase407: retained original columns, and a threshold-potential
certificate for injective selection. No conjugation condition on a
chosen quotient is needed: fold the canonical columns FIRST.
Candidate Lean source, not a fresh compilation receipt.
-/
namespace TenthDiscriminant.Phase407
open scoped BigOperators Classical
open TenthDiscriminant.Phase406
open TenthDiscriminant.Phase394
open TenthDiscriminant.Phase209OrbitSum
open TenthDiscriminant.Phase209WholeGramFold
open TenthDiscriminant.Phase228
set_option autoImplicit false
noncomputable section

/-- Per-order capacity is the original point count, not twice that
count. This holds for every conjugation-stable finite support. -/
theorem folded_point_card (Q : Finset (Int × Int))
    (hQ : ∀ a : Int × Int, a ∈ Q ↔ pairConj a ∈ Q) :
    Fintype.card (FoldPoint Q) = Q.card := by
  classical
  have hs := sum_conjugate_orbits Q hQ (fun _ => (1 : Int)) (by simp)
  have hc : Q.card =
      (Q.filter (fun a => a.2=0)).card +
      2*(Q.filter (fun a => 0<a.2)).card := by
    simp at hs
    exact_mod_cast hs
  simp only [FoldPoint,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_coe]
  omega

theorem ellipse_folded_point_card (D rho : Nat) (hD : 0 < D) :
    Fintype.card (FoldPoint (ellipsePairs D rho)) =
      (ellipsePairs D rho).card :=
  folded_point_card _ (original_ellipse_conjugation D rho hD)

def foldSample {Q : Finset (Int × Int)} (c : FoldPoint Q) : Int × Int :=
  match c with
  | Sum.inl a => a.val
  | Sum.inr a => a.1.val

def reHom (d : Int) : Zsqrtd d →+ Int where
  toFun := Zsqrtd.re
  map_zero' := rfl
  map_add' := fun _ _ => rfl

def imHom (d : Int) : Zsqrtd d →+ Int where
  toFun := Zsqrtd.im
  map_zero' := rfl
  map_add' := fun _ _ => rfl

/-- Retained coordinate map is an additive hom, so it commutes with
every integral source row transformation. -/
def foldRead {Q : Finset (Int × Int)} (D : Nat) (c : FoldPoint Q) :
    Zsqrtd (-(D : Int)) →+ Int :=
  match c with
  | Sum.inl _ => reHom _
  | Sum.inr a => if a.2=0 then reHom _ else imHom _

def foldHalfWeight {Q : Finset (Int × Int)} (D : Nat)
    (c : FoldPoint Q) : Int :=
  match c with
  | Sum.inl _ => 1
  | Sum.inr a => if a.2=0 then 2 else 2*(D : Int)

def rawFoldEvaluation (Q : Finset (Int × Int)) (D J R S : Nat) :
    Matrix (Fin (R*S)) (FoldSlot Q J) Int :=
  fun i c => foldRead D c.2
    (rectangularCanonicalJet D R S i (foldSample c.2) c.1.val)

/-- Entrywise representation of the old Phase209 fold with explicit
columns and the integral metric. This is the SAME original Gram. -/
private theorem fold_sum_entry (Q : Finset (Int × Int)) (D : Nat)
    (v u : Int × Int → Zsqrtd (-(D : Int))) :
    (∑ c : FoldPoint Q,
      foldRead D c (v (foldSample c)) *
        (2*foldHalfWeight D c) *
        foldRead D c (u (foldSample c))) =
    (∑ q ∈ Q.filter (fun a => a.2=0),
      2*(v q).re*(u q).re) +
    (∑ q ∈ Q.filter (fun a => 0<a.2),
      (4*(v q).re*(u q).re+4*(D : Int)*(v q).im*(u q).im)) := by
  classical
  rw [Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type]
  have hreal :
      (∑ a : ↥(Q.filter (fun q => q.2=0)),
        foldRead (Q := Q) D (Sum.inl a) (v (foldSample (Q := Q) (Sum.inl a))) *
          (2*foldHalfWeight (Q := Q) D (Sum.inl a)) *
          foldRead (Q := Q) D (Sum.inl a) (u (foldSample (Q := Q) (Sum.inl a)))) =
      ∑ a : ↥(Q.filter (fun q => q.2=0)), 2*(v a.val).re*(u a.val).re := by
    apply Finset.sum_congr rfl
    intro a ha
    change (v a.val).re * (2 * 1) * (u a.val).re =
      2 * (v a.val).re * (u a.val).re
    ring
  have hpos :
      (∑ a : ↥(Q.filter (fun q => 0<q.2)),
        ∑ b : Fin 2,
          foldRead (Q := Q) D (Sum.inr (a,b)) (v (foldSample (Q := Q) (Sum.inr (a,b)))) *
            (2*foldHalfWeight (Q := Q) D (Sum.inr (a,b))) *
            foldRead (Q := Q) D (Sum.inr (a,b)) (u (foldSample (Q := Q) (Sum.inr (a,b))))) =
      ∑ a : ↥(Q.filter (fun q => 0<q.2)),
        (4*(v a.val).re*(u a.val).re+4*(D : Int)*(v a.val).im*(u a.val).im) := by
    apply Finset.sum_congr rfl
    intro a ha
    rw [Fin.sum_univ_two]
    simp [foldRead,foldSample,foldHalfWeight,reHom,imHom] <;> ring
  rw [hreal,hpos]
  exact congrArg₂ (fun x y : Int => x+y)
    (Finset.sum_coe_sort (Q.filter (fun q => q.2=0))
      (fun q => 2*(v q).re*(u q).re))
    (Finset.sum_coe_sort (Q.filter (fun q => 0<q.2))
      (fun q => 4*(v q).re*(u q).re+4*(D : Int)*(v q).im*(u q).im))

theorem original_gram_eq_folded_columns (D rho J R S : Nat)
    (hD : 0 < D) :
    let Q := ellipsePairs D rho
    let E := rawFoldEvaluation Q D J R S
    integerRectangularTraceGram Q D J R S =
      E * Matrix.diagonal (fun c : FoldSlot Q J =>
        2*foldHalfWeight D c.2) * E.transpose := by
  dsimp only
  rw [original_rectangular_gram_folds D rho J R S hD]
  ext i l
  symm
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.transpose_apply,rawFoldEvaluation]
  rw [Fintype.sum_prod_type]
  unfold originalFoldedRectangularGram originalFoldedGramEntry
  let v (j : Fin J) (q : Int × Int) :=
    rectangularCanonicalJet D R S i q j.val
  let u (j : Fin J) (q : Int × Int) :=
    rectangularCanonicalJet D R S l q j.val
  change (∑ j : Fin J, ∑ c : FoldPoint (ellipsePairs D rho),
      foldRead D c (v j (foldSample c)) *
        (2*foldHalfWeight D c) * foldRead D c (u j (foldSample c))) = _
  calc
    _ = ∑ j : Fin J,
        ((∑ q ∈ (ellipsePairs D rho).filter (fun a => a.2=0),
          2*(v j q).re*(u j q).re) +
        (∑ q ∈ (ellipsePairs D rho).filter (fun a => 0<a.2),
          (4*(v j q).re*(u j q).re+4*(D : Int)*(v j q).im*(u j q).im))) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact fold_sum_entry (ellipsePairs D rho) D (v j) (u j)
    _ = _ := by
      dsimp [v,u,rectangularCanonicalJet,pairZsqrtdEquiv]
      exact Fin.sum_univ_eq_sum_range
        (fun j : Nat =>
          (∑ q ∈ (ellipsePairs D rho).filter (fun a => a.2=0),
            2*(integerDerivativeRow D (i.val/S) (i.val%S) j q).1*
              (integerDerivativeRow D (l.val/S) (l.val%S) j q).1) +
          (∑ q ∈ (ellipsePairs D rho).filter (fun a => 0<a.2),
            (4*(integerDerivativeRow D (i.val/S) (i.val%S) j q).1*
              (integerDerivativeRow D (l.val/S) (l.val%S) j q).1+
              4*(D : Int)*(integerDerivativeRow D (i.val/S) (i.val%S) j q).2*
                (integerDerivativeRow D (l.val/S) (l.val%S) j q).2))) J

theorem folded_row_action (Q : Finset (Int × Int)) (D J R S : Nat)
    (U : Matrix (Fin (R*S)) (Fin (R*S)) Int)
    (i : Fin (R*S)) (c : FoldSlot Q J) :
    (U * rawFoldEvaluation Q D J R S) i c =
      foldRead D c.2 (zsqrtdJetTransform U
        (rectangularCanonicalJet D R S) i (foldSample c.2) c.1.val) := by
  simp only [Matrix.mul_apply,rawFoldEvaluation,zsqrtdJetTransform]
  rw [map_sum]
  simp_rw [map_zsmul,zsmul_eq_mul]
  simp

/-- Every retained ACTUAL column pays its joint exponent. No global
quotient is chosen until after folding the old source. -/
theorem folded_entry_joint_dvd (Q : Finset (Int × Int))
    (D J R S p : Nat) (U : Matrix (Fin (R*S)) (Fin (R*S)) Int)
    (a : Fin (R*S) → Nat) (w : Nat → Nat)
    (hsource : ∀ i q j, (p : Zsqrtd (-(D : Int)))^(a i+w j) ∣
      zsqrtdJetTransform U (rectangularCanonicalJet D R S) i q j)
    (i : Fin (R*S)) (c : FoldSlot Q J) :
    (p : Int)^(a i+w c.1.val) ∣
      (U * rawFoldEvaluation Q D J R S) i c := by
  rw [folded_row_action]
  let v := zsqrtdJetTransform U (rectangularCanonicalJet D R S)
    i (foldSample c.2) c.1.val
  have h := zsqrtd_pow_dvd_coordinates (-(D : Int)) p
    (a i+w c.1.val) v (hsource i (foldSample c.2) c.1.val)
  change _ ∣ foldRead D c.2 v
  rcases c with ⟨j,c⟩
  rcases c with q|⟨q,b⟩
  · exact h.1
  · by_cases hb : b=0
    · simpa [foldRead,hb,reHom] using h.1
    · simpa [foldRead,hb,imHom] using h.2

section MatrixBridge
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

/-- The factorization uses one simultaneous scaled rectangular matrix,
not two independent divisibility statements about its determinant. -/
theorem row_column_factor (E A : Matrix ι κ Int)
    (b : κ → Int) (p : Int) (a : ι → Nat) (w : κ → Nat)
    (hE : ∀ i c, E i c = p^a i * p^w c * A i c) :
    E * Matrix.diagonal b * E.transpose =
      Matrix.diagonal (fun i => p^a i) * weightedGram A b p w *
        Matrix.diagonal (fun i => p^a i) := by
  classical
  ext i l
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.transpose_apply]
  unfold weightedGram
  simp only [Matrix.mul_diagonal,Matrix.diagonal_mul]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.transpose_apply,hE,
    Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro c hc
  rw [show 2*w c=w c+w c by omega,pow_add]
  ring

theorem weightedGram_double_metric (A : Matrix ι κ Int) (b : κ → Int)
    (p : Int) (w : κ → Nat) :
    weightedGram A (fun c => 2*b c) p w =
      Matrix.diagonal (fun _ : ι => (2 : Int)) * weightedGram A b p w := by
  classical
  ext i l
  unfold weightedGram
  simp only [Matrix.diagonal_mul]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.transpose_apply]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.transpose_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c hc
  ring
end MatrixBridge

/-- Assemble the exact original folded Gram using total per-entry
divisibility. This closes the matrix transport conditional on the
source theorem, without any condition on conjugating quotient choices. -/
theorem original_folded_joint_factor
    (D rho J R S p : Nat) (hD : 0 < D)
    (U : Matrix (Fin (R*S)) (Fin (R*S)) Int)
    (a : Fin (R*S) → Nat) (w : Nat → Nat)
    (hsource : ∀ i q j, (p : Zsqrtd (-(D : Int)))^(a i+w j) ∣
      zsqrtdJetTransform U (rectangularCanonicalJet D R S) i q j) :
    let Q := ellipsePairs D rho
    ∃ A : Matrix (Fin (R*S)) (FoldSlot Q J) Int,
      U * integerRectangularTraceGram Q D J R S * U.transpose =
        Matrix.diagonal (fun i => (p : Int)^a i) *
        weightedGram A (fun c => 2*foldHalfWeight D c.2)
          (p : Int) (fun c => w c.1.val) *
        Matrix.diagonal (fun i => (p : Int)^a i) := by
  classical
  dsimp only
  let Q := ellipsePairs D rho
  let E := rawFoldEvaluation Q D J R S
  let b : FoldSlot Q J → Int := fun c => 2*foldHalfWeight D c.2
  have hdiv (i : Fin (R*S)) (c : FoldSlot Q J) :
      (p : Int)^(a i+w c.1.val) ∣ (U*E) i c :=
    folded_entry_joint_dvd Q D J R S p U a w hsource i c
  let A : Matrix (Fin (R*S)) (FoldSlot Q J) Int :=
    fun i c => Classical.choose (hdiv i c)
  have hA (i : Fin (R*S)) (c : FoldSlot Q J) :
      (U*E) i c = (p : Int)^a i * (p : Int)^w c.1.val * A i c := by
    have hh := Classical.choose_spec (hdiv i c)
    simpa only [A,pow_add] using hh
  refine ⟨A,?_⟩
  calc
    U * integerRectangularTraceGram Q D J R S * U.transpose =
      (U*E)*Matrix.diagonal b*(U*E).transpose := by
        rw [original_gram_eq_folded_columns D rho J R S hD]
        simp only [E,b,Q,Matrix.transpose_mul,Matrix.mul_assoc]
    _ = _ := row_column_factor (U*E) A b (p : Int) a
      (fun c => w c.1.val) hA

/-- Actual odd source divisor with one remaining injection premise.
The compact Frobenius coefficient proof supplies the source witnesses. -/
theorem odd_folded_joint_dvd
    (D rho J R S p : Nat) [Fact p.Prime] (hD : 0 < D)
    (hp2 : p ≠ 2) (hnonsquare : ¬ IsSquare (-(D : ZMod p)))
    (I : Nat)
    (hmin : ∀ f : Fin (R*S) → FoldSlot (ellipsePairs D rho) J,
      Function.Injective f →
      I ≤ ∑ i : Fin (R*S), fiveWeight p (f i).1.val) :
    (p : Int)^(2*((∑ i : Fin (R*S),
      (rectangularBasisExponent R S p i+horizontalBasisExponent R S p i))+I)) ∣
      (integerRectangularTraceGram (ellipsePairs D rho) D J R S).det := by
  let Q := ellipsePairs D rho
  let U := combinedBasisMatrix R S p
  let a := fun i : Fin (R*S) =>
    rectangularBasisExponent R S p i+horizontalBasisExponent R S p i
  obtain ⟨A,hA⟩ := original_folded_joint_factor D rho J R S p hD U a
    (fiveWeight p) (odd_original_joint_jet_dvd D R S p hp2 hnonsquare)
  exact joint_row_column_det_dvd
    (integerRectangularTraceGram Q D J R S) U A
    (fun c => 2*foldHalfWeight D c.2) (p : Int) a
    (fun c => fiveWeight p c.1.val) I
    (combinedBasisMatrix_det R S p (Fact.out : p.Prime).two_le) hA hmin

/-- Actual binary source divisor. The common trace factor is removed
from the metric exactly once, before the old binary determinant bridge. -/
theorem binary_folded_joint_dvd
    (D rho J R S : Nat) (hD : 0 < D) (I : Nat)
    (hmin : ∀ f : Fin (R*S) → FoldSlot (ellipsePairs D rho) J,
      Function.Injective f →
      I ≤ ∑ i : Fin (R*S), fiveWeight 2 (f i).1.val) :
    (2 : Int)^(R*S+2*((∑ i : Fin (R*S),
      binaryNullBidirectionalExponent R S i)+I)) ∣
      (integerRectangularTraceGram (ellipsePairs D rho) D J R S).det := by
  let Q := ellipsePairs D rho
  let U := binaryNullBidirectionalBasisMatrix R S
  let a := binaryNullBidirectionalExponent R S
  obtain ⟨A,hA⟩ := original_folded_joint_factor D rho J R S 2 hD U a
    (fiveWeight 2) (binary_original_joint_jet_dvd D R S)
  rw [weightedGram_double_metric] at hA
  exact binary_joint_row_column_det_dvd
    (integerRectangularTraceGram Q D J R S) U A
    (fun c => foldHalfWeight D c.2) a
    (fun c => fiveWeight 2 c.1.val) I
    (binaryNullBidirectionalBasisMatrix_det R S) hA hmin

/-- Selection dual: a lower bound with no sorting or injection
enumeration. Each selected column pays lambda minus its deficit;
injectivity bounds the sum of deficits by the entire column universe. -/
theorem injection_threshold_bound {κ : Type*} [Fintype κ] [DecidableEq κ]
    (n : Nat) (w : κ → Nat) (lambda : Nat)
    (f : Fin n → κ) (hf : Function.Injective f) :
    n*lambda ≤ (∑ i : Fin n, w (f i)) +
      (∑ c : κ, (lambda-w c)) := by
  classical
  have hd : (∑ i : Fin n, (lambda-w (f i))) ≤
      ∑ c : κ, (lambda-w c) := by
    calc
      _ = ∑ c ∈ Finset.univ.image f, (lambda-w c) := by
        rw [Finset.sum_image hf.injOn]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  calc
    n*lambda = ∑ _i : Fin n, lambda := by simp
    _ ≤ ∑ i : Fin n, (w (f i)+(lambda-w (f i))) :=
      Finset.sum_le_sum (fun i _ => by omega)
    _ = (∑ i : Fin n, w (f i)) +
        (∑ i : Fin n, (lambda-w (f i))) := Finset.sum_add_distrib
    _ ≤ _ := Nat.add_le_add_left hd _

theorem injection_threshold_floor {κ : Type*} [Fintype κ] [DecidableEq κ]
    (n : Nat) (w : κ → Nat) (lambda : Nat)
    (f : Fin n → κ) (hf : Function.Injective f) :
    n*lambda-(∑ c : κ, (lambda-w c)) ≤ ∑ i : Fin n, w (f i) := by
  have h := injection_threshold_bound n w lambda f hf
  omega

end
end TenthDiscriminant.Phase407

#print axioms TenthDiscriminant.Phase407.folded_point_card
#print axioms TenthDiscriminant.Phase407.original_gram_eq_folded_columns
#print axioms TenthDiscriminant.Phase407.odd_folded_joint_dvd
#print axioms TenthDiscriminant.Phase407.binary_folded_joint_dvd
#print axioms TenthDiscriminant.Phase407.injection_threshold_floor
