import TenthDiscriminant.Phase521Graded
import TenthDiscriminant.Phase516Field

namespace TenthDiscriminant.Phase522
open Matrix Finset Phase515 Phase521 Polynomial
open Phase499 (jet)
open scoped Classical ComplexConjugate
noncomputable section
set_option maxHeartbeats 4000000
variable {R S : ℕ}

def features (P : Finset ℂ) (A : Matrix (Fin (R*S)) (Fin (R*S)) ℝ) :
    Matrix (Fin (R*S)) ((Fin S × P) × Bool) ℝ :=
  fun i c => Real.sqrt 2 * (if c.2 then (jet A i c.1.1 c.1.2).re else
    (jet A i c.1.1 c.1.2).im)

theorem factor (P : Finset ℂ) (A : Matrix (Fin (R*S)) (Fin (R*S)) ℝ) :
    gram (features P A) = A * rectangularTraceGram P S R S * A.transpose := by
  rw [rectangularTraceGram, traceGramMatrix_factorization]
  have split {ι : Type} [Fintype ι] (F : Matrix (Fin (R*S)) ι ℝ) :
      A * (F * F.transpose) * A.transpose = (A * F) * (A * F).transpose := by
    rw [← Matrix.mul_assoc A F, Matrix.mul_assoc (A * F), Matrix.transpose_mul]
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, mul_add, add_mul, split]
  ext i j
  simp only [gram, Matrix.mul_apply, transpose_apply, Matrix.add_apply]
  rw [Fintype.sum_prod_type, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro c _
  simp [features, jet, Complex.re_sum, Complex.im_sum, traceRealFeatures, traceImagFeatures]
  ring_nf
  <;> norm_num [Real.sq_sqrt] <;> ring

def weight (S k j : ℕ) := k-(S-1-j)

theorem cost (P : Finset ℂ) (k : ℕ) (hk : k ≤ S) :
    (∑ c : (Fin S × P) × Bool, weight S k c.1.1) = P.card*k*(k+1) := by
  have tri (n : ℕ) : 2 * (∑ j ∈ range n, (k-j)) =
      (min k n)*(2*k+1-min k n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,mul_add,ih]
      by_cases h : n < k
      · rw [min_eq_right h.le,min_eq_right h]
        have e : 2*k+1-n = (2*k+1-(n+1))+1 := by omega
        rw [e]
        nlinarith [show 2*k+1-(n+1)+2*n = 2*k+n by omega,
          show k-n+n = k by omega]
      · rw [min_eq_left (by omega : k ≤ n),min_eq_left (by omega : k ≤ n+1),
          Nat.sub_eq_zero_of_le (by omega : k ≤ n)]
        simp
  have ht := tri S
  rw [min_eq_left hk,show 2*k+1-k = k+1 by omega] at ht
  have rev : (∑ j : Fin S, weight S k j) = ∑ j ∈ range S, (k-j) := by
    rw [← Equiv.sum_comp (Fin.revPerm (n := S)) (fun j => weight S k j)]
    rw [← Fin.sum_univ_eq_sum_range (fun j => k-j)]
    apply sum_congr rfl
    intro j _
    change k-(S-1-(S-(j.val+1))) = k-j.val
    omega
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [sum_const,card_univ,Fintype.card_bool,Fintype.card_coe,smul_eq_mul,
    ← Finset.mul_sum,rev,ht]
  ring

theorem savings (R S k : ℕ) (hr : 28*S ≤ R) :
    (∑ i : Fin (R*S), if 8*S ≤ i.val/S then k else 0) = (R-8*S)*S*k := by
  have e (i : ℕ) : (if 8*S ≤ i/S then k else 0) =
      (if 8*S*S ≤ i then k else 0) := by
    by_cases h : S = 0
    · simp [h]
    · simp only [Nat.le_div_iff_mul_le (by omega : 0 < S)]
  simp_rw [e]
  rw [Fin.sum_univ_eq_sum_range (fun i => if 8*S*S ≤ i then k else 0)]
  have h := Nat.mul_le_mul_right S (show 8*S ≤ R by omega)
  rw [Nat.sub_mul]
  generalize R*S = n at h ⊢
  conv_lhs => rw [← Nat.add_sub_of_le h, sum_range_add]
  have lo : (∑ i ∈ range (8*S*S), if 8*S*S ≤ i then k else 0) = 0 :=
    sum_eq_zero fun i hi => if_neg (not_le.mpr (mem_range.mp hi))
  rw [lo]
  simp

private theorem eval_mono499 (r s j : Nat) (z : Complex) :
    ((derivative^[j]) (X^r*C (conj z)^s)).eval z = derivativeRow r s j z := by
  rw [← map_pow,mul_comm,iterate_derivative_C_mul,iterate_derivative_X_pow_eq_C_mul]
  simp only [eval_mul,eval_C,eval_pow,eval_X]
  by_cases hj : j ≤ r
  · simp [derivativeRow,hj]
    push_cast
    ring
  · have hz : (r.descFactorial j : Complex)=0 := by
      rw [Nat.descFactorial_of_lt (by omega)]
      norm_num
    simp [derivativeRow,hj,hz]

theorem scaled_square (P : Finset ℂ) (A : Matrix (Fin (R*S)) (Fin (R*S)) ℝ)
    (k : ℕ) (i : Fin (R*S)) :
    (∑ c, (features P A i c / 7^weight S k c.1.1)^2) =
      2 * ∑ c : Fin S × P, (‖jet A i c.1 c.2‖ / 7^weight S k c.1)^2 := by
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  apply sum_congr rfl
  intro c _
  simp only [Fintype.sum_bool,features, ↓reduceIte, Bool.false_eq_true, div_pow,
    mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  ring

theorem assembly (R S rho : ℕ) (Q : Finset (ℤ × ℤ)) (D : ℕ) (hD : 0 < D)
    (hR : 28*S ≤ R) (hS : 7800000 ≤ S) (hrho : 1000 ≤ rho)
    (hrat : 64*rho ≤ 17*S) (hcard : 2*(R-1)+(S-1) < Q.card)
    (hbound : ∀ q ∈ Q, ‖pairEval D q‖ ≤ rho) (count : Q.card ≤ 58*S) :
    Real.log ((integerRectangularTraceGram Q D S R S).det : ℝ) +
      (17/10:ℝ)*S^3*Real.log 49 ≤
      ∑ i : Fin (R*S), Real.log (2*(Q.card : ℝ)*S*
        (if enabled S (i.val/S) (i.val%S) then (envelope rho S (pick S (i.val%S) (bandNo S (i.val/S) (i.val%S))) (i.val/S) (i.val%S))^2
         else Phase484.rowSquareBound rho S (i.val/S) (i.val%S))) := by
  let active := fun i : Fin (R*S) => enabled S (i.val/S) (i.val%S)
  have hv (i : Fin (R*S)) (h : active i) := valid_band S _ _ (by omega) h
  have valid (i : Fin (R*S)) (h : active i) : S-1+i.val%S ≤ i.val/S := by
    have := hv i h
    omega
  have hs : 3*rho ≤ S := by omega
  let P := Q.image (pairEval D)
  let A := mixed R S rho active
  let H := A * rectangularTraceGram P S R S * A.transpose
  have hc : P.card = Q.card := Finset.card_image_of_injective _
    (show Function.Injective (pairEval D) from latticePoint_injective D hD)
  have hP : ∀ z ∈ P, ‖z‖ ≤ (rho : ℝ) := by
    intro z hz
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz
    exact hbound q hq
  have ha : A.det = 1 := mixed_det R S rho active valid
  have hu : IsUnit A := (Matrix.isUnit_iff_isUnit_det _).mpr (ha.symm ▸ isUnit_one)
  have hp : H.PosDef := by
    have hg := rectangularTraceGram_posDef_of_point_count P S R S (by omega) (by omega)
      le_rfl (hc.symm ▸ hcard)
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hg.mul_mul_conjTranspose_same (Matrix.vecMul_injective_iff_isUnit.mpr hu)
  have hd (i : Fin (R*S)) : 0 < H i i := real_posDef_diagonal_pos _ H hp i
  have he : H.det = ((integerRectangularTraceGram Q D S R S).det : ℝ) := by
    dsimp only [H,P]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, ha, one_mul, mul_one,
      ← integerRectangularTraceGram_cast Q D S R S hD]
    exact ((Int.castRingHom ℝ).map_det _).symm
  let B := fun i : Fin (R*S) => 2*(Q.card : ℝ)*S*
    (if active i then (envelope rho S (pick S (i.val%S) (bandNo S (i.val/S) (i.val%S))) (i.val/S) (i.val%S))^2
     else Phase484.rowSquareBound rho S (i.val/S) (i.val%S))
  have old (i : Fin (R*S)) : H i i ≤ B i := by
    unfold B
    by_cases hi : active i
    · rw [if_pos hi]
      have h := active_diagonal R S rho active valid P hP (by omega) hs i hi
        _ hi.1 hi.2 rfl hrho (hv i hi)
      rw [hc] at h
      exact h
    · rw [if_neg hi]
      exact (inactive_diagonal R S rho active Q D hD i hi).trans_le
        (Phase484.actual_diagonal_515 Q D R S rho hrho hS (by omega) hbound i)
  let k := S/6
  let w := fun c : (Fin S × P) × Bool => weight S k c.1.1
  let g := fun i : Fin (R*S) => if 8*S ≤ i.val/S then k else 0
  have scaled (i : Fin (R*S)) :
      (∑ c, (features P A i c / 7^w c)^2) ≤ B i / 49^g i := by
    unfold w g
    rw [scaled_square]
    by_cases high : 8*S ≤ i.val/S
    · have hi : active i := by
        unfold active enabled bandNo Phase499.indexOfRow
        exact ⟨lt_min (by decide) (Nat.div_pos (by have := Nat.mod_lt i.val (by omega : 0 < S); omega) (by omega)), min_le_left _ _⟩
      unfold B
      rw [if_pos high, if_pos hi]
      let E := envelope rho S (pick S (i.val%S) (bandNo S (i.val/S) (i.val%S))) (i.val/S) (i.val%S)
      calc
        _ ≤ 2 * ∑ _c : Fin S × P, (E / 7^k)^2 := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply sum_le_sum
          intro c _
          apply pow_le_pow_left₀ (by positivity)
          have h := graded_jet S (i.val/S) (i.val%S) rho k c.1 hS
            (Nat.mod_lt i.val (by omega)) hrat hrho high c.1.isLt c.2 (hP _ c.2.property)
          dsimp only at h
          rw [← Phase514.jet_action R S (S-1)
            (Phase514.coeff (pick S (i.val%S) (bandNo S (i.val/S) (i.val%S))) (i.val%S) rho)
            active valid i hi (conj (c.2 : ℂ)) (c.2 : ℂ) c.1] at h
          simpa only [A,jet,mixed,if_pos hi,eval_mono499,weight,E] using h
        _ = _ := by
          have sq7 : ((7:ℝ)^k)^2 = 49^k := by
            rw [← pow_mul,Nat.mul_comm k 2,pow_mul]
            norm_num
          simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,
            nsmul_eq_mul,Nat.cast_mul,hc,div_pow,sq7,E]
          ring
    · rw [if_neg high,pow_zero,div_one]
      refine le_trans ?_ (old i)
      unfold H
      rw [Phase499.diagonal]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply sum_le_sum
      intro c _
      exact pow_le_pow_left₀ (by positivity)
        (div_le_self (norm_nonneg _) (one_le_pow₀ (by norm_num))) _
  have bound := graded_bound (features P A) w (fun i => B i / 49^g i) scaled
  rw [factor] at bound
  change H.det ≤ _ at bound
  have hl := Real.log_le_log hp.det_pos bound
  have pos (i) := (hd i).trans_le (old i)
  have pn (i) : 0 < B i / 49^g i := div_pos (pos i) (by positivity)
  rw [he, Real.log_mul (by positivity) (prod_pos (fun i _ => pn i)).ne',Real.log_pow,
    Real.log_prod _ _ (fun i _ => (pn i).ne')] at hl
  have ld (i) : Real.log (B i / 49^g i) = Real.log (B i) - (g i:ℝ)*Real.log 49 := by
    rw [Real.log_div (pos i).ne' (by positivity),Real.log_pow]
  simp_rw [ld] at hl
  rw [sum_sub_distrib,← sum_mul,← Nat.cast_sum] at hl
  unfold g w at hl
  rw [cost P k (by unfold k; omega),hc,savings R S k hR] at hl
  have hn : 20*S^2 ≤ (R-8*S)*S := by
    nlinarith only [Nat.mul_le_mul_right S (show 20*S ≤ R-8*S by omega)]
  have hb : (17:ℝ)*S^3 + 10*Q.card*k*((k:ℝ)+1) ≤ 10*(((R-8*S)*S:ℕ):ℝ)* (k:ℝ) := by
    exact_mod_cast budget S k _ _ hS rfl hn count
  have hh := mul_le_mul_of_nonneg_right hb (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 49))
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] at hl hh
  change _ ≤ ∑ i, Real.log (B i)
  linarith only [hl,hh]

open FirstCertificate

theorem credit (R S : ℕ) (hS : 0 < S)
    (hK : (R : ℝ) ≤ (28000004/1000000 : ℝ)*S) :
    (843/100000:ℝ)*comparisonScale R S ≤ (17/10:ℝ)*S^3*Real.log 49 := by
  have hc : checkPositiveLogBounds 8 49 5 (389/100) 4 = true := by
    norm_num [checkPositiveLogBounds, binaryLogLowerRat,
      binaryLogUpperRat, oddLogPrefixRat, oddLogRemainderRat, Finset.sum_range_succ]
  have h := checkPositiveLogBounds_sound 8 49 5 (389/100) 4 hc
  norm_num at h
  have hl : (389/100:ℝ) ≤ Real.log 49 := by linarith only [h.1]
  have hu := pow_le_pow_left₀ (Nat.cast_nonneg R) hK 2
  unfold comparisonScale
  nlinarith only [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg S),
    mul_le_mul_of_nonneg_left hl (show 0 ≤ (S:ℝ)^3 by positivity),
    show 0 ≤ (S:ℝ)^3 by positivity]

theorem ceiling (D : Nat) (hD : 873600000 ≤ D) (hmax : D < 895745041) :
    Phase516.originalSourceValue D ≤
      (89/112 : Real)*Real.log D-104732/100000-133250/1000000 := by
  unfold Phase516.originalSourceValue
  obtain ⟨hs,hr,h28,hK,hrho,hrhoS⟩ := Phase516.stronger_dimensions_873600000 D hD
  have hD0 : 0 < D := by omega
  have hcount := Phase516.count_capacity_873600000 D hD hmax
  have hcard : 2*(Tuned.R D-1)+(Phase485.S28 D-1) <
      (ellipsePairs D (Phase516.radius516 D)).card := by omega
  have hRrho := (Phase516.radius_guards_873600000 D hD).2
  have hn := ellipsePairs_card_le_padded_upper_count D D (Phase516.radius516 D)
    (ellipseVerticalBound D (Phase516.radius516 D)) hD0 le_rfl le_rfl
  have hn' := hn.trans (Phase516.count_le_873600000 D hD)
  have hnpos : 0 < 4*(D : Real) := by
    have hDpos : (0 : Real) < D := by exact_mod_cast hD0
    positivity
  have hbound (q : Int × Int) (hq : q ∈ ellipsePairs D (Phase516.radius516 D)) :
      ‖pairEval D q‖ ≤ Phase516.radius516 D := by
    apply ellipsePoint_norm_le D (Phase516.radius516 D) hD0
    exact Finset.mem_image.mpr ⟨q,hq,rfl⟩
  have count : (ellipsePairs D (Phase516.radius516 D)).card ≤ 58*Phase485.S28 D := by
    have hu := hn.trans (Phase516.count_le_sharp_873600000 D hD)
    have hd : D ≤ 112*Phase485.S28 D+111 := by
      unfold Phase485.S28 Tuned.R envelopeR
      omega
    have hd' : (D:ℝ) ≤ 112*Phase485.S28 D+111 := by exact_mod_cast hd
    have hs' : (7800000:ℝ) ≤ Phase485.S28 D := by exact_mod_cast hs
    have h : ((ellipsePairs D (Phase516.radius516 D)).card:ℝ) ≤ 58*Phase485.S28 D := by
      linarith only [hu,hd',hs']
    exact_mod_cast h
  have hx := (assembly _ _ _ _ D hD0 h28 hs hrho hrhoS hcard hbound count).trans
    (compare_sections _ _ _ _ hs hrho (by omega) hcard)
  have hu := normalized_of_corrected_sum _ _ _ _ _ hs h28 hK hrho hrhoS hRrho hcard hnpos hn' _ hx
  have hscale := comparisonScale_pos (Tuned.R D) (Phase485.S28 D) (by omega) (by omega)
  have hgain := (le_div_iff₀ hscale).mpr (credit _ _ (by omega) hK)
  rw [add_div] at hu
  linarith only [hu,hgain,Phase516.normalized_upper_873600000 D hD]

end
end TenthDiscriminant.Phase522
#print axioms TenthDiscriminant.Phase522.factor
#print axioms TenthDiscriminant.Phase522.cost
#print axioms TenthDiscriminant.Phase522.savings
#print axioms TenthDiscriminant.Phase522.scaled_square
#print axioms TenthDiscriminant.Phase522.assembly
#print axioms TenthDiscriminant.Phase522.credit
#print axioms TenthDiscriminant.Phase522.ceiling
