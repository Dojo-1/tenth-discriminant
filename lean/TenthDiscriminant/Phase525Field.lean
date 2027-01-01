import TenthDiscriminant.Phase524Field
import TenthDiscriminant.Phase525Arithmetic
import TenthDiscriminant.Phase525Domain

namespace TenthDiscriminant.Phase525
open FirstCertificate
open scoped BigOperators Classical
set_option autoImplicit false
noncomputable section

/-- Both sides of the argument estimate this same number. We take the log
of the original integer Gram determinant and divide by the comparison scale. -/
def originalSourceValue (D : Nat) : Real :=
  Real.log ((integerRectangularTraceGram
    (ellipsePairs D (Phase525.radius525 D)) D
    (Phase485.S28 D) (Tuned.R D) (Phase485.S28 D)).det : Real) /
      comparisonScale (Tuned.R D) (Phase485.S28 D)

/-- The continuous quadratic 20x - 57.6x² is maximized at 25/144.
The linear inequalities absorb the floor and the restoration term M*k. -/
theorem budget (S k N M : ℕ) (hs : 7470000 ≤ S) (hk : k = 25*S/144)
    (rowsHigh : 20*S^2 ≤ N) (points : 5*M ≤ 288*S) :
    17360*S^3 + 10000*M*k*(k+1) ≤ 10000*N*k := by
  have e : 99999*S + 576000*(k+1) ≤ 200000*S := by omega
  have g : 17360*S ≤ 99999*k := by omega
  have l := Nat.mul_le_mul_right (S^2) g
  have u := Nat.mul_le_mul_right (S*k) e
  have v := Nat.mul_le_mul_right k rowsHigh
  have w := Nat.mul_le_mul_right (k*(k+1)) points
  nlinarith only [l,u,v,w]

theorem assembly (R S rho : ℕ) (Q : Finset (ℤ × ℤ)) (D : ℕ) (hD : 0 < D)
    (hR : 28*S ≤ R) (hS : 7470000 ≤ S) (hrho : 1000 ≤ rho)
    (hrat : 64*rho ≤ 17*S) (hcard : 2*(R-1)+(S-1) < Q.card)
    (hbound : ∀ q ∈ Q, ‖pairEval D q‖ ≤ rho) (count : 5*Q.card ≤ 288*S) :
    Real.log ((integerRectangularTraceGram Q D S R S).det : ℝ) +
      (1736/1000:ℝ)*S^3*Real.log 49 ≤
      ∑ i : Fin (R*S), Real.log (2*(Q.card : ℝ)*S*
        (if Phase515.enabled S (i.val/S) (i.val%S) then (Phase515.envelope rho S (Phase515.pick S (i.val%S) (Phase515.bandNo S (i.val/S) (i.val%S))) (i.val/S) (i.val%S))^2
         else Phase484.rowSquareBound rho S (i.val/S) (i.val%S))) := by
  let k := 25*S/144
  apply Phase522.assembly_with_budget R S rho Q D hD hR hS hrho hrat hcard hbound k (by unfold k; omega) (1736/1000)
  have hn : 20*S^2 ≤ (R-8*S)*S := by
    nlinarith only [Nat.mul_le_mul_right S (show 20*S ≤ R-8*S by omega)]
  have hb : (17360:ℝ)*S^3 + 10000*Q.card*k*((k:ℝ)+1) ≤ 10000*(((R-8*S)*S:ℕ):ℝ)* (k:ℝ) := by
    exact_mod_cast budget S k _ _ hS rfl hn count
  linarith only [hb]

theorem credit (R S : ℕ) (hS : 0 < S)
    (hK : (R : ℝ) ≤ (28000004/1000000 : ℝ)*S) :
    (861/100000:ℝ)*comparisonScale R S ≤ (1736/1000:ℝ)*S^3*Real.log 49 := by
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

theorem ceiling (D : Nat) (hD : 837000000 ≤ D) (hmax : D < 841000000) :
    Phase525.originalSourceValue D ≤
      (89/112 : Real)*Real.log D-104741/100000-133430/1000000 := by
  unfold Phase525.originalSourceValue
  obtain ⟨hs,hr,h28,hK,hrho,hrhoS⟩ := Phase525.stronger_dimensions_837000000 D hD
  have hD0 : 0 < D := by omega
  have hcount := Phase525.count_capacity_837000000 D hD hmax
  have hcard : 2*(Tuned.R D-1)+(Phase485.S28 D-1) <
      (ellipsePairs D (Phase525.radius525 D)).card := by omega
  have hRrho := (Phase525.radius_guards_837000000 D hD).2
  have hn := ellipsePairs_card_le_padded_upper_count D D (Phase525.radius525 D)
    (ellipseVerticalBound D (Phase525.radius525 D)) hD0 le_rfl le_rfl
  have hn' := hn.trans (Phase525.count_le_837000000 D hD)
  have hnpos : 0 < 4*(D : Real) := by
    have hDpos : (0 : Real) < D := by exact_mod_cast hD0
    positivity
  have hbound (q : Int × Int) (hq : q ∈ ellipsePairs D (Phase525.radius525 D)) :
      ‖pairEval D q‖ ≤ Phase525.radius525 D := by
    apply ellipsePoint_norm_le D (Phase525.radius525 D) hD0
    exact Finset.mem_image.mpr ⟨q,hq,rfl⟩
  have count : 5*(ellipsePairs D (Phase525.radius525 D)).card ≤ 288*Phase485.S28 D := by
    have hu := hn.trans (Phase525.count_le_sharp_837000000 D hD)
    have hd : D ≤ 112*Phase485.S28 D+111 := by
      unfold Phase485.S28 Tuned.R envelopeR
      omega
    have hd' : (D:ℝ) ≤ 112*Phase485.S28 D+111 := by exact_mod_cast hd
    have hs' : (7470000:ℝ) ≤ Phase485.S28 D := by exact_mod_cast hs
    have h : 5*((ellipsePairs D (Phase525.radius525 D)).card:ℝ) ≤ 288*Phase485.S28 D := by
      linarith only [hu,hd',hs']
    exact_mod_cast h
  have hx := (assembly _ _ _ _ D hD0 h28 hs hrho hrhoS hcard hbound count).trans
    (Phase515.compare_sections_523 _ _ _ _ hs hrho (by omega) hcard)
  have hu := Phase515.normalized_of_corrected_sum_523 _ _ _ _ _ hs h28 hK hrho hrhoS hRrho hcard hnpos hn' _ hx
  have hscale := comparisonScale_pos (Tuned.R D) (Phase485.S28 D) (by omega) (by omega)
  have hgain := (le_div_iff₀ hscale).mpr (credit _ _ (by omega) hK)
  rw [add_div] at hu
  linarith only [hu,hgain,Phase525.normalized_upper_837000000 D hD]

/-- Class number one would force the determinant to be large by divisibility. -/
theorem original_source_corrected_lower_837000000
    (D : Nat) (hD : 837000000 ≤ D) (hmax : D < 841000000)
    [Fact ((D : Int)%4=3)] (hsq : Squarefree D)
    (hc : NumberField.classNumber (QuadraticField (((D : Int)+1)/4)) = 1) :
    (999997/1000000 : Real)*Real.log D-593066/100000+
      9189/100000+22793/100000+693147/4000000+
      16812/1000000+12519/1000000+8370/1000000 ≤ originalSourceValue D := by
  unfold originalSourceValue
  obtain ⟨hs,hr,h28,hK,hrho,hrhoS⟩ := Phase525.stronger_dimensions_837000000 D hD
  have hcount := Phase525.count_capacity_837000000 D hD hmax
  have hC : 0 < (ellipsePairs D (Phase525.radius525 D)).card := by omega
  have hRC : Tuned.R D ≤ (ellipsePairs D (Phase525.radius525 D)).card := by omega
  have hselect := Nat.mul_le_mul_right (Phase485.S28 D) hRC
  have hpositive := Phase525.gram_pos_837000000 D hD hmax
  have hlogR := (Phase525.log_R_bounds_sharp_837000000 D hD).1
  have hlogD := Phase525.log_floor_from_837000000 D hD
  have hlog : 2 ≤ Real.log (Tuned.R D) := by linarith only [hlogR,hlogD]
  have hn := ellipsePairs_card_le_padded_upper_count D D (radius525 D)
    (ellipseVerticalBound D (radius525 D)) (by omega) le_rfl le_rfl
  have hb := hn.trans (count_le_sharp_837000000 D hD)
  have hcNat : 1000*(ellipsePairs D (radius525 D)).card ≤ 514*D := by
    have hh : 1000*((ellipsePairs D (radius525 D)).card : Real) ≤ 514*(D : Real) := by
      linarith only [hb]
    exact_mod_cast hh
  have hfloor : D ≤ 112*Phase485.S28 D+111 := by
    change D ≤ 112*(D/4/28)+111
    omega
  have hCS : 5*(ellipsePairs D (radius525 D)).card ≤ 288*Phase485.S28 D := by omega
  have hsource := Phase525.original_source_lower D (Phase525.radius525 D)
    (Tuned.R D) (Phase485.S28 D) hsq hc (by omega)
    (Tuned.strict_inertness D) hr hs h28 hK hlog hC hselect hCS hpositive
  have htwo := Phase408.log_two_sharp.1
  linarith only [hsource,hlogR,htwo]


/-- The two affine functions below take the natural logarithm of D as input.
The final subtraction is the saving from the Gram estimate. -/
def geometricCeiling (logD : ℝ) : ℝ :=
  (89/112 : ℝ) * logD - 104741/100000 - 133430/1000000

/-- This lower bound is available under the class number one hypothesis. -/
def arithmeticFloor (logD : ℝ) : ℝ :=
  (999997/1000000 : ℝ) * logD - 593066/100000 +
    9189/100000 + 22793/100000 + 693147/4000000 +
    16812/1000000 + 12519/1000000 + 8370/1000000

/-- The arithmetic line has the larger slope. Even at our conservative
lower estimate for log (837000000), it clears the geometric line by 0.00005. -/
theorem scalar_separation (logD : ℝ) (hlog : (2054530/100000 : ℝ) ≤ logD) :
    geometricCeiling logD + 5/100000 ≤ arithmeticFloor logD := by
  unfold geometricCeiling arithmeticFloor
  linarith only [hlog]

/-- Phase 524 handles D ≥ 841000000. In the remaining interval the two
estimates would put the same determinant on opposite sides of a gap. -/
theorem odd_large_classNumber_ne_one_837000000
    (D : Nat) (hD : 837000000 ≤ D)
    [Fact ((D : Int)%4=3)] (hsq : Squarefree D) :
    NumberField.classNumber
      (QuadraticField (((D : Int)+1)/4)) ≠ 1 := by
  -- Split at the previous cutoff before choosing the new ellipse.
  by_cases hmax : D < 841000000
  case neg => exact Phase524.odd_large_classNumber_ne_one_841000000 D (by omega) hsq
  intro hc
  have hupper := Phase525.ceiling D (by omega) hmax
  have hlower := Phase525.original_source_corrected_lower_837000000 D (by omega) hmax hsq hc
  have overlap : arithmeticFloor (Real.log D) ≤ geometricCeiling (Real.log D) :=
    hlower.trans hupper
  have gap := scalar_separation (Real.log D) (log_floor_from_837000000 D hD)
  linarith only [overlap, gap]

/-- Preserve the original odd/even maximal-order chart split. -/
theorem imaginaryQuadratic_large_classNumber_ne_one_837000000
    (d : Nat) [Fact (0 < d)] (hsq : Squarefree d)
    (hd : 837000000 ≤ d) :
    NumberField.classNumber (ImaginaryQuadraticField d) ≠ 1 := by
  rcases squarefree_mod_four_cases d hsq with ho | he
  · letI : Fact ((d : Int)%4=3) := ⟨ho⟩
    intro hc
    have hh := classNumber_one_of_field_equiv _ _
      (quadraticChartEquiv d) hc
    exact odd_large_classNumber_ne_one_837000000 d hd hsq hh
  · letI : Fact ((d : Int)%4=1 ∨ (d : Int)%4=2) := ⟨he⟩
    exact even_classNumber_ne_one d hsq (by omega)

/-- Bound on the ACTUAL absolute field discriminant, not on a
source-parameter or determinant substituted for that field invariant. -/
theorem imaginaryQuadratic_classNumber_one_discriminant_bound_837000000
    (d : Nat) [Fact (0 < d)] (hsq : Squarefree d)
    (hc : NumberField.classNumber (ImaginaryQuadraticField d)=1) :
    (NumberField.discr (ImaginaryQuadraticField d)).natAbs <
      837000000 := by
  -- The field discriminant can be four times the squarefree parameter.
  -- In that case the earlier even-discriminant theorem leaves only d = 1 or 2.
  have hrad : d < 837000000 := by
    by_contra h
    exact imaginaryQuadratic_large_classNumber_ne_one_837000000 d hsq
      (by omega) hc
  rw [imaginaryQuadratic_discr_natAbs d hsq]
  rcases squarefree_mod_four_cases d hsq with ho | he
  · simpa [absoluteDiscriminantParameter,ho] using hrad
  · letI : Fact ((d : Int)%4=1 ∨ (d : Int)%4=2) := ⟨he⟩
    have hn := even_classNumber_one_only_one_or_two d hsq hc
    have hnot : ¬ (d : Int)%4=3 := by omega
    simp only [absoluteDiscriminantParameter,if_neg hnot]
    omega

/-- Research-target actual-field statement; depends solely on the source
comparison and the existing maximal-order equivalence transport,
not on the classification of nine Heegner discriminants. -/
theorem totallyComplex_degree_two_classNumber_one_discriminant_bound_837000000
    (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyComplex K]
    (hdegree : Module.finrank Rat K = 2)
    (hc : NumberField.classNumber K = 1) :
    (NumberField.discr K).natAbs < 837000000 := by
  obtain ⟨d,hd,hsq,a,ha⟩ :=
    exists_squarefree_root_of_totallyComplex_degree_two K hdegree
  letI : Fact (0<d) := ⟨hd⟩
  let e := imaginaryQuadraticEquivOfRoot d K a ha hdegree
  have hcan := classNumber_one_of_field_equiv K
    (ImaginaryQuadraticField d) e.symm hc
  rw [NumberField.discr_eq_discr_of_algEquiv K e.symm]
  exact imaginaryQuadratic_classNumber_one_discriminant_bound_837000000
    d hsq hcan


end
end TenthDiscriminant.Phase525
#print axioms TenthDiscriminant.Phase525.pointCheck
#print axioms TenthDiscriminant.Phase525.chord_total
#print axioms TenthDiscriminant.Phase525.count_capacity_837000000
#print axioms TenthDiscriminant.Phase525.stronger_dimensions_837000000
#print axioms TenthDiscriminant.Phase525.normalized_upper_837000000
#print axioms TenthDiscriminant.Phase525.ceiling
#print axioms TenthDiscriminant.Phase525.original_source_corrected_lower_837000000
#print axioms TenthDiscriminant.Phase525.scalar_separation
#print axioms TenthDiscriminant.Phase525.odd_large_classNumber_ne_one_837000000
#print axioms TenthDiscriminant.Phase525.imaginaryQuadratic_large_classNumber_ne_one_837000000
#print axioms TenthDiscriminant.Phase525.imaginaryQuadratic_classNumber_one_discriminant_bound_837000000
#print axioms TenthDiscriminant.Phase525.totallyComplex_degree_two_classNumber_one_discriminant_bound_837000000
#print axioms TenthDiscriminant.Phase525.normalized_extraMass_lower
#print axioms TenthDiscriminant.Phase525.normalized_horizontal_lower
#print axioms TenthDiscriminant.Phase525.original_source_lower
#print axioms TenthDiscriminant.Phase525.budget
#print axioms TenthDiscriminant.Phase525.assembly
#print axioms TenthDiscriminant.Phase525.credit
