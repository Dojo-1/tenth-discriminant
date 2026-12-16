import TenthDiscriminant.Phase451Field246Candidate
import TenthDiscriminant.EllipseCellArea
import TenthDiscriminant.EllipseUpperCount

/-! Phase458: outward cells cover the entire disk, paying only explicit
axis multiplicities. This is a local geometric candidate independent of
the new 200-radius field theorem. -/
namespace TenthDiscriminant.Phase458
open MeasureTheory
open scoped BigOperators Classical
set_option autoImplicit false
noncomputable section

def outwardLower (x : Int) : Real := if 0 < x then x else (x : Real)-1
def outwardUpper (x : Int) : Real := if x < 0 then x else (x : Real)+1

def outwardWeight (p : Int × Int) : Nat :=
  1+(if p.1=0 then 1 else 0)+(if p.2=0 then 1 else 0)+
    (if p.1=0 ∧ p.2=0 then 1 else 0)

theorem outward_width (x : Int) :
    outwardUpper x-outwardLower x = 1+(if x=0 then (1 : Real) else 0) := by
  by_cases hp : 0 < x
  · have hn : ¬ x < 0 := by omega
    have hz : x ≠ 0 := by omega
    simp [outwardUpper,outwardLower,hp,hn,hz]
  · by_cases hn : x < 0
    · have hz : x ≠ 0 := by omega
      simp [outwardUpper,outwardLower,hp,hn,hz]
    · have hz : x=0 := by omega
      subst x
      norm_num [outwardUpper,outwardLower]

/-- Truncating toward zero gives a covering coordinate whose square
does not exceed the actual coordinate square. -/
theorem coordinate_cover (t : Real) :
    ∃ x : Int, outwardLower x ≤ t ∧ t ≤ outwardUpper x ∧ (x : Real)^2 ≤ t^2 := by
  by_cases ht : 0 ≤ t
  · let x : Int := ⌊t⌋
    have hx : 0 ≤ x := Int.floor_nonneg.mpr ht
    have hlo : (x : Real) ≤ t := Int.floor_le t
    have hhi : t < (x : Real)+1 := Int.lt_floor_add_one t
    have hxR : (0 : Real) ≤ x := by exact_mod_cast hx
    refine ⟨x,?_,?_,pow_le_pow_left₀ hxR hlo 2⟩
    · unfold outwardLower
      split_ifs <;> linarith
    · simp only [outwardUpper,if_neg (show ¬ x < 0 by omega)]
      exact hhi.le
  · let u : Int := ⌊-t⌋
    have hu : 0 ≤ u := Int.floor_nonneg.mpr (by linarith)
    have hlo : (u : Real) ≤ -t := Int.floor_le (-t)
    have hhi : -t < (u : Real)+1 := Int.lt_floor_add_one (-t)
    have huR : (0 : Real) ≤ u := by exact_mod_cast hu
    have hs := pow_le_pow_left₀ huR hlo 2
    refine ⟨-u,?_,?_,?_⟩
    · simp only [outwardLower,if_neg (show ¬ 0 < -u by omega),Int.cast_neg]
      linarith
    · unfold outwardUpper
      push_cast
      split_ifs <;> linarith
    · simpa only [Int.cast_neg,neg_sq] using hs

def outwardCell (D : Nat) (p : Int × Int) : Set Complex :=
  Complex.measurableEquivRealProd ⁻¹'
    (Set.Icc (outwardLower p.1) (outwardUpper p.1) ×ˢ
      Set.Icc (Real.sqrt D*outwardLower p.2) (Real.sqrt D*outwardUpper p.2))

theorem mem_outwardCell_iff (D : Nat) (p : Int × Int) (z : Complex) :
    z ∈ outwardCell D p ↔
      outwardLower p.1 ≤ z.re ∧ z.re ≤ outwardUpper p.1 ∧
        Real.sqrt D*outwardLower p.2 ≤ z.im ∧
        z.im ≤ Real.sqrt D*outwardUpper p.2 := by
  simp only [outwardCell,Set.mem_preimage,Complex.measurableEquivRealProd_apply,
    Set.mem_prod,Set.mem_Icc]
  tauto

theorem volume_outwardCell (D : Nat) (p : Int × Int) :
    volume (outwardCell D p) =
      ENNReal.ofReal ((outwardWeight p : Real)*Real.sqrt D) := by
  rw [outwardCell,
    Complex.volume_preserving_equiv_real_prod.measure_preimage
      (MeasurableSet.prod measurableSet_Icc measurableSet_Icc).nullMeasurableSet,
    Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,Real.volume_Icc]
  have hy : Real.sqrt D*outwardUpper p.2-Real.sqrt D*outwardLower p.2 =
      Real.sqrt D*(1+(if p.2=0 then (1 : Real) else 0)) := by
    rw [← mul_sub,outward_width]
  have hw : 0 ≤ outwardUpper p.1-outwardLower p.1 := by
    rw [outward_width]
    split_ifs <;> norm_num
  rw [← ENNReal.ofReal_mul hw,outward_width,hy]
  apply congrArg ENNReal.ofReal
  unfold outwardWeight
  by_cases hx : p.1=0 <;> by_cases hy0 : p.2=0 <;>
    norm_num [hx,hy0] <;> ring

/-- Cover the original disk, not a smaller disk with a half-diagonal
radius debt. The axis enlargement is accounted for in the area sum. -/
theorem disk_subset_outwardCells (D rho : Nat) (hD : 0 < D) :
    Metric.closedBall (0 : Complex) (rho : Real) ⊆
      ⋃ p ∈ ellipsePairs D rho,outwardCell D p := by
  intro z hz
  have hs : 0 < Real.sqrt (D : Real) := Real.sqrt_pos.2 (by exact_mod_cast hD)
  obtain ⟨x,hxl,hxu,hxs⟩ := coordinate_cover z.re
  obtain ⟨y,hyl,hyu,hys⟩ := coordinate_cover (z.im/Real.sqrt D)
  have hyD : (D : Real)*(y : Real)^2 ≤ z.im^2 := by
    have hm := mul_le_mul_of_nonneg_left hys (sq_nonneg (Real.sqrt (D : Real)))
    rw [Real.sq_sqrt (by positivity : (0 : Real) ≤ D)] at hm
    have he : (D : Real)*(z.im/Real.sqrt D)^2 = z.im^2 := by
      rw [div_pow,Real.sq_sqrt (by positivity : (0 : Real) ≤ D)]
      field_simp [show (D : Real) ≠ 0 by positivity]
    linarith only [hm,he]
  have hn : ‖z‖ ≤ (rho : Real) := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using hz
  have hn2 := pow_le_pow_left₀ (norm_nonneg z) hn 2
  rw [Complex.sq_norm,Complex.normSq_apply] at hn2
  have hxy : (x : Real)^2+(D : Real)*(y : Real)^2 ≤ (rho : Real)^2 := by
    nlinarith only [hn2,hxs,hyD]
  have hp : (x,y) ∈ ellipsePairs D rho :=
    (mem_ellipsePairs_iff D rho hD x y).2 (by exact_mod_cast hxy)
  refine Set.mem_iUnion.2 ⟨(x,y),Set.mem_iUnion.2 ⟨hp,?_⟩⟩
  apply (mem_outwardCell_iff D (x,y) z).2
  exact ⟨hxl,hxu,by simpa only [mul_comm] using (le_div_iff₀ hs).1 hyl,
    by simpa only [mul_comm] using (div_le_iff₀ hs).1 hyu⟩

private theorem indicator_sum (Q : Finset (Int × Int)) (P : Int × Int → Prop)
    [DecidablePred P] :
    (∑ p ∈ Q,if P p then (1 : Nat) else 0) = (Q.filter P).card := by
  rw [← Finset.sum_filter]
  simp

/-- Axis cells cost two units, the origin costs four. This bound counts
each extra contribution exactly once, including the origin overlap. -/
theorem weight_sum_upper (D rho : Nat) (hD : 0 < D) :
    (∑ p ∈ ellipsePairs D rho,outwardWeight p) ≤
      (ellipsePairs D rho).card+2*rho+2*ellipseVerticalBound D rho+3 := by
  let Q := ellipsePairs D rho
  let Y := ellipseVerticalBound D rho
  have hx : Q.filter (fun p => p.1=0) ⊆ verticalAxisBox Y := by
    intro p hp
    obtain ⟨hpQ,hp0⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_product.mpr ⟨by simp [hp0],
      Finset.mem_Icc.mpr (ellipse_pair_y_bounds D rho hD p hpQ)⟩
  have hy : Q.filter (fun p => p.2=0) ⊆
      (Finset.Icc (-(rho : Int)) (rho : Int)).product {0} := by
    intro p hp
    obtain ⟨hpQ,hp0⟩ := Finset.mem_filter.mp hp
    have hb := Finset.mem_product.mp (Finset.mem_filter.mp hpQ).1
    exact Finset.mem_product.mpr ⟨hb.1,by simp [hp0]⟩
  have hz : Q.filter (fun p => p.1=0 ∧ p.2=0) ⊆ {(0,0)} := by
    intro p hp
    have h := (Finset.mem_filter.mp hp).2
    rcases p with ⟨x,y⟩
    simp only [Prod.fst,Prod.snd] at h
    simp [h.1,h.2]
  have hxc := Finset.card_le_card hx
  rw [verticalAxisBox_card] at hxc
  have hyc := Finset.card_le_card hy
  rw [Finset.product_eq_sprod,Finset.card_product,Finset.card_singleton,mul_one,integer_axis_interval_card] at hyc
  have hzc := Finset.card_le_card hz
  rw [Finset.card_singleton] at hzc
  change (∑ p ∈ Q,outwardWeight p) ≤ Q.card+2*rho+2*Y+3
  have hone : (∑ _p ∈ Q, (1 : Nat)) = Q.card := by
    simp
  unfold outwardWeight
  simp only [Finset.sum_add_distrib,hone,indicator_sum]
  omega

/-- Uniform complementary lower count, with explicit axis debt. No
concavity integration or new radius premise. -/
theorem outward_area_lower (D rho : Nat) (hD : 0 < D) :
    Real.pi*(rho : Real)^2 ≤
      ((ellipsePairs D rho).card+2*rho+2*ellipseVerticalBound D rho+3 : Nat)*
        Real.sqrt D := by
  let Q := ellipsePairs D rho
  have hm : volume (Metric.closedBall (0 : Complex) (rho : Real)) ≤
      ∑ p ∈ Q,volume (outwardCell D p) :=
    (measure_mono (disk_subset_outwardCells D rho hD)).trans
      (measure_biUnion_finset_le Q (outwardCell D))
  have hfin : ∀ p ∈ Q,volume (outwardCell D p) ≠ ⊤ := by
    intro p _
    rw [volume_outwardCell]
    exact ENNReal.ofReal_ne_top
  have hfinite := ENNReal.sum_ne_top.mpr hfin
  have hreal := ENNReal.toReal_mono hfinite hm
  rw [ENNReal.toReal_sum hfin] at hreal
  have hdisk : (volume (Metric.closedBall (0 : Complex) (rho : Real))).toReal =
      Real.pi*(rho : Real)^2 := by
    rw [Complex.volume_closedBall,ENNReal.toReal_mul,ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (Nat.cast_nonneg rho)]
    simp only [ENNReal.coe_toReal,NNReal.coe_real_pi]
    ring
  rw [hdisk] at hreal
  have hpoint (p : Int × Int) : (volume (outwardCell D p)).toReal =
      (outwardWeight p : Real)*Real.sqrt D := by
    rw [volume_outwardCell,ENNReal.toReal_ofReal (by positivity)]
  simp_rw [hpoint] at hreal
  rw [← Finset.sum_mul,← Nat.cast_sum] at hreal
  exact hreal.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast weight_sum_upper D rho hD) (Real.sqrt_nonneg _))

/-- Origin weight is four, not one; dropping it invalidates a cover-area
identity even in the radius-zero chart. -/
theorem origin_weight_control : outwardWeight (0,0) = 4 := by
  decide

end
end TenthDiscriminant.Phase458

#print axioms TenthDiscriminant.Phase458.disk_subset_outwardCells
#print axioms TenthDiscriminant.Phase458.outward_area_lower
#audit_namespace TenthDiscriminant.Phase458
