import TenthDiscriminant.Phase519Ellipse

namespace TenthDiscriminant.Phase520
open Finset FirstCertificate FirstCertificate.Tuned Phase408 RadialCutoff Phase519
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000

theorem radius_sq (D : ℕ) (lo : 873600000 ≤ D) (hi : D < 895745041) :
    4788 * (D : ℝ) ≤ (Phase516.radius516 D : ℝ)^2 ∧
    (Phase516.radius516 D : ℝ)^2 ≤ 4850 * D := by
  let t := fourthRoot D
  have ht : 0 ≤ t := (fourthRoot_identities D).1
  have ht4 : t^4 = (D : ℝ) := (fourthRoot_identities D).2.2
  have tl : (17192/100 : ℝ) ≤ t := Phase516.fourthRoot_ge_17192 D lo
  have tu : t ≤ 173 := by
    have hu : (D : ℝ) ≤ 895745041 := by exact_mod_cast hi.le
    by_contra! h
    have h2 : (173:ℝ)^2 < t^2 := by nlinarith
    nlinarith only [ht4,hu,mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ 173^2) h2]
  have rl : (402500/1000000 : ℝ)*t^3 ≤ Phase516.radius516 D := by
    unfold Phase516.radius516
    exact Nat.le_ceil _
  have ru : (Phase516.radius516 D : ℝ) ≤ (402501/1000000 : ℝ)*t^3 :=
    Phase516.radius_upper_873600000 D lo
  have hl := pow_le_pow_left₀ (by positivity) rl 2
  have hu := pow_le_pow_left₀ (by positivity) ru 2
  have bl := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num) tl 2) (pow_nonneg ht 4)
  have bu := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ ht tu 2) (pow_nonneg ht 4)
  constructor <;> nlinarith only [ht4,hl,hu,bl,bu,pow_nonneg ht 4]

theorem norm_sq (D : ℕ) (p : ℤ × ℤ) :
    ‖point D p‖^2 = (p.1 : ℝ)^2 + (D : ℝ) * (p.2 : ℝ)^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [point]
  <;> nlinarith only [congrArg (fun x : ℝ => (p.2 : ℝ)^2 * x)
    (Real.sq_sqrt (Nat.cast_nonneg D : (0:ℝ) ≤ D))]

abbrev kept (D : ℕ) := (univ \ discard D)
def X {D : ℕ} (a : ↥(ellipse D)) := a.val.1
def Y {D : ℕ} (a : ↥(ellipse D)) := a.val.2

theorem height {D : ℕ} (a : ↥(ellipse D)) : -69 ≤ Y a ∧ Y a ≤ 69 := by
  exact mem_Icc.mp (mem_product.mp (mem_filter.mp a.property).1).2

theorem band {D : ℕ} (lo : 873600000 ≤ D) (hi : D < 895745041)
    (a : ↥(ellipse D)) (ha : a ∈ kept D) :
    let q := X a ^ 2 + (D : ℤ) * Y a ^ 2
    q ≤ (Phase516.radius516 D : ℤ)^2 ∧
    (Phase516.radius516 D : ℤ)^2 < q + 11407202 ∧ 4787 * (D : ℤ) < q := by
  dsimp only
  have inside : ‖z D a‖ ≤ (Phase516.radius516 D : ℝ) := (mem_filter.mp a.property).2
  have h := pow_le_pow_left₀ (norm_nonneg _) inside 2
  have hu : (Phase485.S28 D : ℝ) *
      ((Phase516.radius516 D : ℝ)^2 - ‖z D a‖^2) < (Phase516.radius516 D : ℝ)^2 * 21 := by
    exact lt_of_not_ge (fun he => (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨mem_univ _,he⟩))
  have hs : (D : ℝ) ≤ 112 * (Phase485.S28 D : ℝ) + 111 := by
    exact_mod_cast (show D ≤ 112 * Phase485.S28 D + 111 by
      unfold Phase485.S28 R envelopeR
      omega)
  have hd : (873600000 : ℝ) ≤ D := by exact_mod_cast lo
  obtain ⟨rl,ru⟩ := radius_sq D lo hi
  have short : (Phase516.radius516 D : ℝ)^2 < ‖z D a‖^2 + 11407202 := by
    by_contra! hn
    linarith only [hu, hs, hd, ru, mul_le_mul_of_nonneg_left hn
      (Nat.cast_nonneg (Phase485.S28 D) : (0:ℝ) ≤ Phase485.S28 D)]
  have low : 4787 * (D : ℝ) < ‖z D a‖^2 := by linarith
  have e : ‖z D a‖^2 = (X a : ℝ)^2 + (D : ℝ) * (Y a : ℝ)^2 := norm_sq D a.val
  rw [e] at h short low
  exact ⟨by exact_mod_cast h, by exact_mod_cast short, by exact_mod_cast low⟩

/-- Width of one half of a signed horizontal slice. -/
def width (y : ℤ) : ℕ :=
  if |y| ≤ 25 then 3 else
  if |y| ≤ 49 then 4 else
  if |y| ≤ 57 then 5 else
  if |y| ≤ 61 then 6 else
  if |y| ≤ 63 then 7 else
  if |y| ≤ 64 then 8 else
  if |y| ≤ 65 then 9 else
  if |y| ≤ 66 then 10 else
  if |y| ≤ 67 then 12 else
  if |y| ≤ 68 then 16 else
  38

theorem floor_bound {D x y : ℤ} (lo : 873600000 ≤ D)
    (low : 4787 * D < x^2 + D*y^2)
    (u L : ℤ) (hy : |y| ≤ u) (small : u^2 ≤ 4787)
    (test : L^2 ≤ (4787-u^2)*873600000) : L ≤ |x| := by
  have y2 : y^2 ≤ u^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg y) hy 2
  have h : L^2 < |x|^2 := by
    rw [sq_abs]
    linarith only [low,test,mul_le_mul_of_nonneg_left y2 (by omega : 0 ≤ D),
      mul_le_mul_of_nonneg_left lo (sub_nonneg.mpr small)]
  nlinarith [abs_nonneg x]

theorem width_test {D x y : ℤ} (lo : 873600000 ≤ D)
    (low : 4787 * D < x^2 + D*y^2) (hy : |y| ≤ 69) :
    11407202 ≤ (width y : ℤ) * (2 * |x|) := by
  unfold width
  split
  · have h := floor_bound lo low 25 1901201 (by assumption) (by norm_num) (by norm_num)
    norm_num
    <;> linarith only [h]
  split
  · have h := floor_bound lo low 49 1425901 (by assumption) (by norm_num) (by norm_num)
    norm_num
    <;> linarith only [h]
  split
  · have h := floor_bound lo low 57 1140721 (by assumption) (by norm_num) (by norm_num)
    norm_num
    <;> linarith only [h]
  split
  · have h := floor_bound lo low 61 950601 (by assumption) (by norm_num) (by norm_num)
    norm_num
    <;> linarith only [h]
  split
  · have h := floor_bound lo low 63 814801 (by assumption) (by norm_num) (by norm_num)
    norm_num
    <;> linarith only [h]
  split
  · have h := floor_bound lo low 64 712951 (by assumption) (by norm_num) (by norm_num)
    norm_num
    <;> linarith only [h]
  split
  · have h := floor_bound lo low 65 633734 (by assumption) (by norm_num) (by norm_num)
    norm_num
    <;> linarith only [h]
  split
  · have h := floor_bound lo low 66 570361 (by assumption) (by norm_num) (by norm_num)
    norm_num
    <;> linarith only [h]
  split
  · have h := floor_bound lo low 67 475301 (by assumption) (by norm_num) (by norm_num)
    norm_num
    <;> linarith only [h]
  split
  · have h := floor_bound lo low 68 356476 (by assumption) (by norm_num) (by norm_num)
    norm_num
    <;> linarith only [h]
  · have h := floor_bound lo low 69 150095 hy (by norm_num) (by norm_num)
    norm_num
    <;> linarith only [h]

theorem close {D : ℕ} (lo : 873600000 ≤ D) (hi : D < 895745041)
    (a b : ↥(ellipse D)) (ha : a ∈ kept D) (hb : b ∈ kept D)
    (ey : Y a = Y b) :
    |X b| < |X a| + (width (Y a) : ℤ) := by
  obtain ⟨_,ha',low⟩ := band lo hi a ha
  have hb' := (band lo hi b hb).1
  rw [← ey] at hb'
  have test := width_test (by exact_mod_cast lo : 873600000 ≤ (D : ℤ)) low
    (abs_le.mpr (height a))
  by_contra! h
  have h2 := pow_le_pow_left₀ (by positivity) h 2
  rw [sq_abs] at h2
  nlinarith only [h2,ha',hb',test,sq_abs (X a),sq_nonneg (width (Y a) : ℤ)]

theorem slice {D : ℕ} (lo : 873600000 ≤ D) (hi : D < 895745041) (y : ℤ) :
    ((kept D).filter fun a => Y a = y).card ≤ width y * 2 := by
  let s := (kept D).filter fun a => Y a = y
  change s.card ≤ _
  by_cases hs : s.Nonempty
  · obtain ⟨a,ha,hmin⟩ := s.exists_min_image (fun b => |X b|) hs
    obtain ⟨ha',ea⟩ := mem_filter.mp ha
    let target := Ico |X a| (|X a| + (width y : ℤ)) ×ˢ (univ : Finset Bool)
    have hc : target.card = width y * 2 := by
      simp [target, card_product, Int.card_Ico]
    rw [← hc]
    apply card_le_card_of_injOn (fun b : ↥(ellipse D) => (|X b|, decide (X b < 0)))
    · intro b hb
      obtain ⟨hb',eb⟩ := mem_filter.mp hb
      have h := close lo hi a b ha' hb' (ea.trans eb.symm)
      rw [ea] at h
      exact mem_product.mpr ⟨mem_Ico.mpr ⟨hmin b hb,h⟩,mem_univ _⟩
    · intro b hb c hc' he
      have eb := (mem_filter.mp hb).2
      have ec := (mem_filter.mp hc').2
      have eq : |X b| = |X c| := congrArg Prod.fst he
      have es : decide (X b < 0) = decide (X c < 0) := congrArg Prod.snd he
      apply Subtype.ext
      refine Prod.ext ?_ (eb.trans ec.symm)
      change X b = X c
      by_cases h : X b < 0
      · have k : X c < 0 := by simpa [h] using es.symm
        rw [abs_of_neg h, abs_of_neg k] at eq
        omega
      · have k : ¬ X c < 0 := by simpa [h] using es.symm
        rw [abs_of_nonneg (le_of_not_gt h), abs_of_nonneg (le_of_not_gt k)] at eq
        exact eq
  · rw [not_nonempty_iff_eq_empty.mp hs, card_empty]
    exact Nat.zero_le _

def budget : ℕ → ℕ
  | 0 => 0
  | n+1 => budget n + width ((n : ℤ)-69) * 2

set_option maxRecDepth 8000 in
theorem total : budget 139 = 1374 := by decide +kernel

theorem shell_count (D : ℕ) (lo : 873600000 ≤ D) (hi : D < 895745041) :
    (kept D).card ≤ 1374 := by
  let prefixRows (n : ℕ) := (kept D).filter fun a => Y a < (n : ℤ) - 69
  have bound (n : ℕ) : (prefixRows n).card ≤ budget n := by
    induction n with
    | zero =>
      have he : prefixRows 0 = ∅ := by
        apply eq_empty_iff_forall_not_mem.mpr
        intro a ha
        have h := (mem_filter.mp ha).2
        have hh := height a
        omega
      rw [he,card_empty]
      exact Nat.zero_le _
    | succ n ih =>
      let row := (kept D).filter fun a => Y a = (n : ℤ) - 69
      have sub : prefixRows (n+1) ⊆ prefixRows n ∪ row := by
        intro a ha
        obtain ⟨h,k⟩ := mem_filter.mp ha
        by_cases e : Y a = (n : ℤ) - 69
        · exact mem_union_right _ (mem_filter.mpr ⟨h,e⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨h,by omega⟩)
      rw [budget]
      exact (card_le_card sub).trans ((card_union_le _ _).trans
        (Nat.add_le_add ih (slice lo hi _)))
  have sub : kept D ⊆ prefixRows 139 := by
    intro a ha
    have hh := height a
    exact mem_filter.mpr ⟨ha,by omega⟩
  exact (card_le_card sub).trans ((bound 139).trans total.le)

theorem gram (D : ℕ) (lo : 873600000 ≤ D) (hi : D < 895745041) :
    let V := Phase518.rows (z D) (degree D) (orders D)
    30 * (size D : ℝ) < ∑ i, ∑ j ∈ univ.erase i, ((V * V.transpose) i j)^2 :=
  ellipse_gram D lo hi (shell_count D lo hi)

end
end TenthDiscriminant.Phase520

#print axioms TenthDiscriminant.Phase520.radius_sq
#print axioms TenthDiscriminant.Phase520.norm_sq
#print axioms TenthDiscriminant.Phase520.height
#print axioms TenthDiscriminant.Phase520.band
#print axioms TenthDiscriminant.Phase520.floor_bound
#print axioms TenthDiscriminant.Phase520.width_test
#print axioms TenthDiscriminant.Phase520.close
#print axioms TenthDiscriminant.Phase520.slice
#print axioms TenthDiscriminant.Phase520.total
#print axioms TenthDiscriminant.Phase520.shell_count
#print axioms TenthDiscriminant.Phase520.gram
