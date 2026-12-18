import TenthDiscriminant.Phase476PrimeTail

/-! Phase491. Start blocks at 9937 so the maximum occupancy after sieving
through 13 is 42. The transfer to the preceding block costs 64 extra
terms in the integral bound, which now starts at 9726. -/
namespace TenthDiscriminant.Phase491
open Finset
noncomputable section
set_option maxHeartbeats 1500000

def wt (n : ℕ) : ℝ := Real.log n / ((n : ℝ) * (n - 1 : ℝ))

theorem decreasing (a b : ℕ) (ha : 9726 < a) (hab : a ≤ b) : wt b ≤ wt a := by
  have hx : (9726 : ℝ) < a := by exact_mod_cast ha
  have h : (a : ℝ) ≤ b := by exact_mod_cast hab
  have x : (0 : ℝ) < a := by linarith
  have y : (0 : ℝ) < b := by linarith
  have hl : 1 ≤ Real.log a := by
    apply (Real.le_log_iff_exp_le x).2
    linarith [Real.exp_one_lt_d9]
  have hu := Real.log_le_sub_one_of_pos (div_pos y x)
  rw [Real.log_div y.ne' x.ne'] at hu
  have ht := (le_div_iff₀ x).mp (show Real.log b - Real.log a + 1 ≤ (b : ℝ) / a by linarith)
  have hk : Real.log b / (b : ℝ) ≤ Real.log a / (a : ℝ) := by
    apply (div_le_div_iff₀ y x).2
    nlinarith only [ht, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hl)]
  unfold wt
  rw [← div_div, ← div_div]
  exact (div_le_div_of_nonneg_right hk (by linarith)).trans
    (div_le_div_of_nonneg_left (div_nonneg (by linarith) x.le) (by linarith) (by linarith))

theorem potential : tailPotential 9726 ≤ (37/4 + 1)/9726 := by
  have hlog : Real.log 9727 ≤ 37/4 := by
    apply (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 9727)).2
    rw [show (37/4 : ℝ) = 9 * 1 + 1/4 by norm_num, Real.exp_add]
    have h9 : Real.exp (9 * 1) = Real.exp 1 ^ 9 := by
      simpa using (Real.exp_nat_mul (1 : ℝ) 9)
    rw [h9]
    have h1 : (271/100 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 : (5/4 : ℝ) ≤ Real.exp (1/4) := by linarith [Real.add_one_le_exp (1/4)]
    exact le_trans (by norm_num : (9727 : ℝ) ≤ (271/100)^9 * (5/4))
      (mul_le_mul (pow_le_pow_left₀ (by norm_num) h1 9) h2 (by norm_num) (by positivity))
  have h := tailPotential_eq_enderTailIntegral 9726 (by decide)
  unfold enderTailIntegral at h
  norm_num at h
  have hinc := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 + 1/9726)
  norm_num at hinc
  linarith

/-- Blocks starting at 9937 + 210*k have 143 possible sieves modulo 30030. -/
def slots (k : ℕ) : Finset ℕ := (range 210).filter fun r =>
  let p := 9937 + 210*k + r
  p % 2 ≠ 0 ∧ p % 3 ≠ 0 ∧ p % 5 ≠ 0 ∧ p % 7 ≠ 0 ∧ p % 11 ≠ 0 ∧ p % 13 ≠ 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem group0 : ∀ k ∈ Ico 0 11, (slots k).card ≤ 42 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem group1 : ∀ k ∈ Ico 11 22, (slots k).card ≤ 42 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem group2 : ∀ k ∈ Ico 22 33, (slots k).card ≤ 42 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem group3 : ∀ k ∈ Ico 33 44, (slots k).card ≤ 42 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem group4 : ∀ k ∈ Ico 44 55, (slots k).card ≤ 42 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem group5 : ∀ k ∈ Ico 55 66, (slots k).card ≤ 42 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem group6 : ∀ k ∈ Ico 66 77, (slots k).card ≤ 42 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem group7 : ∀ k ∈ Ico 77 88, (slots k).card ≤ 42 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem group8 : ∀ k ∈ Ico 88 99, (slots k).card ≤ 42 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem group9 : ∀ k ∈ Ico 99 110, (slots k).card ≤ 42 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem group10 : ∀ k ∈ Ico 110 121, (slots k).card ≤ 42 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem group11 : ∀ k ∈ Ico 121 132, (slots k).card ≤ 42 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem group12 : ∀ k ∈ Ico 132 143, (slots k).card ≤ 42 := by decide +kernel

theorem slots_bound : ∀ k ∈ range 143, (slots k).card ≤ 42 := by
  intro k hk
  have h := mem_range.mp hk
  by_cases h0 : k < 11
  · exact group0 k (mem_Ico.mpr (by omega))
  by_cases h1 : k < 22
  · exact group1 k (mem_Ico.mpr (by omega))
  by_cases h2 : k < 33
  · exact group2 k (mem_Ico.mpr (by omega))
  by_cases h3 : k < 44
  · exact group3 k (mem_Ico.mpr (by omega))
  by_cases h4 : k < 55
  · exact group4 k (mem_Ico.mpr (by omega))
  by_cases h5 : k < 66
  · exact group5 k (mem_Ico.mpr (by omega))
  by_cases h6 : k < 77
  · exact group6 k (mem_Ico.mpr (by omega))
  by_cases h7 : k < 88
  · exact group7 k (mem_Ico.mpr (by omega))
  by_cases h8 : k < 99
  · exact group8 k (mem_Ico.mpr (by omega))
  by_cases h9 : k < 110
  · exact group9 k (mem_Ico.mpr (by omega))
  by_cases h10 : k < 121
  · exact group10 k (mem_Ico.mpr (by omega))
  by_cases h11 : k < 132
  · exact group11 k (mem_Ico.mpr (by omega))
  exact group12 k (mem_Ico.mpr (by omega))

theorem admissible (p : ℕ) (hp : p.Prime) (hb : 10000 < p) :
    (p-9937)%210 ∈ slots (((p-9937)/210)%143) := by
  have hn : ∀ d : ℕ, 2 ≤ d → d ≤ 13 → p % d ≠ 0 := by
    intro d hd hu he
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero he) with h | h <;> omega
  have he : 9937 + 210*(((p-9937)/210)%143) + (p-9937)%210 +
      30030*((p-9937)/210/143) = p := by omega
  simp only [slots, mem_filter, mem_range]
  refine ⟨Nat.mod_lt _ (by decide), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hh := hn 2 (by decide) (by decide)
    intro h
    apply hh
    rw [← he, Nat.add_mod, h, Nat.mul_mod 30030]
    norm_num
  · have hh := hn 3 (by decide) (by decide)
    intro h
    apply hh
    rw [← he, Nat.add_mod, h, Nat.mul_mod 30030]
    norm_num
  · have hh := hn 5 (by decide) (by decide)
    intro h
    apply hh
    rw [← he, Nat.add_mod, h, Nat.mul_mod 30030]
    norm_num
  · have hh := hn 7 (by decide) (by decide)
    intro h
    apply hh
    rw [← he, Nat.add_mod, h, Nat.mul_mod 30030]
    norm_num
  · have hh := hn 11 (by decide) (by decide)
    intro h
    apply hh
    rw [← he, Nat.add_mod, h, Nat.mul_mod 30030]
    norm_num
  · have hh := hn 13 (by decide) (by decide)
    intro h
    apply hh
    rw [← he, Nat.add_mod, h, Nat.mul_mod 30030]
    norm_num

/-- Assign every prime all 210 positions in the preceding block.
The second coordinate retains the original offset for injectivity. -/
def transfer (z : ℕ × ℕ) : ℕ × ℕ :=
  (9727 + 210*((z.1-9937)/210) + z.2, (z.1-9937)%210)

set_option maxHeartbeats 4000000 in
theorem block_shifted_of_slots (R : ℕ) (I : Finset ℕ) (hI : I = Ico 9727 (R+1)) (W : ℕ → Finset ℕ)
    (hsize : ∀ k ∈ range 143, (W k).card ≤ 42)
    (hadm : ∀ p : ℕ, p.Prime → 10000 < p →
      (p-9937)%210 ∈ W (((p-9937)/210)%143)) :
    largeReciprocalTail R 10000 * 210 ≤ 42 * tailPotential 9726 := by
  let A := largeFactorialPrimes R 10000 ×ˢ range 210
  let F := fun n : ℕ => ({n} : Finset ℕ) ×ˢ W (((n-9727)/210)%143)
  let B := I.biUnion F
  have facts : ∀ z ∈ A, 10000 < z.1 ∧ z.1 < R ∧ Nat.Prime z.1 ∧ z.2 < 210 := by
    intro z hz
    obtain ⟨hp, hi⟩ := mem_product.mp hz
    obtain ⟨hp', hb⟩ := mem_filter.mp hp
    obtain ⟨hr, hpr⟩ := mem_filter.mp hp'
    exact ⟨hb, mem_range.mp hr, hpr, mem_range.mp hi⟩
  have hinj : Set.InjOn transfer (↑A : Set (ℕ × ℕ)) := by
    intro z hz w hw he
    obtain ⟨hz1, _, _, hz2⟩ := facts z hz
    obtain ⟨hw1, _, _, hw2⟩ := facts w hw
    simp only [transfer, Prod.mk.injEq] at he
    apply Prod.ext <;> omega
  have hsub : A.image transfer ⊆ B := by
    apply Finset.image_subset_iff.mpr
    intro w hw
    obtain ⟨hb, hr, hp, hi⟩ := facts w hw
    simp only [B, mem_biUnion, F, mem_product, mem_singleton]
    refine ⟨(transfer w).1, ?_, rfl, ?_⟩
    · simp only [hI, mem_Ico, transfer]
      omega
    have he : ((transfer w).1-9727)/210 = (w.1-9937)/210 := by
      simp only [transfer]
      omega
    change (w.1-9937)%210 ∈ W ((((transfer w).1-9727)/210)%143)
    rw [he]
    exact hadm _ hp hb
  have hd : Set.PairwiseDisjoint (↑I : Set ℕ) F := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro z hz hw
    simp only [F, mem_product, mem_singleton] at hz hw
    exact hij (hz.1.symm.trans hw.1)
  have hpos (n : ℕ) (hn : n ∈ I) : 0 ≤ wt n := by
    rw [hI] at hn
    have h : (9727 : ℝ) ≤ n := by exact_mod_cast (mem_Ico.mp hn).1
    unfold wt
    exact div_nonneg (Real.log_nonneg (by linarith))
      (mul_nonneg (by positivity) (by linarith))
  calc
    _ = ∑ z ∈ A, wt z.1 := by
      simp only [A, sum_product, sum_const, card_range, nsmul_eq_mul, ← Finset.mul_sum]
      unfold largeReciprocalTail wt
      ring
    _ ≤ ∑ z ∈ A, wt (transfer z).1 := by
      apply sum_le_sum
      intro z hz
      obtain ⟨hb, _, _, hi⟩ := facts z hz
      apply decreasing <;> simp only [transfer] <;> omega
    _ = ∑ z ∈ A.image transfer, wt z.1 :=
      by rw [sum_image hinj]
    _ ≤ ∑ z ∈ B, wt z.1 := by
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro z hz _
      simp only [B, mem_biUnion, F, mem_product, mem_singleton] at hz
      obtain ⟨n, hn, he, _⟩ := hz
      rw [he]
      exact hpos n hn
    _ ≤ 42 * ∑ n ∈ I, wt n := by
      dsimp only [B]
      rw [sum_biUnion hd, Finset.mul_sum]
      apply sum_le_sum
      intro n hn
      simp only [F, sum_product, sum_singleton, sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (hpos n hn)
      exact_mod_cast hsize (((n-9727)/210)%143) (mem_range.mpr (Nat.mod_lt _ (by decide : 0 < 143)))
    _ ≤ _ := by
      rw [hI]
      have h := integer_reciprocal_tail_le 9726 R (by decide)
      norm_num only [Nat.cast_ofNat] at h
      exact mul_le_mul_of_nonneg_left h (by norm_num)

theorem block_shifted (R : ℕ) :
    largeReciprocalTail R 10000 * 210 ≤ 42 * tailPotential 9726 :=
  block_shifted_of_slots R _ rfl slots slots_bound admissible

theorem prime_tail_491 (R : ℕ) : largeReciprocalTail R 10000 ≤ 21078/100000000 := by
  linarith only [block_shifted R, potential]

theorem determinant_mass_491 (R S : ℕ) (hr : 2 ≤ R) (hs : 1 ≤ S) (hrs : R ≤ 10000*S) :
    enderPrimeMassLower R S 10000 (21078/100000000) ≤ exactOddPrimeMass R S :=
  enderPrimeMassLower_le_exact_of_tail R S 10000 _ hr hs (by decide) hrs (prime_tail_491 R)

/-- The comparison is with the unclipped old tail. The new one may be clipped. -/
theorem gain_491 (R S : ℕ) (hs : 10000 ≤ S) (hr : 28*S ≤ R) (hu : R ≤ 10000*S)
    (I : ℝ) (hi : 1021/1000000 ≤ I) :
    2 * (smallOddValuationMass R S 10000 + enderTailLower R S 10000 I) +
      8370/1000000 * (R : ℝ)^2 * S ≤ exactOddPrimeMass R S := by
  have hs' : (10000 : ℝ) ≤ S := by exact_mod_cast hs
  have hr' : (28 : ℝ) * S ≤ R := by exact_mod_cast hr
  have hd : (0 : ℝ) ≤ 1021/1000000 - 21078/100000000 := by norm_num
  have hl : (9999/10000 : ℝ)*R ≤ (R : ℝ)-1 := by linarith
  have hk : (10332/1000 : ℝ)*S ≤ (S : ℝ)+((R : ℝ)-2)/3 := by linarith
  have hprod := mul_le_mul hl hk (by positivity) (by linarith)
  have hc := mul_le_mul (mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg R : (0 : ℝ) ≤ R))
    (sub_le_sub_right hi (21078/100000000)) hd
    (mul_nonneg (Nat.cast_nonneg R) (mul_nonneg (by linarith) (by linarith)))
  have hb : (8370/1000000 : ℝ) * (R : ℝ)^2 * S ≤
      (R : ℝ) * ((9999/10000 * R) * (10332/1000 * S)) * (1021/1000000 - 21078/100000000) := by
    have hn : (0 : ℝ) ≤ (R : ℝ)^2 * S := by positivity
    linarith only [hn]
  have htail : 2 * enderTailLower R S 10000 I + 8370/1000000 * (R : ℝ)^2 * S ≤
      2 * enderTailLower R S 10000 (21078/100000000) := by
    unfold enderTailLower triangularMass squareMass
    linarith only [hb.trans hc]
  have hm := determinant_mass_491 R S (by omega) (by omega) hu
  unfold enderPrimeMassLower at hm
  linarith only [htail, hm, le_max_left (enderTailLower R S 10000 (21078/100000000)) (0 : ℝ)]

theorem budget_gain_491 (R S : ℕ) (hs : 10000 ≤ S) (hr : 28*S ≤ R) (hu : R ≤ 10000*S) :
    2 * (smallOddValuationMass R S 10000 + enderTailLower R S 10000
      ((9210440367148 / 1000000000000 : ℝ) / 10000 + 99995001 / 1000000000000)) +
      8370/1000000 * (R : ℝ)^2 * S ≤ exactOddPrimeMass R S :=
  gain_491 R S hs hr hu _ (by norm_num)


end
end TenthDiscriminant.Phase491
#print axioms TenthDiscriminant.Phase491.budget_gain_491
