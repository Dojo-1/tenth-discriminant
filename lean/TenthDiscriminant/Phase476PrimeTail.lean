import TenthDiscriminant.PrimeTail

namespace TenthDiscriminant.Phase476
open Finset
noncomputable section
set_option maxHeartbeats 1500000

def residues : Finset ℕ := (range 210).filter fun n =>
  n % 2 ≠ 0 ∧ n % 3 ≠ 0 ∧ n % 5 ≠ 0 ∧ n % 7 ≠ 0

theorem residue_count : residues.card = 48 := by decide +kernel

theorem eligible (p : ℕ) (hp : p.Prime) (hb : 10000 < p) :
    p % 210 ∈ residues := by
  have hn : ∀ d : ℕ, 2 ≤ d → d ≤ 7 → p % d ≠ 0 := by
    intro d hd hu he
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero he) with h | h <;> omega
  have h2 := hn 2 (by decide) (by decide)
  have h3 := hn 3 (by decide) (by decide)
  have h5 := hn 5 (by decide) (by decide)
  have h7 := hn 7 (by decide) (by decide)
  simp only [residues, mem_filter, mem_range]
  omega

def wt (n : ℕ) : ℝ := Real.log n / ((n : ℝ) * (n - 1 : ℝ))

theorem decreasing (a b : ℕ) (ha : 9790 < a) (hab : a ≤ b) : wt b ≤ wt a := by
  have hx : (9790 : ℝ) < a := by exact_mod_cast ha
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

def shift (z : ℕ × ℕ) : ℕ × ℕ := (z.1 % 210, z.1 - z.2)

theorem shifted (R : ℕ) :
    largeReciprocalTail R 10000 * 210 ≤ 48 * tailPotential 9790 := by
  let A := largeFactorialPrimes R 10000 ×ˢ range 210
  let B := residues ×ˢ Ico 9791 (R+1)
  have facts : ∀ z ∈ A, 10000 < z.1 ∧ z.1 < R ∧ Nat.Prime z.1 ∧ z.2 < 210 := by
    intro z hz
    obtain ⟨hp, hi⟩ := mem_product.mp hz
    obtain ⟨hp', hb⟩ := mem_filter.mp hp
    obtain ⟨hr, hpr⟩ := mem_filter.mp hp'
    exact ⟨hb, mem_range.mp hr, hpr, mem_range.mp hi⟩
  have hinj : Set.InjOn shift (↑A : Set (ℕ × ℕ)) := by
    intro z hz w hw he
    obtain ⟨hz1, _, _, hz2⟩ := facts z hz
    obtain ⟨hw1, _, _, hw2⟩ := facts w hw
    simp only [shift, Prod.mk.injEq] at he
    apply Prod.ext <;> omega
  have hsub : A.image shift ⊆ B := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
    obtain ⟨hb, hr, hp, hi⟩ := facts w hw
    exact mem_product.mpr ⟨eligible _ hp hb, mem_Ico.mpr (by simp only [shift]; omega)⟩
  calc
    _ = ∑ z ∈ A, wt z.1 := by
      simp only [A, sum_product, sum_const, card_range, nsmul_eq_mul, ← Finset.mul_sum]
      unfold largeReciprocalTail wt
      ring
    _ ≤ ∑ z ∈ A, wt (shift z).2 := by
      apply sum_le_sum
      intro z hz
      obtain ⟨hb, _, _, hi⟩ := facts z hz
      apply decreasing <;> simp only [shift] <;> omega
    _ = ∑ z ∈ A.image shift, wt z.2 :=
      by rw [sum_image hinj]
    _ ≤ ∑ z ∈ B, wt z.2 := by
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro z hz _
      have hn := (mem_Ico.mp (mem_product.mp hz).2).1
      have hn' : (9791 : ℝ) ≤ z.2 := by exact_mod_cast hn
      exact div_nonneg (Real.log_nonneg (by linarith))
        (mul_nonneg (by positivity) (by linarith))
    _ = 48 * ∑ n ∈ Ico 9791 (R+1), wt n := by
      simp only [B, sum_product, sum_const, residue_count, nsmul_eq_mul]
      norm_num
    _ ≤ _ := by
      have h := integer_reciprocal_tail_le 9790 R (by decide)
      norm_num only [Nat.cast_ofNat] at h
      exact mul_le_mul_of_nonneg_left h (by norm_num)

theorem potential : tailPotential 9790 ≤ (37/4 + 1)/9790 := by
  have hlog : Real.log 9791 ≤ 37/4 := by
    apply (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 9791)).2
    rw [show (37/4 : ℝ) = 9 * 1 + 1/4 by norm_num, Real.exp_add]
    have h9 : Real.exp (9 * 1) = Real.exp 1 ^ 9 := by
      simpa using (Real.exp_nat_mul (1 : ℝ) 9)
    rw [h9]
    have h1 : (271/100 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 : (5/4 : ℝ) ≤ Real.exp (1/4) := by linarith [Real.add_one_le_exp (1/4)]
    exact le_trans (by norm_num : (9791 : ℝ) ≤ (271/100)^9 * (5/4))
      (mul_le_mul (pow_le_pow_left₀ (by norm_num) h1 9) h2 (by norm_num) (by positivity))
  have h := tailPotential_eq_enderTailIntegral 9790 (by decide)
  unfold enderTailIntegral at h
  norm_num at h
  have hinc := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 + 1/9790)
  norm_num at hinc
  linarith

/-- Blocks starting at 10001 + 210*k have eleven possible sieves modulo 2310. -/
def slots (k : ℕ) : Finset ℕ := (range 210).filter fun r =>
  let p := 10001 + 210*k + r
  p % 2 ≠ 0 ∧ p % 3 ≠ 0 ∧ p % 5 ≠ 0 ∧ p % 7 ≠ 0 ∧ p % 11 ≠ 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem slots_bound : ∀ k ∈ range 11, (slots k).card ≤ 45 := by decide +kernel

theorem admissible (p : ℕ) (hp : p.Prime) (hb : 10000 < p) :
    (p-10001)%210 ∈ slots (((p-10001)/210)%11) := by
  have hn : ∀ d : ℕ, 2 ≤ d → d ≤ 11 → p % d ≠ 0 := by
    intro d hd hu he
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero he) with h | h <;> omega
  have he : 10001 + 210*(((p-10001)/210)%11) + (p-10001)%210 +
      2310*((p-10001)/210/11) = p := by omega
  simp only [slots, mem_filter, mem_range]
  refine ⟨Nat.mod_lt _ (by decide), ?_, ?_, ?_, ?_, ?_⟩
  · have hh := hn 2 (by decide) (by decide)
    intro h
    apply hh
    rw [← he, Nat.add_mod, h, Nat.mul_mod 2310]
    norm_num
  · have hh := hn 3 (by decide) (by decide)
    intro h
    apply hh
    rw [← he, Nat.add_mod, h, Nat.mul_mod 2310]
    norm_num
  · have hh := hn 5 (by decide) (by decide)
    intro h
    apply hh
    rw [← he, Nat.add_mod, h, Nat.mul_mod 2310]
    norm_num
  · have hh := hn 7 (by decide) (by decide)
    intro h
    apply hh
    rw [← he, Nat.add_mod, h, Nat.mul_mod 2310]
    norm_num
  · have hh := hn 11 (by decide) (by decide)
    intro h
    apply hh
    rw [← he, Nat.add_mod, h, Nat.mul_mod 2310]
    norm_num

/-- Assign every prime all 210 positions in the preceding block.
The second coordinate retains the original offset for injectivity. -/
def transfer (z : ℕ × ℕ) : ℕ × ℕ :=
  (9791 + 210*((z.1-10001)/210) + z.2, (z.1-10001)%210)

set_option maxHeartbeats 4000000 in
theorem block_shifted_of_slots (R : ℕ) (I : Finset ℕ) (hI : I = Ico 9791 (R+1)) (W : ℕ → Finset ℕ)
    (hsize : ∀ k ∈ range 11, (W k).card ≤ 45)
    (hadm : ∀ p : ℕ, p.Prime → 10000 < p →
      (p-10001)%210 ∈ W (((p-10001)/210)%11)) :
    largeReciprocalTail R 10000 * 210 ≤ 45 * tailPotential 9790 := by
  let A := largeFactorialPrimes R 10000 ×ˢ range 210
  let F := fun n : ℕ => ({n} : Finset ℕ) ×ˢ W (((n-9791)/210)%11)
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
    have he : ((transfer w).1-9791)/210 = (w.1-10001)/210 := by
      simp only [transfer]
      omega
    change (w.1-10001)%210 ∈ W ((((transfer w).1-9791)/210)%11)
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
    have h : (9791 : ℝ) ≤ n := by exact_mod_cast (mem_Ico.mp hn).1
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
    _ ≤ 45 * ∑ n ∈ I, wt n := by
      dsimp only [B]
      rw [sum_biUnion hd, Finset.mul_sum]
      apply sum_le_sum
      intro n hn
      simp only [F, sum_product, sum_singleton, sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (hpos n hn)
      exact_mod_cast hsize (((n-9791)/210)%11) (mem_range.mpr (Nat.mod_lt _ (by decide : 0 < 11)))
    _ ≤ _ := by
      rw [hI]
      have h := integer_reciprocal_tail_le 9790 R (by decide)
      norm_num only [Nat.cast_ofNat] at h
      exact mul_le_mul_of_nonneg_left h (by norm_num)

theorem block_shifted (R : ℕ) :
    largeReciprocalTail R 10000 * 210 ≤ 45 * tailPotential 9790 :=
  block_shifted_of_slots R _ rfl slots slots_bound admissible

theorem prime_tail_489 (R : ℕ) : largeReciprocalTail R 10000 ≤ 22436/100000000 := by
  linarith only [block_shifted R, potential]

theorem determinant_mass_489 (R S : ℕ) (hr : 2 ≤ R) (hs : 1 ≤ S) (hrs : R ≤ 10000*S) :
    enderPrimeMassLower R S 10000 (22436/100000000) ≤ exactOddPrimeMass R S :=
  enderPrimeMassLower_le_exact_of_tail R S 10000 _ hr hs (by decide) hrs (prime_tail_489 R)

/-- The comparison is with the unclipped old tail. The new one may be clipped. -/
theorem gain_489 (R S : ℕ) (hs : 10000 ≤ S) (hr : 28*S ≤ R) (hu : R ≤ 10000*S)
    (I : ℝ) (hi : 1021/1000000 ≤ I) :
    2 * (smallOddValuationMass R S 10000 + enderTailLower R S 10000 I) +
      8230/1000000 * (R : ℝ)^2 * S ≤ exactOddPrimeMass R S := by
  have hs' : (10000 : ℝ) ≤ S := by exact_mod_cast hs
  have hr' : (28 : ℝ) * S ≤ R := by exact_mod_cast hr
  have hd : (0 : ℝ) ≤ 1021/1000000 - 22436/100000000 := by norm_num
  have hl : (9999/10000 : ℝ)*R ≤ (R : ℝ)-1 := by linarith
  have hk : (10332/1000 : ℝ)*S ≤ (S : ℝ)+((R : ℝ)-2)/3 := by linarith
  have hprod := mul_le_mul hl hk (by positivity) (by linarith)
  have hc := mul_le_mul (mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg R : (0 : ℝ) ≤ R))
    (sub_le_sub_right hi (22436/100000000)) hd
    (mul_nonneg (Nat.cast_nonneg R) (mul_nonneg (by linarith) (by linarith)))
  have hb : (8230/1000000 : ℝ) * (R : ℝ)^2 * S ≤
      (R : ℝ) * ((9999/10000 * R) * (10332/1000 * S)) * (1021/1000000 - 22436/100000000) := by
    have hn : (0 : ℝ) ≤ (R : ℝ)^2 * S := by positivity
    linarith only [hn]
  have htail : 2 * enderTailLower R S 10000 I + 8230/1000000 * (R : ℝ)^2 * S ≤
      2 * enderTailLower R S 10000 (22436/100000000) := by
    unfold enderTailLower triangularMass squareMass
    linarith only [hb.trans hc]
  have hm := determinant_mass_489 R S (by omega) (by omega) hu
  unfold enderPrimeMassLower at hm
  linarith only [htail, hm, le_max_left (enderTailLower R S 10000 (22436/100000000)) (0 : ℝ)]

theorem budget_gain_489 (R S : ℕ) (hs : 10000 ≤ S) (hr : 28*S ≤ R) (hu : R ≤ 10000*S) :
    2 * (smallOddValuationMass R S 10000 + enderTailLower R S 10000
      ((9210440367148 / 1000000000000 : ℝ) / 10000 + 99995001 / 1000000000000)) +
      8230/1000000 * (R : ℝ)^2 * S ≤ exactOddPrimeMass R S :=
  gain_489 R S hs hr hu _ (by norm_num)

theorem prime_tail (R : ℕ) : largeReciprocalTail R 10000 ≤ 41/171325 := by
  linarith only [shifted R, potential]

theorem determinant_mass (R S : ℕ) (hr : 2 ≤ R) (hs : 1 ≤ S) (hrs : R ≤ 10000*S) :
    enderPrimeMassLower R S 10000 (41/171325) ≤ exactOddPrimeMass R S :=
  enderPrimeMassLower_le_exact_of_tail R S 10000 _ hr hs (by decide) hrs (prime_tail R)

/-- The comparison is with the unclipped old tail. The new one may be clipped. -/
theorem gain (R S : ℕ) (hs : 10000 ≤ S) (hr : 28*S ≤ R) (hu : R ≤ 10000*S)
    (I : ℝ) (hi : 1021/1000000 ≤ I) :
    2 * (smallOddValuationMass R S 10000 + enderTailLower R S 10000 I) +
      8075/1000000 * (R : ℝ)^2 * S ≤ exactOddPrimeMass R S := by
  have hs' : (10000 : ℝ) ≤ S := by exact_mod_cast hs
  have hr' : (28 : ℝ) * S ≤ R := by exact_mod_cast hr
  have hd : (0 : ℝ) ≤ 1021/1000000 - 41/171325 := by norm_num
  have hl : (9999/10000 : ℝ)*R ≤ (R : ℝ)-1 := by linarith
  have hk : (10332/1000 : ℝ)*S ≤ (S : ℝ)+((R : ℝ)-2)/3 := by linarith
  have hprod := mul_le_mul hl hk (by positivity) (by linarith)
  have hc := mul_le_mul (mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg R : (0 : ℝ) ≤ R))
    (sub_le_sub_right hi (41/171325)) hd
    (mul_nonneg (Nat.cast_nonneg R) (mul_nonneg (by linarith) (by linarith)))
  have hb : (8075/1000000 : ℝ) * (R : ℝ)^2 * S ≤
      (R : ℝ) * ((9999/10000 * R) * (10332/1000 * S)) * (1021/1000000 - 41/171325) := by
    have hn : (0 : ℝ) ≤ (R : ℝ)^2 * S := by positivity
    linarith only [hn]
  have htail : 2 * enderTailLower R S 10000 I + 8075/1000000 * (R : ℝ)^2 * S ≤
      2 * enderTailLower R S 10000 (41/171325) := by
    unfold enderTailLower triangularMass squareMass
    linarith only [hb.trans hc]
  have hm := determinant_mass R S (by omega) (by omega) hu
  unfold enderPrimeMassLower at hm
  linarith only [htail, hm, le_max_left (enderTailLower R S 10000 (41/171325)) (0 : ℝ)]

theorem budget_gain (R S : ℕ) (hs : 10000 ≤ S) (hr : 28*S ≤ R) (hu : R ≤ 10000*S) :
    2 * (smallOddValuationMass R S 10000 + enderTailLower R S 10000
      ((9210440367148 / 1000000000000 : ℝ) / 10000 + 99995001 / 1000000000000)) +
      8075/1000000 * (R : ℝ)^2 * S ≤ exactOddPrimeMass R S :=
  gain R S hs hr hu _ (by norm_num)

end
end TenthDiscriminant.Phase476
#print axioms TenthDiscriminant.Phase476.prime_tail
#print axioms TenthDiscriminant.Phase476.determinant_mass
#print axioms TenthDiscriminant.Phase476.budget_gain

#print axioms TenthDiscriminant.Phase476.budget_gain_489
