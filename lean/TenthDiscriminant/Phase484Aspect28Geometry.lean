import TenthDiscriminant.Phase453RelaxedGeometry

/-! Phase484: aspect-28 geometric transport. Extend the radial mask
from 1600 to 1792 and the block-sum transport to arbitrary aspect.
Phase493 caps the derivative order by the row degree on short rows. -/
namespace TenthDiscriminant.Phase484
open FirstCertificate Phase435 Phase436 Phase443
open scoped BigOperators Classical ComplexConjugate
set_option autoImplicit false
noncomputable section

/-- All block recipes are embedded in the same original row inventory.
The aspect parameter controls only the admissible end of the blocks. -/
theorem block_sum_lower_aspect (aspect q S R lo hi : Nat) (hq : 0 < q)
    (hS : 0 < S) (hhi : hi ≤ aspect*q) (hR : aspect*S ≤ R)
    (f g : Nat → Real)
    (hf : ∀ r ∈ Finset.range R, 0 ≤ f r)
    (hg : ∀ i ∈ Finset.Ico lo hi, ∀ k ∈ Finset.range (S/q),
      g i ≤ f (bandStart q S i+k)) :
    ((S/q : Nat) : Real)*(∑ i ∈ Finset.Ico lo hi,g i) ≤
      ∑ r ∈ Finset.range R,f r := by
  classical
  let T := (Finset.Ico lo hi).product (Finset.range (S/q))
  let w : Nat × Nat → Nat := fun p => bandStart q S p.1+p.2
  have hinj : ∀ x ∈ T, ∀ y ∈ T, w x = w y → x = y := by
    intro x hx y hy he
    obtain ⟨hi',hk⟩ := Finset.mem_product.mp hx
    obtain ⟨hj',hl⟩ := Finset.mem_product.mp hy
    obtain ⟨h1,h2⟩ := blocks_injective q S x.1 y.1 x.2 y.2 hq hS
      (Finset.mem_range.mp hk) (Finset.mem_range.mp hl) he
    exact Prod.ext h1 h2
  have hsub : T.image w ⊆ Finset.range R := by
    intro r hr
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨hi',hk⟩ := Finset.mem_product.mp hp
    have hu := (block_index_bounds q S p.1 p.2 hq (Finset.mem_range.mp hk)).2
    have hlast : p.1+1 ≤ aspect*q := by
      have hh := (Finset.mem_Ico.mp hi').2
      omega
    have hm := Nat.mul_le_mul_right S hlast
    have hc := Nat.mul_le_mul_left q hR
    have hlt : q*w p < q*R := by
      dsimp [w]
      calc
        _ < (p.1+1)*S := hu
        _ ≤ (aspect*q)*S := hm
        _ = q*(aspect*S) := by ring
        _ ≤ q*R := hc
    apply Finset.mem_range.mpr
    by_contra hn
    have hh := Nat.mul_le_mul_left q (show R ≤ w p by omega)
    omega
  calc
    _ = ∑ p ∈ T, g p.1 := by
      dsimp [T]
      rw [Finset.sum_product]
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← Finset.mul_sum]
    _ ≤ ∑ p ∈ T, f (w p) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hi',hk⟩ := Finset.mem_product.mp hp
      exact hg p.1 hi' p.2 hk
    _ = ∑ r ∈ T.image w,f r := (Finset.sum_image hinj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun r hr _ => hf r hr)


def radialBase (S r : Nat) : Real :=
  if 64 ≤ rowIndex S r ∧ rowIndex S r < 1792 then
    Phase442.radialBand (rowIndex S r) else 1

def radialLoss (S r : Nat) : Real := -Real.log (radialBase S r)
theorem radialLoss_nonneg (S r : Nat) : 0 ≤ radialLoss S r := by
  unfold radialLoss radialBase
  split_ifs with h
  · exact neg_nonneg.mpr (Real.log_nonpos (Phase442.radialBand_pos _).le
      (Phase442.radialBand_le_one _ h.1))
  · simp


theorem radialBase_pos (S r : Nat) : 0 < radialBase S r := by
  unfold radialBase
  split_ifs
  · exact Phase442.radialBand_pos _
  · norm_num

theorem banded_ordinary_jet (rho S r s j : Nat) (hrho : 1000 ≤ rho)
    (hS : 0 < S) (hs : s < S) (hj : j < S) (hjr : j ≤ r)
    (z : Complex) (hz : ‖z‖ ≤ rho) :
    ‖RadialJetMajorant.jet (rho^2/2 : Nat) r s j z‖ ≤
      radialBase S r^s*(r.descFactorial j : Real)*(rho : Real)^(r+s-j) := by
  unfold radialBase
  split_ifs with h
  · exact Phase442.banded_ordinary_jet rho S r s j (rowIndex S r) hrho hS hs hj
      h.1 (by unfold rowIndex; exact Nat.div_mul_le_self _ _) hjr z hz
  · simpa only [one_pow,one_mul] using
      RadialJetMajorant.ordinary_jet_no_loss rho (by omega) r s j hjr z hz


set_option maxRecDepth 20000 in
set_option maxHeartbeats 2400000 in
theorem finite_radial_sum_462 :
    (∑ i ∈ Finset.Ico 64 1792,Phase443.radialFloor i) = 1007750212450037 := by
  decide +kernel

theorem radial_sum_lower_462 (R S : Nat) (hS : 0 < S) (hR : 28*S ≤ R) :
    ((S/64 : Nat) : Real)*(1007750212450037/1000000000000 : Real) ≤
      ∑ r ∈ Finset.range R,radialLoss S r := by
  have hs := block_sum_lower_aspect 28 64 S R 64 1792 (by decide) hS (by decide) hR
    (radialLoss S) (fun i => (radialFloor i : Real)/1000000000000)
    (fun r _ => radialLoss_nonneg S r) (by
      intro i hi k hk
      obtain ⟨hil,hih⟩ := Finset.mem_Ico.mp hi
      have he := block_band 64 S i k (by decide) hS (Finset.mem_range.mp hk)
      unfold radialLoss radialBase rowIndex
      rw [he,if_pos ⟨hil,hih⟩]
      exact Phase443.radial_prefix_lower i hil)
  rw [← Finset.sum_div,← Nat.cast_sum,finite_radial_sum_462] at hs
  exact hs


/-- A row beyond the old aspect-25 mask still receives the radial
gain in the new chart. This test catches stale mask inheritance. -/
theorem extended_mask_control : radialBase 64 1600 = Phase442.radialBand 1600 ∧
    Phase443.radialBase 64 1600 = 1 := by
  norm_num [radialBase,Phase443.radialBase,Phase443.rowIndex]


set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
theorem finite_reciprocal_sum_462 :
    (∑ i ∈ Finset.Ico 79 1792, 1000000000000/(i+1)) = 3115602970631 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
theorem finite_square_reciprocal_sum_462 :
    (∑ i ∈ Finset.Ico 79 1792, 64*1000000000000/(i+1)^2) = 769316509196 := by
  decide +kernel

theorem factorial_block_geometry_462 (rho S i k : Nat) (hS : 0 < S)
    (hrho : 64*rho ≤ 15*S) (hi : 79 ≤ i) (hk : k < S/64) :
    rho+S ≤ bandStart 64 S i+k ∧
      (0 : Real) < ((bandStart 64 S i+k : Nat) : Real) ∧
      (64 : Real)*(bandStart 64 S i+k : Nat) < (i+1 : Nat)*(S : Real) := by
  obtain ⟨hl,hu⟩ := block_index_bounds 64 S i k (by decide) hk
  have hm := Nat.mul_le_mul_right S hi
  have ha : rho+S ≤ bandStart 64 S i+k := by omega
  exact ⟨ha,by exact_mod_cast (show 0 < bandStart 64 S i+k by omega),
    by exact_mod_cast hu⟩

theorem inv_sum_lower_462 (rho R S : Nat) (hS : 0 < S)
    (hR : 28*S ≤ R) (hrho : 64*rho ≤ 15*S) :
    ((S/64 : Nat) : Real)*(64/(S : Real))*
      (3115602970631/1000000000000 : Real) ≤
      ∑ r ∈ Finset.range R,invActive rho S r := by
  have hsR : (0 : Real) < S := by exact_mod_cast hS
  have hs := block_sum_lower_aspect 28 64 S R 79 1792 (by decide) hS (by decide) hR
    (invActive rho S)
    (fun i => (64/(S : Real))*(((1000000000000/(i+1) : Nat) : Real)/1000000000000))
    (fun r _ => invActive_nonneg rho S r) (by
      intro i hi k hk
      obtain ⟨ha,hp,hu⟩ := factorial_block_geometry_462 rho S i k hS hrho
        (Finset.mem_Ico.mp hi).1 (Finset.mem_range.mp hk)
      have hd : (0 : Real) < ((i+1 : Nat) : Real) := by positivity
      have hround := scaled_floor_le 1000000000000 1 (i+1) (by decide) (by omega)
      norm_num only [Nat.mul_one,Nat.cast_one] at hround
      have hh := mul_le_mul_of_nonneg_left hround
        (show 0 ≤ 64/(S : Real) by positivity)
      unfold invActive
      rw [if_pos ha]
      apply hh.trans
      calc
        _ = 64/((S : Real)*((i+1 : Nat) : Real)) := by
          field_simp [hsR.ne',hd.ne'] <;> ring
        _ ≤ _ := by
          apply (div_le_div_iff₀ (mul_pos hsR hd) hp).2
          nlinarith only [hu])
  rw [← Finset.mul_sum,← Finset.sum_div,← Nat.cast_sum,finite_reciprocal_sum_462] at hs
  convert hs using 1 <;> ring

theorem invSq_sum_lower_462 (rho R S : Nat) (hS : 0 < S)
    (hR : 28*S ≤ R) (hrho : 64*rho ≤ 15*S) :
    ((S/64 : Nat) : Real)*(64/(S : Real)^2)*
      (769316509196/1000000000000 : Real) ≤
      ∑ r ∈ Finset.range R,invSqActive rho S r := by
  have hsR : (0 : Real) < S := by exact_mod_cast hS
  have hs := block_sum_lower_aspect 28 64 S R 79 1792 (by decide) hS (by decide) hR
    (invSqActive rho S)
    (fun i => (64/(S : Real)^2)*
      (((64*1000000000000/(i+1)^2 : Nat) : Real)/1000000000000))
    (fun r _ => invSqActive_nonneg rho S r) (by
      intro i hi k hk
      obtain ⟨ha,hp,hu⟩ := factorial_block_geometry_462 rho S i k hS hrho
        (Finset.mem_Ico.mp hi).1 (Finset.mem_range.mp hk)
      have hd : (0 : Real) < ((i+1 : Nat) : Real) := by positivity
      have hround := scaled_floor_le 1000000000000 64 ((i+1)^2) (by decide) (by positivity)
      have hh := mul_le_mul_of_nonneg_left hround
        (show 0 ≤ 64/(S : Real)^2 by positivity)
      unfold invSqActive
      rw [if_pos ha]
      have hh' : (64/(S : Real)^2)*
          (((64*1000000000000/(i+1)^2 : Nat) : Real)/1000000000000) ≤
          (64/(S : Real)^2)*(64/(((i+1 : Nat) : Real)^2)) := by
        simpa only [Nat.cast_ofNat,Nat.cast_pow,Nat.mul_comm] using hh
      apply hh'.trans
      have hsq := pow_le_pow_left₀ (by positivity :
        0 ≤ (64 : Real)*(bandStart 64 S i+k : Nat))
        hu.le 2
      calc
        _ = 4096/((S : Real)^2*((i+1 : Nat) : Real)^2) := by
          field_simp [hsR.ne',hd.ne'] <;> ring
        _ ≤ _ := by
          apply (div_le_div_iff₀ (mul_pos (sq_pos_of_pos hsR) (sq_pos_of_pos hd))
            (sq_pos_of_pos hp)).2
          nlinarith only [hsq])
  rw [← Finset.mul_sum,← Finset.sum_div,← Nat.cast_sum,finite_square_reciprocal_sum_462] at hs
  convert hs using 1 <;> ring



theorem cast_floor_uniform_462 (S q : Nat) (hq : 0 < q) (hS : 12000000 ≤ S) :
    ((1/(q : Real))-1/12000000)*(S : Real) ≤ ((S/q : Nat) : Real) := by
  have hqR : (0 : Real) < q := by exact_mod_cast hq
  have hS0 : (12000000 : Real) ≤ S := by exact_mod_cast hS
  have hn : S ≤ q*(S/q)+q := by
    have hdiv := Nat.mod_add_div S q
    have hmod := Nat.mod_lt S hq
    omega
  have hc : (S : Real) ≤ (q : Real)*((S/q : Nat) : Real)+q := by exact_mod_cast hn
  have hd : (S : Real)/(q : Real) ≤ ((S/q : Nat) : Real)+1 := by
    apply (div_le_iff₀ hqR).2
    nlinarith only [hc]
  have he : ((1/(q : Real))-1/12000000)*(S : Real) =
      (S : Real)/(q : Real)-(S : Real)/12000000 := by ring
  rw [he]
  linarith only [hd,hS0]



theorem normalized_penalty_lower (rho R S : Nat) (hS : 12000000 ≤ S)
    (hR : 28*S ≤ R) (hK : (R : Real) ≤ (28000004/1000000 : Real)*S)
    (hrho : 64*rho ≤ 15*S) :
    (2438/100000 : Real) ≤
      (((S : Real)-1)*(∑ r ∈ Finset.range R,radialLoss S r) +
       factLinear S*(∑ r ∈ Finset.range R,invActive rho S r) +
       factQuadratic S*(∑ r ∈ Finset.range R,invSqActive rho S r))/(R : Real)^2 := by
  have hsN : 0 < S := by omega
  have hrN : 0 < R := by omega
  have hs : (0 : Real) < S := by exact_mod_cast hsN
  have hr : (0 : Real) < R := by exact_mod_cast hrN
  have hs0 : (12000000 : Real) ≤ S := by exact_mod_cast hS
  let A : Real := 1-1/12000000
  let B : Real := 1-2/12000000
  let C : Real := 2-3/12000000
  let E : Real := 1-64/12000000
  let M0 : Real := 1007750212450037/1000000000000
  let M1 : Real := 3115602970631/1000000000000
  let M2 : Real := 769316509196/1000000000000
  let c0 : Real := A*(1/64-1/12000000)*M0
  let c1 : Real := A*B*E*M1
  let c2 : Real := A*B*C*E*M2/6
  have ha : A*(S : Real) ≤ (S : Real)-1 := by dsimp [A]; linarith
  have hb : B*(S : Real) ≤ (S : Real)-2 := by dsimp [B]; linarith
  have hc : C*(S : Real) ≤ 2*(S : Real)-3 := by dsimp [C]; linarith
  have h64 := cast_floor_uniform_462 S 64 (by decide) hS
  have hrad : ((S/64 : Nat) : Real)*M0 ≤
      ∑ r ∈ Finset.range R,radialLoss S r :=
    radial_sum_lower_462 R S hsN hR
  have hfirst := inv_sum_lower_462 rho R S hsN hR hrho
  have hsecond := invSq_sum_lower_462 rho R S hsN hR hrho
  have hradsum : (1/64-1/12000000 : Real)*S*M0 ≤
      ∑ r ∈ Finset.range R,radialLoss S r := by
    apply (mul_le_mul_of_nonneg_right h64 (by dsimp [M0]; norm_num)).trans
    exact hrad
  have h64a : E ≤ ((S/64 : Nat) : Real)*(64/(S : Real)) := by
    have hm := mul_le_mul_of_nonneg_right h64
      (by positivity : 0 ≤ 64/(S : Real))
    change ((1/64-1/12000000 : Real)*(S : Real))*(64/(S : Real)) ≤
      ((S/64 : Nat) : Real)*(64/(S : Real)) at hm
    have he : ((1/64-1/12000000 : Real)*(S : Real))*(64/(S : Real))=E := by
      dsimp [E]
      field_simp [hs.ne'] <;> ring
    rw [he] at hm
    exact hm
  have hfirstsum : E*M1 ≤ ∑ r ∈ Finset.range R,invActive rho S r :=
    (mul_le_mul_of_nonneg_right h64a (by dsimp [M1]; norm_num)).trans hfirst
  have h64b : E/(S : Real) ≤ ((S/64 : Nat) : Real)*(64/(S : Real)^2) := by
    have hm := div_le_div_of_nonneg_right h64a hs.le
    have he : ((S/64 : Nat) : Real)*(64/(S : Real))/(S : Real) =
        ((S/64 : Nat) : Real)*(64/(S : Real)^2) := by
      field_simp [hs.ne'] <;> ring <;> simp
    rw [he] at hm
    exact hm
  have hsecondsum : E/(S : Real)*M2 ≤ ∑ r ∈ Finset.range R,invSqActive rho S r :=
    (mul_le_mul_of_nonneg_right h64b (by dsimp [M2]; norm_num)).trans hsecond
  have h0 : c0*(S : Real)^2 ≤ ((S : Real)-1)*
      (∑ r ∈ Finset.range R,radialLoss S r) := by
    have hm := mul_le_mul ha hradsum
      (mul_nonneg (mul_nonneg (by norm_num : (0 : Real) ≤ 1/64-1/12000000)
        hs.le) (by dsimp [M0]; norm_num))
      (by linarith : 0 ≤ (S : Real)-1)
    convert hm using 1 <;> dsimp [c0] <;> ring
  have hlin : A*S*(B*S) ≤ factLinear S := by
    unfold factLinear
    exact mul_le_mul ha hb (by dsimp [B]; positivity) (by linarith)
  have h1 : c1*(S : Real)^2 ≤ factLinear S*
      (∑ r ∈ Finset.range R,invActive rho S r) := by
    have hm := mul_le_mul hlin hfirstsum
      (by dsimp [E,M1]; positivity)
      (by unfold factLinear; apply mul_nonneg <;> linarith)
    convert hm using 1 <;> dsimp [c1] <;> ring
  have hquad : (A*S*(B*S))*(C*S)/6 ≤ factQuadratic S := by
    unfold factQuadratic
    exact div_le_div_of_nonneg_right
      (mul_le_mul hlin hc (by dsimp [C]; positivity)
        (by unfold factLinear; apply mul_nonneg <;> linarith)) (by norm_num)
  have h2 : c2*(S : Real)^2 ≤ factQuadratic S*
      (∑ r ∈ Finset.range R,invSqActive rho S r) := by
    have hqnonneg : 0 ≤ factQuadratic S := by
      unfold factQuadratic factLinear
      exact div_nonneg
        (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
        (by norm_num)
    have hm := mul_le_mul hquad hsecondsum
      (by dsimp [E,M2]; positivity) hqnonneg
    calc
      _ = (A*S*(B*S))*(C*S)/6*(E/(S : Real)*M2) := by
        dsimp [c2]
        field_simp [hs.ne'] <;> ring <;> simp
      _ ≤ _ := hm
  have hR2 : (R : Real)^2 ≤ (28000004/1000000 : Real)^2*(S : Real)^2 := by
    have hh := pow_le_pow_left₀ hr.le hK 2
    simpa only [mul_pow] using hh
  have hcoef : (2438/100000 : Real)*(28000004/1000000)^2 ≤ c0+c1+c2 := by
    norm_num [c0,c1,c2,A,B,C,E,M0,M1,M2]
  have hmul := mul_le_mul_of_nonneg_right hcoef (sq_nonneg (S : Real))
  have hmulR := mul_le_mul_of_nonneg_left hR2
    (by norm_num : (0 : Real) ≤ 2438/100000)
  apply (le_div_iff₀ (sq_pos_of_pos hr)).2
  calc
    (2438/100000 : Real)*(R : Real)^2 ≤
        (2438/100000 : Real)*((28000004/1000000 : Real)^2*(S : Real)^2) := hmulR
    _ = ((2438/100000 : Real)*(28000004/1000000 : Real)^2)*(S : Real)^2 := by ring
    _ ≤ (c0+c1+c2)*(S : Real)^2 := hmul
    _ = c0*(S : Real)^2+c1*(S : Real)^2+c2*(S : Real)^2 := by ring
    _ ≤ _ := add_le_add (add_le_add h0 h1) h2





/-- On short rows, jets of order greater than r vanish. This band
is disjoint from the long-row factorial correction (rho + S ≤ r). -/
def shortBand (rho S r : ℕ) : Prop := 3*S ≤ 8*r ∧ r < S ∧ 8*rho ≤ 5*r

/-- A discrete antiderivative of log, shifted to include degree zero. -/
def jetPotential (rho r : ℕ) : ℝ :=
  ((r : ℝ)+1)*Real.log (((r : ℝ)+1)/rho) - ((r : ℝ)+1) + rho

theorem potential_nonneg (rho r : ℕ) (hp : 0 < rho) : 0 ≤ jetPotential rho r := by
  have h : (0 : ℝ) < rho := by exact_mod_cast hp
  have hx : (0 : ℝ) < (r : ℝ)+1 := by positivity
  have ht := Real.log_le_sub_one_of_pos (div_pos h hx)
  rw [Real.log_div h.ne' hx.ne'] at ht
  have hh := (le_div_iff₀ hx).mp (show Real.log rho - Real.log ((r : ℝ)+1) + 1 ≤
      (rho : ℝ)/((r : ℝ)+1) by linarith)
  unfold jetPotential
  rw [Real.log_div hx.ne' h.ne']
  linarith only [hh]

theorem potential_step (rho r : ℕ) (hp : 0 < rho) :
    Real.log (((r : ℝ)+1)/rho) + jetPotential rho r ≤ jetPotential rho (r+1) := by
  have h : (0 : ℝ) < rho := by exact_mod_cast hp
  have hx : (0 : ℝ) < (r : ℝ)+1 := by positivity
  have hy : (0 : ℝ) < (r : ℝ)+1+1 := by positivity
  have ht := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at ht
  have hh := (le_div_iff₀ hy).mp (show Real.log ((r : ℝ)+1) - Real.log ((r : ℝ)+1+1) + 1 ≤
      ((r : ℝ)+1)/((r : ℝ)+1+1) by linarith)
  unfold jetPotential
  push_cast
  rw [Real.log_div hx.ne' h.ne', Real.log_div hy.ne' h.ne']
  linarith only [hh]

theorem falling_exp (rho r j : ℕ) (hp : 0 < rho) (hj : j ≤ r) :
    (r.descFactorial j : ℝ)/(rho : ℝ)^j ≤ Real.exp (jetPotential rho r) := by
  induction j generalizing r with
  | zero =>
    simp only [Nat.descFactorial_zero, Nat.cast_one, pow_zero, div_one]
    linarith [Real.add_one_le_exp (jetPotential rho r), potential_nonneg rho r hp]
  | succ j ih =>
    cases r with
    | zero => omega
    | succ r =>
      have h : (0 : ℝ) < rho := by exact_mod_cast hp
      have hb : (0 : ℝ) < ((r : ℝ)+1)/rho := by positivity
      have hm := mul_le_mul_of_nonneg_left (ih r (by omega)) hb.le
      have ht := Real.exp_le_exp.mpr (potential_step rho r hp)
      rw [Real.exp_add, Real.exp_log hb] at ht
      rw [Nat.succ_descFactorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
      rw [div_mul_div_comm, mul_comm (rho : ℝ)] at hm
      exact hm.trans ht

theorem potential_upper (rho r : ℕ) (hp : 1000 ≤ rho) (hr : 0 < r) :
    jetPotential rho r ≤ (r : ℝ)*Real.log ((r : ℝ)/rho) - r + rho + ((r : ℝ)+1)/1000 := by
  have h : (1000 : ℝ) ≤ rho := by exact_mod_cast hp
  have h0 : (0 : ℝ) < rho := by linarith
  have hx : (0 : ℝ) < r := by exact_mod_cast hr
  have hy : (0 : ℝ) < (r : ℝ)+1 := by positivity
  have ht := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at ht
  have hh := (le_div_iff₀ hx).mp (show Real.log ((r : ℝ)+1) - Real.log r + 1 ≤
      ((r : ℝ)+1)/r by linarith)
  have hl := Real.log_le_sub_one_of_pos (div_pos hy h0)
  rw [Real.log_div hy.ne' h0.ne'] at hl
  have hu := div_le_div_of_nonneg_left hy.le (by norm_num : (0 : ℝ) < 1000) h
  unfold jetPotential
  rw [Real.log_div hy.ne' h0.ne', Real.log_div hx.ne' h0.ne']
  linarith only [hh,hl,hu]

def cappedFactor (rho S r : ℕ) : ℝ :=
  if shortBand rho S r then Real.exp (2*jetPotential rho r)
  else Phase434.derivativeFactor rho S r

def baseCredit (rho S r : ℕ) : ℝ :=
  if shortBand rho S r then (1529/1000 : ℝ)*S - (112/100 : ℝ)*((S : ℝ)-1-r) else 0

theorem cappedFactor_pos (rho S r : ℕ) (hp : 0 < rho) (hs : 1 ≤ S) :
    0 < cappedFactor rho S r := by
  unfold cappedFactor
  split_ifs with h
  · exact Real.exp_pos _
  · exact Phase434.derivativeFactor_pos rho S r hp hs

theorem original_derivative_square_le (rho S r j : Nat) (hrho : 0 < rho)
    (hS : 7800000 ≤ S) (_hrhoS : rho ≤ S)
    (hj : j < S) (hjr : j ≤ r) :
    ((r.descFactorial j : Real)/(rho : Real)^j)^2 ≤ Phase434.derivativeFactor rho S r := by
  unfold Phase434.derivativeFactor
  split_ifs with hlong
  · exact pow_le_pow_left₀ (by positivity)
      (Phase434.falling_ratio_monotone rho r (S-1) j hrho (by omega) (by omega)) 2
  · have h := radial_derivative_term_le rho r 0 S j hrho hjr hj
    rw [Phase434.factorial_term_identity rho r 0 j hrho hjr] at h
    have hp : (0 : Real) < rho := by exact_mod_cast hrho
    exact (mul_le_mul_left (pow_pos hp (2*(r+0)))).1 h

theorem derivative_square_le_515 (rho S r j : Nat) (hrho : 0 < rho)
    (hS : 7800000 ≤ S) (_hrhoS : rho ≤ S)
    (hj : j < S) (hjr : j ≤ r) :
    ((r.descFactorial j : Real)/(rho : Real)^j)^2 ≤ cappedFactor rho S r := by
  unfold cappedFactor
  split_ifs with h
  · rw [two_mul, Real.exp_add, ← sq]
    exact pow_le_pow_left₀ (by positivity) (falling_exp rho r j hrho hjr) 2
  · exact original_derivative_square_le rho S r j hrho hS _hrhoS hj hjr

theorem derivative_square_le_514 (rho S r j : Nat) (hrho : 0 < rho)
    (hS : 7900000 ≤ S) (_hrhoS : rho ≤ S)
    (hj : j < S) (hjr : j ≤ r) :
    ((r.descFactorial j : Real)/(rho : Real)^j)^2 ≤ cappedFactor rho S r := by
  exact derivative_square_le_515 rho S r j hrho (by omega) _hrhoS hj hjr

theorem derivative_square_le_513 (rho S r j : Nat) (hrho : 0 < rho)
    (hS : 8300000 ≤ S) (_hrhoS : rho ≤ S)
    (hj : j < S) (hjr : j ≤ r) :
    ((r.descFactorial j : Real)/(rho : Real)^j)^2 ≤ cappedFactor rho S r := by
  exact derivative_square_le_515 rho S r j hrho (by omega) _hrhoS hj hjr

theorem derivative_square_le_512 (rho S r j : Nat) (hrho : 0 < rho)
    (hS : 8500000 ≤ S) (_hrhoS : rho ≤ S)
    (hj : j < S) (hjr : j ≤ r) :
    ((r.descFactorial j : Real)/(rho : Real)^j)^2 ≤ cappedFactor rho S r := by
  exact derivative_square_le_515 rho S r j hrho (by omega) _hrhoS hj hjr

theorem derivative_square_le_511 (rho S r j : Nat) (hrho : 0 < rho)
    (hS : 8750000 ≤ S) (_hrhoS : rho ≤ S)
    (hj : j < S) (hjr : j ≤ r) :
    ((r.descFactorial j : Real)/(rho : Real)^j)^2 ≤ cappedFactor rho S r := by
  exact derivative_square_le_515 rho S r j hrho (by omega) _hrhoS hj hjr

theorem derivative_square_le_510 (rho S r j : Nat) (hrho : 0 < rho)
    (hS : 8900000 ≤ S) (_hrhoS : rho ≤ S)
    (hj : j < S) (hjr : j ≤ r) :
    ((r.descFactorial j : Real)/(rho : Real)^j)^2 ≤ cappedFactor rho S r := by
  exact derivative_square_le_515 rho S r j hrho (by omega) _hrhoS hj hjr

theorem derivative_square_le (rho S r j : Nat) (hrho : 0 < rho)
    (hS : 9000000 ≤ S) (_hrhoS : rho ≤ S)
    (hj : j < S) (hjr : j ≤ r) :
    ((r.descFactorial j : Real)/(rho : Real)^j)^2 ≤ cappedFactor rho S r := by
  exact derivative_square_le_515 rho S r j hrho (by omega) _hrhoS hj hjr

theorem baseCredit_sum (rho R S : ℕ) (hS : 12000000 ≤ S)
    (hR : 28*S ≤ R) (hK : (R : ℝ) ≤ (28000004/1000000 : ℝ)*S)
    (hg : 64*rho ≤ 15*S) :
    (938/1000000 : ℝ)*(R : ℝ)^2 ≤ ∑ r ∈ Finset.range R, baseCredit rho S r := by
  let f := fun i : ℕ => S-1-i
  have hi : Set.InjOn f (↑(Finset.range (5*S/8)) : Set ℕ) := by
    intro i hi j hj he
    simp only [Finset.mem_coe, Finset.mem_range, f] at hi hj he
    omega
  have hsub : (Finset.range (5*S/8)).image f ⊆ Finset.range R := by
    apply Finset.image_subset_iff.mpr
    intro i _
    simp only [Finset.mem_range, f]
    omega
  have hsum : (∑ r ∈ (Finset.range (5*S/8)).image f, baseCredit rho S r) =
      (∑ i ∈ Finset.range (5*S/8), ((1529/1000 : ℝ)*S - (112/100 : ℝ)*i)) := by
    rw [Finset.sum_image hi]
    apply Finset.sum_congr rfl
    intro i h
    have hl := Finset.mem_range.mp h
    have hb : shortBand rho S (f i) := by unfold shortBand f; omega
    rw [baseCredit, if_pos hb]
    have he : (f i : ℝ) + 1 + i = S := by
      exact_mod_cast (show f i + 1 + i = S by unfold f; omega)
    linarith only [he]
  have hle : (∑ r ∈ (Finset.range (5*S/8)).image f, baseCredit rho S r) ≤
      ∑ r ∈ Finset.range R, baseCredit rho S r := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro r _ _
      unfold baseCredit
      split_ifs with h
      · have hr : (r : ℝ)+1 ≤ S := by exact_mod_cast (show r+1 ≤ S from h.2.1)
        linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
      · exact le_rfl
  apply le_trans _ hle
  rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Finset.mul_sum, sum_linear_real]
  have h1 : (624/1000 : ℝ)*S ≤ ((5*S/8 : ℕ) : ℝ)-1 := by
    have h : 624*S+1000 ≤ 1000*(5*S/8) := by omega
    have hh : (624 : ℝ)*S+1000 ≤ 1000*((5*S/8 : ℕ) : ℝ) := by exact_mod_cast h
    linarith
  have h2 := pow_le_pow_left₀ (Nat.cast_nonneg R : (0 : ℝ) ≤ R) hK 2
  have h4 : (1 : ℝ) ≤ ((5*S/8 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 5*S/8 by omega)
  have hu : 8*((5*S/8 : ℕ) : ℝ) ≤ 5*S := by exact_mod_cast (show 8*(5*S/8) ≤ 5*S by omega)
  have h5 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg S)
  have h6 := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (5*S/8))
  nlinarith only [h2,h4,h5,h6,sq_nonneg (S : ℝ),(Nat.cast_nonneg S : (0 : ℝ) ≤ S)]

/-- On the inner half, log(r/rho) is at least 0.75 instead of 0.44.
Only the difference enters this additional term. -/
def innerCredit (rho S r : ℕ) : ℝ :=
  if shortBand rho S r then
    if S ≤ 2*r then (62/100 : ℝ)*((S : ℝ)-1-r) else 0
  else 0

/-- For r ≥ 5S/8, the ratio r/rho is at least 8/3.
The extra term accounts for the increase from 0.75 to 0.94. -/
def upperCredit (rho S r : ℕ) : ℝ :=
  if shortBand rho S r then
    if 5*S ≤ 8*r then (38/100 : ℝ)*((S : ℝ)-1-r) else 0
  else 0

def shortCredit (rho S r : ℕ) : ℝ := baseCredit rho S r + innerCredit rho S r + upperCredit rho S r

theorem innerCredit_sum (rho R S : ℕ) (hS : 12000000 ≤ S)
    (hR : 28*S ≤ R) (hK : (R : ℝ) ≤ (28000004/1000000 : ℝ)*S)
    (hg : 64*rho ≤ 15*S) :
    (98/1000000 : ℝ)*(R : ℝ)^2 ≤ ∑ r ∈ Finset.range R, innerCredit rho S r := by
  let f := fun i : ℕ => S-1-i
  have hi : Set.InjOn f (↑(Finset.range (S/2)) : Set ℕ) := by
    intro i hi j hj he
    simp only [Finset.mem_coe, Finset.mem_range, f] at hi hj he
    omega
  have hsub : (Finset.range (S/2)).image f ⊆ Finset.range R := by
    apply Finset.image_subset_iff.mpr
    intro i _
    simp only [Finset.mem_range, f]
    omega
  have hsum : (∑ r ∈ (Finset.range (S/2)).image f, innerCredit rho S r) =
      (∑ i ∈ Finset.range (S/2), ((62/100 : ℝ)*i)) := by
    rw [Finset.sum_image hi]
    apply Finset.sum_congr rfl
    intro i h
    have hl := Finset.mem_range.mp h
    have hb : shortBand rho S (f i) := by unfold shortBand f; omega
    have hc : S ≤ 2*f i := by unfold f; omega
    rw [innerCredit, if_pos hb, if_pos hc]
    have he : (f i : ℝ) + 1 + i = S := by
      exact_mod_cast (show f i + 1 + i = S by unfold f; omega)
    linarith only [he]
  have hle : (∑ r ∈ (Finset.range (S/2)).image f, innerCredit rho S r) ≤
      ∑ r ∈ Finset.range R, innerCredit rho S r := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro r _ _
      unfold innerCredit
      split_ifs with h hc
      · have hr : (r : ℝ)+1 ≤ S := by exact_mod_cast (show r+1 ≤ S from h.2.1)
        linarith only [hr]
      · exact le_rfl
      · exact le_rfl
  apply le_trans _ hle
  rw [hsum, ← Finset.mul_sum, sum_linear_real]
  have h1 : (499/1000 : ℝ)*S ≤ ((S/2 : ℕ) : ℝ)-1 := by
    have h : 499*S+1000 ≤ 1000*(S/2) := by omega
    have hh : (499 : ℝ)*S+1000 ≤ 1000*((S/2 : ℕ) : ℝ) := by exact_mod_cast h
    linarith
  have h2 := pow_le_pow_left₀ (Nat.cast_nonneg R : (0 : ℝ) ≤ R) hK 2
  have h3 := mul_le_mul h1 (show (499/1000 : ℝ)*S ≤ ((S/2 : ℕ) : ℝ) by linarith)
    (by positivity) (show 0 ≤ ((S/2 : ℕ) : ℝ)-1 by linarith [Nat.cast_nonneg (α := ℝ) S])
  nlinarith only [h2,h3,sq_nonneg (S : ℝ)]

theorem upperCredit_sum (rho R S : ℕ) (hS : 12000000 ≤ S)
    (hR : 28*S ≤ R) (hK : (R : ℝ) ≤ (28000004/1000000 : ℝ)*S)
    (hg : 64*rho ≤ 15*S) :
    (33/1000000 : ℝ)*(R : ℝ)^2 ≤ ∑ r ∈ Finset.range R, upperCredit rho S r := by
  let f := fun i : ℕ => S-1-i
  have hi : Set.InjOn f (↑(Finset.range (3*S/8)) : Set ℕ) := by
    intro i hi j hj he
    simp only [Finset.mem_coe, Finset.mem_range, f] at hi hj he
    omega
  have hsub : (Finset.range (3*S/8)).image f ⊆ Finset.range R := by
    apply Finset.image_subset_iff.mpr
    intro i _
    simp only [Finset.mem_range, f]
    omega
  have hsum : (∑ r ∈ (Finset.range (3*S/8)).image f, upperCredit rho S r) =
      (∑ i ∈ Finset.range (3*S/8), ((38/100 : ℝ)*i)) := by
    rw [Finset.sum_image hi]
    apply Finset.sum_congr rfl
    intro i h
    have hl := Finset.mem_range.mp h
    have hb : shortBand rho S (f i) := by unfold shortBand f; omega
    have hc : 5*S ≤ 8*f i := by unfold f; omega
    rw [upperCredit, if_pos hb, if_pos hc]
    have he : (f i : ℝ) + 1 + i = S := by
      exact_mod_cast (show f i + 1 + i = S by unfold f; omega)
    linarith only [he]
  have hle : (∑ r ∈ (Finset.range (3*S/8)).image f, upperCredit rho S r) ≤
      ∑ r ∈ Finset.range R, upperCredit rho S r := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro r _ _
      unfold upperCredit
      split_ifs with h hc
      · have hr : (r : ℝ)+1 ≤ S := by exact_mod_cast (show r+1 ≤ S from h.2.1)
        linarith only [hr]
      · exact le_rfl
      · exact le_rfl
  apply le_trans _ hle
  rw [hsum, ← Finset.mul_sum, sum_linear_real]
  have h1 : (374/1000 : ℝ)*S ≤ ((3*S/8 : ℕ) : ℝ)-1 := by
    have h : 374*S+1000 ≤ 1000*(3*S/8) := by omega
    have hh : (374 : ℝ)*S+1000 ≤ 1000*((3*S/8 : ℕ) : ℝ) := by exact_mod_cast h
    linarith
  have h2 := pow_le_pow_left₀ (Nat.cast_nonneg R : (0 : ℝ) ≤ R) hK 2
  have h3 := mul_le_mul h1 (show (374/1000 : ℝ)*S ≤ ((3*S/8 : ℕ) : ℝ) by linarith)
    (by positivity) (show 0 ≤ ((3*S/8 : ℕ) : ℝ)-1 by linarith [Nat.cast_nonneg (α := ℝ) S])
  nlinarith only [h2,h3,sq_nonneg (S : ℝ)]

theorem shortCredit_sum (rho R S : ℕ) (hS : 12000000 ≤ S)
    (hR : 28*S ≤ R) (hK : (R : ℝ) ≤ (28000004/1000000 : ℝ)*S)
    (hg : 64*rho ≤ 15*S) :
    (1069/1000000 : ℝ)*(R : ℝ)^2 ≤ ∑ r ∈ Finset.range R, shortCredit rho S r := by
  unfold shortCredit
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  linarith only [baseCredit_sum rho R S hS hR hK hg, innerCredit_sum rho R S hS hR hK hg,
    upperCredit_sum rho R S hS hR hK hg]

def rowSquareBound (rho S r s : Nat) : Real :=
  radialBase S r^(2*s)*
    ((rho : Real)^(2*(r+s))*cappedFactor rho S r)

theorem rowSquareBound_pos (rho S r s : Nat) (hrho : 0 < rho)
    (hS : 1 ≤ S) : 0 < rowSquareBound rho S r s := by
  have hr : (0 : Real) < rho := by exact_mod_cast hrho
  exact mul_pos (pow_pos (radialBase_pos S r) _)
    (mul_pos (pow_pos hr _) (cappedFactor_pos rho S r hrho hS))

/-- The radial and factorial factors coexist in one inequality on the
same squared jet, so there is no addition of overlapping divisors or
assumption that separate maxima occur at the same column. -/
theorem actual_jet_square (rho S r s j : Nat) (hrho : 1000 ≤ rho)
    (hS : 7800000 ≤ S) (hrhoS : rho ≤ S) (hs : s < S) (hj : j < S)
    (z : Complex) (hz : ‖z‖ ≤ rho) :
    ‖RadialJetMajorant.jet (rho^2/2 : Nat) r s j z‖^2 ≤
      rowSquareBound rho S r s := by
  have hp : 0 < rho := by omega
  have hb : 0 ≤ radialBase S r^(2*s) := pow_nonneg (radialBase_pos S r).le _
  by_cases hjr : j ≤ r
  · have h := banded_ordinary_jet rho S r s j hrho (by omega) hs hj hjr z hz
    have hsq : ‖RadialJetMajorant.jet (rho^2/2 : Nat) r s j z‖^2 ≤
        radialBase S r^(2*s)*((r.descFactorial j : Real)^2*
          (rho : Real)^(2*(r+s-j))) := by
      have hx := pow_le_pow_left₀ (norm_nonneg _) h 2
      convert hx using 1
      simp only [mul_pow,← pow_mul,Nat.mul_comm s 2,Nat.mul_comm (r+s-j) 2]
      ring
    apply hsq.trans
    unfold rowSquareBound
    apply mul_le_mul_of_nonneg_left _ hb
    rw [Phase434.factorial_term_identity rho r s j hp hjr]
    exact mul_le_mul_of_nonneg_left (derivative_square_le_515 rho S r j hp hS hrhoS hj hjr)
      (by positivity)
  · rw [RadialJetMajorant.high_jet_zero _ r s j (by omega) z]
    simpa using (rowSquareBound_pos rho S r s hp (by omega)).le

theorem actual_diagonal_515 (Q : Finset (Int × Int)) (D R S rho : Nat)
    (hrho : 1000 ≤ rho) (hS : 7800000 ≤ S) (hrhoS : rho ≤ S)
    (hbound : ∀ q ∈ Q, ‖pairEval D q‖ ≤ rho) (i : Fin (R*S)) :
    ((RadialOperator.gram Q D S R S (rho^2/2 : Nat)).map (Int.castRingHom Real)) i i ≤
      2*(Q.card : Real)*S*rowSquareBound rho S (i.val/S) (i.val%S) := by
  let B := rowSquareBound rho S (i.val/S) (i.val%S)
  rw [RadialDetBound.actual_diagonal]
  calc
    _ ≤ 2*∑ j ∈ Finset.range S, ∑ q ∈ Q, B := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro j hj
      apply Finset.sum_le_sum
      intro q hq
      exact actual_jet_square rho S (i.val/S) (i.val%S) j hrho hS hrhoS
        (Nat.mod_lt _ (by omega)) (Finset.mem_range.mp hj) (pairEval D q) (hbound q hq)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      dsimp only [B]
      ring

/-- Full original determinant transport, before replacing the finite
log sum by uniform integral and rational bounds. -/
theorem actual_diagonal_514 (Q : Finset (Int × Int)) (D R S rho : Nat)
    (hrho : 1000 ≤ rho) (hS : 7900000 ≤ S) (hrhoS : rho ≤ S)
    (hbound : ∀ q ∈ Q, ‖pairEval D q‖ ≤ rho) (i : Fin (R*S)) :
    ((RadialOperator.gram Q D S R S (rho^2/2 : Nat)).map (Int.castRingHom Real)) i i ≤
      2*(Q.card : Real)*S*rowSquareBound rho S (i.val/S) (i.val%S) := by
  exact actual_diagonal_515 Q D R S rho hrho (by omega) hrhoS hbound i

theorem actual_diagonal_513 (Q : Finset (Int × Int)) (D R S rho : Nat)
    (hrho : 1000 ≤ rho) (hS : 8300000 ≤ S) (hrhoS : rho ≤ S)
    (hbound : ∀ q ∈ Q, ‖pairEval D q‖ ≤ rho) (i : Fin (R*S)) :
    ((RadialOperator.gram Q D S R S (rho^2/2 : Nat)).map (Int.castRingHom Real)) i i ≤
      2*(Q.card : Real)*S*rowSquareBound rho S (i.val/S) (i.val%S) := by
  exact actual_diagonal_515 Q D R S rho hrho (by omega) hrhoS hbound i

theorem actual_diagonal_512 (Q : Finset (Int × Int)) (D R S rho : Nat)
    (hrho : 1000 ≤ rho) (hS : 8500000 ≤ S) (hrhoS : rho ≤ S)
    (hbound : ∀ q ∈ Q, ‖pairEval D q‖ ≤ rho) (i : Fin (R*S)) :
    ((RadialOperator.gram Q D S R S (rho^2/2 : Nat)).map (Int.castRingHom Real)) i i ≤
      2*(Q.card : Real)*S*rowSquareBound rho S (i.val/S) (i.val%S) := by
  exact actual_diagonal_515 Q D R S rho hrho (by omega) hrhoS hbound i

theorem actual_diagonal_511 (Q : Finset (Int × Int)) (D R S rho : Nat)
    (hrho : 1000 ≤ rho) (hS : 8750000 ≤ S) (hrhoS : rho ≤ S)
    (hbound : ∀ q ∈ Q, ‖pairEval D q‖ ≤ rho) (i : Fin (R*S)) :
    ((RadialOperator.gram Q D S R S (rho^2/2 : Nat)).map (Int.castRingHom Real)) i i ≤
      2*(Q.card : Real)*S*rowSquareBound rho S (i.val/S) (i.val%S) := by
  exact actual_diagonal_515 Q D R S rho hrho (by omega) hrhoS hbound i

theorem actual_diagonal_510 (Q : Finset (Int × Int)) (D R S rho : Nat)
    (hrho : 1000 ≤ rho) (hS : 8900000 ≤ S) (hrhoS : rho ≤ S)
    (hbound : ∀ q ∈ Q, ‖pairEval D q‖ ≤ rho) (i : Fin (R*S)) :
    ((RadialOperator.gram Q D S R S (rho^2/2 : Nat)).map (Int.castRingHom Real)) i i ≤
      2*(Q.card : Real)*S*rowSquareBound rho S (i.val/S) (i.val%S) := by
  exact actual_diagonal_515 Q D R S rho hrho (by omega) hrhoS hbound i

theorem actual_diagonal (Q : Finset (Int × Int)) (D R S rho : Nat)
    (hrho : 1000 ≤ rho) (hS : 9000000 ≤ S) (hrhoS : rho ≤ S)
    (hbound : ∀ q ∈ Q, ‖pairEval D q‖ ≤ rho) (i : Fin (R*S)) :
    ((RadialOperator.gram Q D S R S (rho^2/2 : Nat)).map (Int.castRingHom Real)) i i ≤
      2*(Q.card : Real)*S*rowSquareBound rho S (i.val/S) (i.val%S) := by
  exact actual_diagonal_515 Q D R S rho hrho (by omega) hrhoS hbound i

theorem integer_log_upper (Q : Finset (Int × Int)) (D R S rho : Nat) (n : Real)
    (hD : 0 < D) (hR : 1 ≤ R) (hS : 12000000 ≤ S) (hrho : 1000 ≤ rho)
    (hrhoS : 64*rho ≤ 15*S)
    (hcard : 2*(R-1)+(S-1) < Q.card) (hnpos : 0 < n)
    (hn : (Q.card : Real) ≤ n) (hbound : ∀ q ∈ Q, ‖pairEval D q‖ ≤ rho) :
    Real.log ((integerRectangularTraceGram Q D S R S).det : Real) ≤
      ∑ r ∈ Finset.range R, ∑ s ∈ Finset.range S,
        Real.log (2*n*S*rowSquareBound rho S r s) := by
  let H := (RadialOperator.gram Q D S R S (rho^2/2 : Nat)).map (Int.castRingHom Real)
  have hp : H.PosDef := RadialOperator.real_posDef Q D S R S _ hD hR (by omega) le_rfl hcard
  have hd (i : Fin (R*S)) : 0 < H i i := real_posDef_diagonal_pos _ H hp i
  have hh := real_psd_det_le_diag (R*S) H hp.posSemidef
  have hl := Real.log_le_log hp.det_pos hh
  rw [Real.log_prod Finset.univ _ (fun i hi => (hd i).ne')] at hl
  have hrows : (∑ i : Fin (R*S), Real.log (H i i)) ≤
      ∑ i : Fin (R*S), Real.log (2*n*S*rowSquareBound rho S (i.val/S) (i.val%S)) := by
    apply Finset.sum_le_sum
    intro i hi
    apply Real.log_le_log (hd i)
    have hb := actual_diagonal Q D R S rho hrho (by omega) (by omega) hbound i
    have hbpos := rowSquareBound_pos rho S (i.val/S) (i.val%S) (by omega) (by omega)
    dsimp only [H]
    apply hb.trans
    gcongr
  rw [rectangular_row_sum R S
    (fun r s => Real.log (2*n*S*rowSquareBound rho S r s))] at hrows
  have he : H.det=((integerRectangularTraceGram Q D S R S).det : Real) := by
    dsimp only [H]
    simpa only [RadialOperator.gram_det] using
      ((Int.castRingHom Real).map_det (RadialOperator.gram Q D S R S (rho^2/2 : Nat))).symm
  rw [he] at hl
  exact hl.trans hrows



theorem row_log_le (rho S r s : Nat) (n : Real)
    (hrho : 0 < rho) (hS : 3 ≤ S) (hn : 0 < n)
    (hp1000 : 1000 ≤ rho) (hgS : 64*rho ≤ 15*S) (hbig : 12000000 ≤ S) :
    Real.log (2*n*S*rowSquareBound rho S r s) ≤
      SharpRadialDetBound.rowLog S rho n r s -
      (2*s : Nat)*radialLoss S r -
      factLinear S*invActive rho S r - factQuadratic S*invSqActive rho S r - shortCredit rho S r := by
  have hr : (0 : Real) < rho := by exact_mod_cast hrho
  have hs : (0 : Real) < S := by exact_mod_cast (show 0 < S by omega)
  have hb := radialBase_pos S r
  have hf := cappedFactor_pos rho S r hrho (by omega)
  have hd := Phase436.derivative_log_le rho S r hrho hS
  have hB := rowSquareBound_pos rho S r s hrho (by omega)
  rw [Real.log_mul (show (2*n*(S : Real)) ≠ 0 by positivity) hB.ne']
  unfold rowSquareBound SharpRadialDetBound.rowLog radialLoss
  have hp := pow_ne_zero (2*(r+s)) hr.ne'
  rw [Real.log_mul (pow_ne_zero (2*s) hb.ne') (mul_ne_zero hp hf.ne'),
    Real.log_mul hp hf.ne',Real.log_pow,Real.log_pow]
  by_cases h : shortBand rho S r
  · have hnot : ¬ rho + S ≤ r := by unfold shortBand at h; omega
    have hg : (2 : ℝ)/(5/4) ≤ (r : ℝ)/rho := by
      apply (le_div_iff₀ hr).mpr
      have hh : 8*(rho : ℝ) ≤ 5*r := by exact_mod_cast (show 8*rho ≤ 5*r from h.2.2)
      linarith only [hh]
    have hl : (44/100 : ℝ) ≤ Real.log ((r : ℝ)/rho) := by
      have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 2/(5/4)) hg
      rw [Real.log_div (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (5/4 : ℝ) ≠ 0)] at hh
      linarith only [hh, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5/4),
        TenthDiscriminant.log_two_rational_control.1]
    have hm : (r : ℝ)+1 ≤ S := by exact_mod_cast (show r+1 ≤ S from h.2.1)
    have hprod := mul_le_mul_of_nonneg_left hl
      (show 0 ≤ (S : ℝ)-1-r by linarith)
    have hu := potential_upper rho r hp1000 (by unfold shortBand at h; omega)
    have hcap : 64*(rho : ℝ) ≤ 15*S := by exact_mod_cast hgS
    have hlarge : (12000000 : ℝ) ≤ S := by exact_mod_cast hbig
    simp only [cappedFactor, shortCredit, baseCredit, innerCredit, upperCredit, Real.log_exp, if_pos h, invActive, invSqActive, if_neg hnot,
      Real.log_pow, max_eq_right (show 0 ≤ Real.log ((r : ℝ)/rho) by linarith)]
    push_cast [Nat.cast_sub (show 1 ≤ S by omega)]
    by_cases hc : S ≤ 2*r
    · rw [if_pos hc]
      have hcr : (S : ℝ) ≤ 2*r := by exact_mod_cast hc
      have hratio : (2 : ℝ)/(15/16) ≤ (r : ℝ)/rho := by
        apply (le_div_iff₀ hr).mpr
        linarith only [hcap,hcr]
      have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2/(15/16)) hratio
      rw [Real.log_div (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (15/16 : ℝ) ≠ 0)] at hlog
      have hinner : (75/100 : ℝ) ≤ Real.log ((r : ℝ)/rho) := by
        linarith only [hlog, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 15/16),
          TenthDiscriminant.log_two_rational_control.1]
      have hi := mul_le_mul_of_nonneg_left hinner (show 0 ≤ (S : ℝ)-1-r by linarith)
      by_cases ht : 5*S ≤ 8*r
      · rw [if_pos ht]
        have htr : 5*(S : ℝ) ≤ 8*r := by exact_mod_cast ht
        have hratio' : (2 : ℝ)/(3/4) ≤ (r : ℝ)/rho := by
          apply (le_div_iff₀ hr).mpr
          linarith only [hcap,htr]
        have hlog' := Real.log_le_log (by norm_num : (0 : ℝ) < 2/(3/4)) hratio'
        rw [Real.log_div (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (3/4 : ℝ) ≠ 0)] at hlog'
        have hupper : (94/100 : ℝ) ≤ Real.log ((r : ℝ)/rho) := by
          linarith only [hlog', Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3/4),
            TenthDiscriminant.log_two_rational_control.1]
        have hi' := mul_le_mul_of_nonneg_left hupper (show 0 ≤ (S : ℝ)-1-r by linarith)
        linarith only [hi',hu,hcap,hlarge,hm]
      · rw [if_neg ht]
        linarith only [hi,hu,hcap,hlarge,hm]
    · have ht : ¬ 5*S ≤ 8*r := by omega
      rw [if_neg hc, if_neg ht]
      linarith only [hprod,hu,hcap,hlarge,hm]
  · simp only [cappedFactor, shortCredit, baseCredit, innerCredit, upperCredit, if_neg h]
    linarith only [hd]

/-- Exact row aggregation on the original Gram. Only generic geometric
guards are required; this theorem does not assume a discriminant bound. -/
theorem normalized_original_gram_upper (Q : Finset (Int × Int)) (D R S rho : Nat) (n : Real)
    (hD : 0 < D) (hS : 12633602 ≤ S) (hR : 28*S ≤ R)
    (hK : (R : Real) ≤ (28000004/1000000 : Real)*S)
    (hrho : 1000 ≤ rho) (hrhoS : 64*rho ≤ 15*S) (hrhoR : rho < R)
    (hcard : 2*(R-1)+(S-1) < Q.card) (hnpos : 0 < n)
    (hn : (Q.card : Real) ≤ n) (hbound : ∀ q ∈ Q, ‖pairEval D q‖ ≤ rho) :
    Real.log ((integerRectangularTraceGram Q D S R S).det : Real)/
      comparisonScale R S ≤ enderUpperB R S S rho n/comparisonScale R S-25449/1000000 := by
  have hS : 12000000 ≤ S := by omega
  have hSn : 0 < S := by omega
  have hRn : 0 < R := by omega
  have hs : (0 : Real) < S := by exact_mod_cast hSn
  have hr : (0 : Real) < R := by exact_mod_cast hRn
  have hscale := comparisonScale_pos R S hRn hSn
  have hu := integer_log_upper Q D R S rho n hD (by omega) hS
    hrho hrhoS hcard hnpos hn hbound
  have hrow :
    (∑ r ∈ Finset.range R, ∑ s ∈ Finset.range S,
      Real.log (2*n*S*rowSquareBound rho S r s)) ≤
      (∑ r ∈ Finset.range R, ∑ s ∈ Finset.range S,
      (SharpRadialDetBound.rowLog S rho n r s - (2*s : Nat)*radialLoss S r -
        factLinear S*invActive rho S r-factQuadratic S*invSqActive rho S r)) -
        (S : ℝ)*(∑ r ∈ Finset.range R, shortCredit rho S r) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro r _
    have he : (S : ℝ)*shortCredit rho S r = ∑ _s ∈ Finset.range S, shortCredit rho S r := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [he, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro s _
    exact row_log_le rho S r s n (by omega) (by omega) hnpos hrho hrhoS hS
  have hinner (r : Nat) :
    (∑ s ∈ Finset.range S, (2*s : Nat)*radialLoss S r) =
      (S : Real)*((S : Real)-1)*radialLoss S r := by
    push_cast
    rw [← Finset.sum_mul,← Finset.mul_sum,sum_linear_real]
    ring
  have hsum :
      (∑ r ∈ Finset.range R, ∑ s ∈ Finset.range S,
        (SharpRadialDetBound.rowLog S rho n r s - (2*s : Nat)*radialLoss S r -
          factLinear S*invActive rho S r-factQuadratic S*invSqActive rho S r)) =
      (∑ r ∈ Finset.range R, ∑ s ∈ Finset.range S,SharpRadialDetBound.rowLog S rho n r s) -
      (S : Real)*(((S : Real)-1)*(∑ r ∈ Finset.range R,radialLoss S r) +
       factLinear S*(∑ r ∈ Finset.range R,invActive rho S r) +
       factQuadratic S*(∑ r ∈ Finset.range R,invSqActive rho S r)) := by
    simp only [Finset.sum_sub_distrib,hinner,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    have e0 : (∑ r ∈ Finset.range R, (S : Real)*((S : Real)-1)*radialLoss S r) =
        (S : Real)*((S : Real)-1)*(∑ r ∈ Finset.range R,radialLoss S r) := by
      rw [Finset.mul_sum]
    have e1 : (∑ r ∈ Finset.range R, (S : Real)*(factLinear S*invActive rho S r)) =
        (S : Real)*factLinear S*(∑ r ∈ Finset.range R,invActive rho S r) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      ring
    have e2 : (∑ r ∈ Finset.range R, (S : Real)*(factQuadratic S*invSqActive rho S r)) =
        (S : Real)*factQuadratic S*(∑ r ∈ Finset.range R,invSqActive rho S r) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      ring
    rw [e0,e1,e2]
    ring
  rw [hsum] at hrow
  have hbase := SharpRadialDetBound.baseline_sum R S rho n (by omega) hrhoR
  have hpen := normalized_penalty_lower rho R S hS hR hK hrhoS
  have hp := (le_div_iff₀ (sq_pos_of_pos hr)).1 hpen
  have hscaled := mul_le_mul_of_nonneg_left hp hs.le
  have hpen' : (2438/100000 : Real)*comparisonScale R S ≤
      (S : Real)*(((S : Real)-1)*(∑ r ∈ Finset.range R,radialLoss S r) +
       factLinear S*(∑ r ∈ Finset.range R,invActive rho S r) +
       factQuadratic S*(∑ r ∈ Finset.range R,invSqActive rho S r)) := by
    unfold comparisonScale
    nlinarith only [hscaled]
  have hshort := mul_le_mul_of_nonneg_left (shortCredit_sum rho R S hS hR hK hrhoS) hs.le
  have hlog : Real.log ((integerRectangularTraceGram Q D S R S).det : Real) ≤
      enderUpperB R S S rho n-(25449/1000000 : Real)*comparisonScale R S := by
    unfold comparisonScale at hpen' ⊢
    linarith only [hu,hrow,hbase,hpen',hshort]
  have hh := div_le_div_of_nonneg_right hlog hscale.le
  rw [sub_div,mul_div_assoc,div_self hscale.ne',mul_one] at hh
  exact hh



end
end TenthDiscriminant.Phase484

#print axioms TenthDiscriminant.Phase484.block_sum_lower_aspect
#print axioms TenthDiscriminant.Phase484.radial_sum_lower_462
#print axioms TenthDiscriminant.Phase484.normalized_penalty_lower
#print axioms TenthDiscriminant.Phase484.normalized_original_gram_upper
#audit_namespace TenthDiscriminant.Phase484
