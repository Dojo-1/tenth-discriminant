import TenthDiscriminant.Phase443TangentBudget

/-! Phase444: masked derivative sectors and normalized upper on the
original integer trace Gram. No new field cutoff is asserted. -/
namespace TenthDiscriminant.Phase444
open FirstCertificate Phase435 Phase436 Phase443
open scoped BigOperators Classical ComplexConjugate
set_option autoImplicit false
noncomputable section

def shortSector (S r : Nat) : Prop :=
  11 ≤ rowIndex S r ∧ rowIndex S r < 75

instance (S r : Nat) : Decidable (shortSector S r) := by
  unfold shortSector
  infer_instance

theorem longInv_nonneg (rho S r : Nat) : 0 ≤ longInv rho S r := by
  unfold longInv
  split_ifs
  · exact invActive_nonneg rho S r
  · exact le_rfl

theorem longInvSq_nonneg (rho S r : Nat) : 0 ≤ longInvSq rho S r := by
  unfold longInvSq
  split_ifs
  · exact invSqActive_nonneg rho S r
  · exact le_rfl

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

/-- Only the short sector uses the new exponential row majorant.
All other rows retain the checked Phase434 factor. -/
def derivativeFactor (rho S r : Nat) : Real :=
  if shortSector S r then
    Real.exp ((2*(S-1) : Nat)*max 0 (Real.log ((r : Real)/rho)) -
      (S : Real)*shortLoss S r)
  else Phase434.derivativeFactor rho S r

theorem derivativeFactor_pos (rho S r : Nat) (hrho : 0 < rho)
    (hS : 1 ≤ S) : 0 < derivativeFactor rho S r := by
  unfold derivativeFactor
  split_ifs
  · exact Real.exp_pos _
  · exact Phase434.derivativeFactor_pos rho S r hrho hS

theorem derivative_square_le (rho S r j : Nat) (hrho : 0 < rho)
    (hS : 39000000 ≤ S) (hrhoS : 6*rho ≤ S)
    (hj : j < S) (hjr : j ≤ r) :
    ((r.descFactorial j : Real)/(rho : Real)^j)^2 ≤ derivativeFactor rho S r := by
  unfold derivativeFactor
  split_ifs with hshort
  · have hs : 0 < S := by omega
    have h : 11 ≤ rowIndex S r ∧ rowIndex S r < 75 := hshort
    have hlo : rowIndex S r*S ≤ 64*r := by
      unfold rowIndex
      exact Nat.div_mul_le_self _ _
    have hhi : 64*r < (rowIndex S r+1)*S := by
      unfold rowIndex
      exact (Nat.div_lt_iff_lt_mul hs).1 (Nat.lt_succ_self _)
    have hlog := short_row_log rho S r j (rowIndex S r) hS hrho hrhoS
      h.1 h.2 hlo hhi hjr hj
    have hrrho := Phase442.short_band_guard rho S r (rowIndex S r) hs hrhoS h.1 hlo
    have hr : 0 < r := by omega
    have hp : (0 : Real) < rho := by exact_mod_cast hrho
    have hf : 0 < r.descFactorial j :=
      (pow_pos (by omega : 0 < r+1-j) j).trans_le (Nat.pow_sub_le_descFactorial r j)
    have hfR : (0 : Real) < r.descFactorial j := by exact_mod_cast hf
    have hpos := div_pos hfR (pow_pos hp j)
    have hratio : (1 : Real) ≤ (r : Real)/rho := by
      apply (le_div_iff₀ hp).2
      rw [one_mul]
      exact_mod_cast hrrho
    rw [max_eq_right (Real.log_nonneg hratio)]
    have he : shortLoss S r = (shortMRat (rowIndex S r) : Real) := by
      unfold shortLoss
      rw [if_pos h]
      unfold shortMRat
      push_cast
      rfl
    rw [he]
    have hle : Real.log (((r.descFactorial j : Real)/(rho : Real)^j)^2) ≤
        (2*(S-1) : Nat)*Real.log ((r : Real)/rho) -
          (S : Real)*(shortMRat (rowIndex S r) : Real) := by
      rw [Real.log_pow]
      push_cast [Nat.cast_sub (show 1 ≤ S by omega)]
      linarith only [hlog]
    have hex := Real.exp_le_exp.mpr hle
    rw [Real.exp_log (pow_pos hpos 2)] at hex
    exact hex
  · unfold Phase434.derivativeFactor
    split_ifs with hlong
    · exact pow_le_pow_left₀ (by positivity)
        (Phase434.falling_ratio_monotone rho r (S-1) j hrho (by omega) (by omega)) 2
    · have h := radial_derivative_term_le rho r 0 S j hrho hjr hj
      rw [Phase434.factorial_term_identity rho r 0 j hrho hjr] at h
      have hp : (0 : Real) < rho := by exact_mod_cast hrho
      exact (mul_le_mul_left (pow_pos hp (2*(r+0)))).1 h

theorem derivative_log_le (rho S r : Nat) (hrho : 0 < rho) (hS : 3 ≤ S) :
    Real.log (derivativeFactor rho S r) ≤
      (2*(S-1) : Nat)*max 0 (Real.log ((r : Real)/rho)) -
      factLinear S*longInv rho S r - factQuadratic S*longInvSq rho S r -
      (S : Real)*shortLoss S r := by
  unfold derivativeFactor
  split_ifs with hshort
  · have h : 11 ≤ rowIndex S r ∧ rowIndex S r < 75 := hshort
    obtain ⟨hl,hsq⟩ := short_long_disjoint rho S r h.2
    rw [Real.log_exp,hl,hsq]
    ring_nf
    <;> rfl
  · have hn : ¬ (11 ≤ rowIndex S r ∧ rowIndex S r < 75) := hshort
    have hzero : shortLoss S r = 0 := by unfold shortLoss; rw [if_neg hn]
    rw [hzero,mul_zero,sub_zero]
    have hd := Phase436.derivative_log_le rho S r hrho hS
    by_cases hlong : 75 ≤ rowIndex S r
    · simpa only [longInv,longInvSq,if_pos hlong] using hd
    · rw [longInv,longInvSq,if_neg hlong,if_neg hlong,mul_zero,mul_zero,sub_zero,sub_zero]
      have hs : (3 : Real) ≤ S := by exact_mod_cast hS
      have hf : 0 ≤ factLinear S := by unfold factLinear; apply mul_nonneg <;> linarith
      have hq : 0 ≤ factQuadratic S := by
        unfold factQuadratic
        exact div_nonneg (mul_nonneg hf (by linarith)) (by norm_num)
      exact hd.trans (by
        linarith only [mul_nonneg hf (invActive_nonneg rho S r),
          mul_nonneg hq (invSqActive_nonneg rho S r)])


theorem long_inv_sum_lower (rho R S : Nat) (hS : 0 < S)
    (hR : 25*S ≤ R) (hrho : 6*rho ≤ S) :
    ((S/64 : Nat) : Real)*(64/(S : Real))*
      (3053931409349/1000000000000 : Real) ≤
      ∑ r ∈ Finset.range R,longInv rho S r := by
  have hsR : (0 : Real) < S := by exact_mod_cast hS
  have hs := block_sum_lower 64 S R 75 1600 (by decide) hS (by decide) hR
    (longInv rho S)
    (fun i => (64/(S : Real))*(((1000000000000/(i+1) : Nat) : Real)/1000000000000))
    (fun r _ => longInv_nonneg rho S r) (by
      intro i hi k hk
      obtain ⟨ha,hp,hu⟩ := factorial_block_geometry rho S i k hS hrho
        (Finset.mem_Ico.mp hi).1 (Finset.mem_range.mp hk)
      have hd : (0 : Real) < ((i+1 : Nat) : Real) := by positivity
      have hround := scaled_floor_le 1000000000000 1 (i+1) (by decide) (by omega)
      norm_num only [Nat.mul_one,Nat.cast_one] at hround
      have hh := mul_le_mul_of_nonneg_left hround
        (show 0 ≤ 64/(S : Real) by positivity)
      have hb := block_band 64 S i k (by decide) hS (Finset.mem_range.mp hk)
      unfold longInv rowIndex
      rw [hb,if_pos (Finset.mem_Ico.mp hi).1]
      unfold invActive
      rw [if_pos ha]
      apply hh.trans
      calc
        _ = 64/((S : Real)*((i+1 : Nat) : Real)) := by
          field_simp [hsR.ne',hd.ne'] <;> ring
        _ ≤ _ := by
          apply (div_le_div_iff₀ (mul_pos hsR hd) hp).2
          nlinarith only [hu])
  rw [← Finset.mul_sum,← Finset.sum_div,← Nat.cast_sum,finite_reciprocal_sum] at hs
  convert hs using 1 <;> ring

theorem long_invSq_sum_lower (rho R S : Nat) (hS : 0 < S)
    (hR : 25*S ≤ R) (hrho : 6*rho ≤ S) :
    ((S/64 : Nat) : Real)*(64/(S : Real)^2)*
      (807682224140/1000000000000 : Real) ≤
      ∑ r ∈ Finset.range R,longInvSq rho S r := by
  have hsR : (0 : Real) < S := by exact_mod_cast hS
  have hs := block_sum_lower 64 S R 75 1600 (by decide) hS (by decide) hR
    (longInvSq rho S)
    (fun i => (64/(S : Real)^2)*
      (((64*1000000000000/(i+1)^2 : Nat) : Real)/1000000000000))
    (fun r _ => longInvSq_nonneg rho S r) (by
      intro i hi k hk
      obtain ⟨ha,hp,hu⟩ := factorial_block_geometry rho S i k hS hrho
        (Finset.mem_Ico.mp hi).1 (Finset.mem_range.mp hk)
      have hd : (0 : Real) < ((i+1 : Nat) : Real) := by positivity
      have hround := scaled_floor_le 1000000000000 64 ((i+1)^2) (by decide) (by positivity)
      have hh := mul_le_mul_of_nonneg_left hround
        (show 0 ≤ 64/(S : Real)^2 by positivity)
      have hb := block_band 64 S i k (by decide) hS (Finset.mem_range.mp hk)
      unfold longInvSq rowIndex
      rw [hb,if_pos (Finset.mem_Ico.mp hi).1]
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
  rw [← Finset.mul_sum,← Finset.sum_div,← Nat.cast_sum,finite_square_reciprocal_sum] at hs
  convert hs using 1 <;> ring



theorem cast_floor_uniform_444 (S q : Nat) (hq : 0 < q) (hS : 39000000 ≤ S) :
    ((1/(q : Real))-1/39000000)*(S : Real) ≤ ((S/q : Nat) : Real) := by
  have hqR : (0 : Real) < q := by exact_mod_cast hq
  have hS0 : (39000000 : Real) ≤ S := by exact_mod_cast hS
  have hn : S ≤ q*(S/q)+q := by
    have hdiv := Nat.mod_add_div S q
    have hmod := Nat.mod_lt S hq
    omega
  have hc : (S : Real) ≤ (q : Real)*((S/q : Nat) : Real)+q := by exact_mod_cast hn
  have hd : (S : Real)/(q : Real) ≤ ((S/q : Nat) : Real)+1 := by
    apply (div_le_iff₀ hqR).2
    nlinarith only [hc]
  have he : ((1/(q : Real))-1/39000000)*(S : Real) =
      (S : Real)/(q : Real)-(S : Real)/39000000 := by ring
  rw [he]
  linarith only [hd,hS0]



theorem normalized_penalty_lower (rho R S : Nat) (hS : 39000000 ≤ S)
    (hR : 25*S ≤ R) (hK : (R : Real) ≤ (25000001/1000000 : Real)*S)
    (hrho : 6*rho ≤ S) :
    (29591/1000000 : Real) ≤
      (((S : Real)-1)*(∑ r ∈ Finset.range R,radialLoss S r) +
       factLinear S*(∑ r ∈ Finset.range R,longInv rho S r) +
       factQuadratic S*(∑ r ∈ Finset.range R,longInvSq rho S r) +
       (S : Real)*(∑ r ∈ Finset.range R,shortLoss S r))/(R : Real)^2 := by
  have hsN : 0 < S := by omega
  have hrN : 0 < R := by omega
  have hs : (0 : Real) < S := by exact_mod_cast hsN
  have hr : (0 : Real) < R := by exact_mod_cast hrN
  have hs0 : (39000000 : Real) ≤ S := by exact_mod_cast hS
  let A : Real := 1-1/39000000
  let B : Real := 1-2/39000000
  let C : Real := 2-3/39000000
  let E : Real := 1-64/39000000
  let M0 : Real := 881789125992839/1000000000000
  let M1 : Real := 3053931409349/1000000000000
  let M2 : Real := 807682224140/1000000000000
  let M3 : Real := 89172696988771/1000000000000
  let c3 : Real := (1/64-1/39000000)*M3
  let c0 : Real := A*(1/64-1/39000000)*M0
  let c1 : Real := A*B*E*M1
  let c2 : Real := A*B*C*E*M2/6
  have ha : A*(S : Real) ≤ (S : Real)-1 := by dsimp [A]; linarith
  have hb : B*(S : Real) ≤ (S : Real)-2 := by dsimp [B]; linarith
  have hc : C*(S : Real) ≤ 2*(S : Real)-3 := by dsimp [C]; linarith
  have h64 := cast_floor_uniform_444 S 64 (by decide) hS
  have hrad : ((S/64 : Nat) : Real)*M0 ≤
      ∑ r ∈ Finset.range R,radialLoss S r :=
    Phase443.radial_sum_lower R S hsN hR
  have hfirst := long_inv_sum_lower rho R S hsN hR hrho
  have hsecond := long_invSq_sum_lower rho R S hsN hR hrho
  have hradsum : (1/64-1/39000000 : Real)*S*M0 ≤
      ∑ r ∈ Finset.range R,radialLoss S r := by
    apply (mul_le_mul_of_nonneg_right h64 (by dsimp [M0]; norm_num)).trans
    exact hrad
  have h64a : E ≤ ((S/64 : Nat) : Real)*(64/(S : Real)) := by
    have hm := mul_le_mul_of_nonneg_right h64
      (by positivity : 0 ≤ 64/(S : Real))
    change ((1/64-1/39000000 : Real)*(S : Real))*(64/(S : Real)) ≤
      ((S/64 : Nat) : Real)*(64/(S : Real)) at hm
    have he : ((1/64-1/39000000 : Real)*(S : Real))*(64/(S : Real))=E := by
      dsimp [E]
      field_simp [hs.ne'] <;> ring
    rw [he] at hm
    exact hm
  have hfirstsum : E*M1 ≤ ∑ r ∈ Finset.range R,longInv rho S r :=
    (mul_le_mul_of_nonneg_right h64a (by dsimp [M1]; norm_num)).trans hfirst
  have h64b : E/(S : Real) ≤ ((S/64 : Nat) : Real)*(64/(S : Real)^2) := by
    have hm := div_le_div_of_nonneg_right h64a hs.le
    have he : ((S/64 : Nat) : Real)*(64/(S : Real))/(S : Real) =
        ((S/64 : Nat) : Real)*(64/(S : Real)^2) := by
      field_simp [hs.ne'] <;> ring <;> simp
    rw [he] at hm
    exact hm
  have hsecondsum : E/(S : Real)*M2 ≤ ∑ r ∈ Finset.range R,longInvSq rho S r :=
    (mul_le_mul_of_nonneg_right h64b (by dsimp [M2]; norm_num)).trans hsecond
  have h0 : c0*(S : Real)^2 ≤ ((S : Real)-1)*
      (∑ r ∈ Finset.range R,radialLoss S r) := by
    have hm := mul_le_mul ha hradsum
      (mul_nonneg (mul_nonneg (by norm_num : (0 : Real) ≤ 1/64-1/39000000)
        hs.le) (by dsimp [M0]; norm_num))
      (by linarith : 0 ≤ (S : Real)-1)
    convert hm using 1 <;> dsimp [c0] <;> ring
  have hlin : A*S*(B*S) ≤ factLinear S := by
    unfold factLinear
    exact mul_le_mul ha hb (by dsimp [B]; positivity) (by linarith)
  have h1 : c1*(S : Real)^2 ≤ factLinear S*
      (∑ r ∈ Finset.range R,longInv rho S r) := by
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
      (∑ r ∈ Finset.range R,longInvSq rho S r) := by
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
  have hshort := short_sum_lower R S hsN hR
  have hshortsum : (1/64-1/39000000 : Real)*S*M3 ≤
      ∑ r ∈ Finset.range R,shortLoss S r := by
    apply (mul_le_mul_of_nonneg_right h64 (by dsimp [M3]; norm_num)).trans
    exact hshort
  have h3 : c3*(S : Real)^2 ≤ (S : Real)*(∑ r ∈ Finset.range R,shortLoss S r) := by
    have hm := mul_le_mul_of_nonneg_left hshortsum hs.le
    convert hm using 1 <;> dsimp [c3] <;> ring
  have hR2 : (R : Real)^2 ≤ (25000001/1000000 : Real)^2*(S : Real)^2 := by
    have hh := pow_le_pow_left₀ hr.le hK 2
    simpa only [mul_pow] using hh
  have hcoef : (29591/1000000 : Real)*(25000001/1000000)^2 ≤ c0+c1+c2+c3 := by
    norm_num [c0,c1,c2,c3,A,B,C,E,M0,M1,M2,M3]
  have hmul := mul_le_mul_of_nonneg_right hcoef (sq_nonneg (S : Real))
  have hmulR := mul_le_mul_of_nonneg_left hR2
    (by norm_num : (0 : Real) ≤ 29591/1000000)
  apply (le_div_iff₀ (sq_pos_of_pos hr)).2
  calc
    (29591/1000000 : Real)*(R : Real)^2 ≤
        (29591/1000000 : Real)*((25000001/1000000 : Real)^2*(S : Real)^2) := hmulR
    _ = ((29591/1000000 : Real)*(25000001/1000000 : Real)^2)*(S : Real)^2 := by ring
    _ ≤ (c0+c1+c2+c3)*(S : Real)^2 := hmul
    _ = c0*(S : Real)^2+c1*(S : Real)^2+c2*(S : Real)^2+c3*(S : Real)^2 := by ring
    _ ≤ _ := add_le_add (add_le_add (add_le_add h0 h1) h2) h3



def rowSquareBound (rho S r s : Nat) : Real :=
  radialBase S r^(2*s)*
    ((rho : Real)^(2*(r+s))*derivativeFactor rho S r)

theorem rowSquareBound_pos (rho S r s : Nat) (hrho : 0 < rho)
    (hS : 1 ≤ S) : 0 < rowSquareBound rho S r s := by
  have hr : (0 : Real) < rho := by exact_mod_cast hrho
  exact mul_pos (pow_pos (radialBase_pos S r) _)
    (mul_pos (pow_pos hr _) (derivativeFactor_pos rho S r hrho hS))

/-- The radial and factorial factors coexist in one inequality on the
same squared jet, so there is no addition of overlapping divisors or
assumption that separate maxima occur at the same column. -/
theorem actual_jet_square (rho S r s j : Nat) (hrho : 1000 ≤ rho)
    (hS : 39000000 ≤ S) (hrhoS : 6*rho ≤ S) (hs : s < S) (hj : j < S)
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
    exact mul_le_mul_of_nonneg_left (derivative_square_le rho S r j hp hS hrhoS hj hjr)
      (by positivity)
  · rw [RadialJetMajorant.high_jet_zero _ r s j (by omega) z]
    simpa using (rowSquareBound_pos rho S r s hp (by omega)).le

theorem actual_diagonal (Q : Finset (Int × Int)) (D R S rho : Nat)
    (hrho : 1000 ≤ rho) (hS : 39000000 ≤ S) (hrhoS : 6*rho ≤ S)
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
theorem integer_log_upper (Q : Finset (Int × Int)) (D R S rho : Nat) (n : Real)
    (hD : 0 < D) (hR : 1 ≤ R) (hS : 39000000 ≤ S) (hrho : 1000 ≤ rho)
    (hrhoS : 6*rho ≤ S)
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
    have hb := actual_diagonal Q D R S rho hrho hS hrhoS hbound i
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
    (hrho : 0 < rho) (hS : 3 ≤ S) (hn : 0 < n) :
    Real.log (2*n*S*rowSquareBound rho S r s) ≤
      SharpRadialDetBound.rowLog S rho n r s -
      (2*s : Nat)*radialLoss S r -
      factLinear S*longInv rho S r - factQuadratic S*longInvSq rho S r - (S : Real)*shortLoss S r := by
  have hr : (0 : Real) < rho := by exact_mod_cast hrho
  have hs : (0 : Real) < S := by exact_mod_cast (show 0 < S by omega)
  have hb := radialBase_pos S r
  have hf := derivativeFactor_pos rho S r hrho (by omega)
  have hd := derivative_log_le rho S r hrho hS
  have hB := rowSquareBound_pos rho S r s hrho (by omega)
  rw [Real.log_mul (show (2*n*(S : Real)) ≠ 0 by positivity) hB.ne']
  unfold rowSquareBound SharpRadialDetBound.rowLog radialLoss
  have hp := pow_ne_zero (2*(r+s)) hr.ne'
  rw [Real.log_mul (pow_ne_zero (2*s) hb.ne') (mul_ne_zero hp hf.ne'),
    Real.log_mul hp hf.ne',Real.log_pow,Real.log_pow]
  linarith only [hd]

/-- Exact row aggregation on the original Gram. Only generic geometric
guards are required; this theorem does not assume a discriminant bound. -/
theorem normalized_original_gram_upper (Q : Finset (Int × Int)) (D R S rho : Nat) (n : Real)
    (hD : 0 < D) (hS : 39000000 ≤ S) (hR : 25*S ≤ R)
    (hK : (R : Real) ≤ (25000001/1000000 : Real)*S)
    (hrho : 1000 ≤ rho) (hrhoS : 6*rho ≤ S) (hrhoR : rho < R)
    (hcard : 2*(R-1)+(S-1) < Q.card) (hnpos : 0 < n)
    (hn : (Q.card : Real) ≤ n) (hbound : ∀ q ∈ Q, ‖pairEval D q‖ ≤ rho) :
    Real.log ((integerRectangularTraceGram Q D S R S).det : Real)/
      comparisonScale R S ≤ enderUpperB R S S rho n/comparisonScale R S-29591/1000000 := by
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
      ∑ r ∈ Finset.range R, ∑ s ∈ Finset.range S,
      (SharpRadialDetBound.rowLog S rho n r s - (2*s : Nat)*radialLoss S r -
        factLinear S*longInv rho S r-factQuadratic S*longInvSq rho S r-(S : Real)*shortLoss S r) := by
    apply Finset.sum_le_sum
    intro r _
    apply Finset.sum_le_sum
    intro s _
    exact row_log_le rho S r s n (by omega) (by omega) hnpos
  have hinner (r : Nat) :
    (∑ s ∈ Finset.range S, (2*s : Nat)*radialLoss S r) =
      (S : Real)*((S : Real)-1)*radialLoss S r := by
    push_cast
    rw [← Finset.sum_mul,← Finset.mul_sum,sum_linear_real]
    ring
  have hsum :
      (∑ r ∈ Finset.range R, ∑ s ∈ Finset.range S,
        (SharpRadialDetBound.rowLog S rho n r s - (2*s : Nat)*radialLoss S r -
          factLinear S*longInv rho S r-factQuadratic S*longInvSq rho S r-(S : Real)*shortLoss S r)) =
      (∑ r ∈ Finset.range R, ∑ s ∈ Finset.range S,SharpRadialDetBound.rowLog S rho n r s) -
      (S : Real)*(((S : Real)-1)*(∑ r ∈ Finset.range R,radialLoss S r) +
       factLinear S*(∑ r ∈ Finset.range R,longInv rho S r) +
       factQuadratic S*(∑ r ∈ Finset.range R,longInvSq rho S r) + (S : Real)*(∑ r ∈ Finset.range R,shortLoss S r)) := by
    simp only [Finset.sum_sub_distrib,hinner,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    have e0 : (∑ r ∈ Finset.range R, (S : Real)*((S : Real)-1)*radialLoss S r) =
        (S : Real)*((S : Real)-1)*(∑ r ∈ Finset.range R,radialLoss S r) := by
      rw [Finset.mul_sum]
    have e1 : (∑ r ∈ Finset.range R, (S : Real)*(factLinear S*longInv rho S r)) =
        (S : Real)*factLinear S*(∑ r ∈ Finset.range R,longInv rho S r) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      ring
    have e2 : (∑ r ∈ Finset.range R, (S : Real)*(factQuadratic S*longInvSq rho S r)) =
        (S : Real)*factQuadratic S*(∑ r ∈ Finset.range R,longInvSq rho S r) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      ring
    have e3 : (∑ r ∈ Finset.range R, (S : Real)*((S : Real)*shortLoss S r)) =
        (S : Real)*(S : Real)*(∑ r ∈ Finset.range R,shortLoss S r) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      ring
    rw [e0,e1,e2,e3]
    ring
  rw [hsum] at hrow
  have hbase := SharpRadialDetBound.baseline_sum R S rho n (by omega) hrhoR
  have hpen := normalized_penalty_lower rho R S hS hR hK hrhoS
  have hp := (le_div_iff₀ (sq_pos_of_pos hr)).1 hpen
  have hscaled := mul_le_mul_of_nonneg_left hp hs.le
  have hpen' : (29591/1000000 : Real)*comparisonScale R S ≤
      (S : Real)*(((S : Real)-1)*(∑ r ∈ Finset.range R,radialLoss S r) +
       factLinear S*(∑ r ∈ Finset.range R,longInv rho S r) +
       factQuadratic S*(∑ r ∈ Finset.range R,longInvSq rho S r) + (S : Real)*(∑ r ∈ Finset.range R,shortLoss S r)) := by
    unfold comparisonScale
    nlinarith only [hscaled]
  have hlog : Real.log ((integerRectangularTraceGram Q D S R S).det : Real) ≤
      enderUpperB R S S rho n-(29591/1000000 : Real)*comparisonScale R S := by
    linarith only [hu,hrow,hbase,hpen']
  have hh := div_le_div_of_nonneg_right hlog hscale.le
  rw [sub_div,mul_div_assoc,div_self hscale.ne',mul_one] at hh
  exact hh


end
end TenthDiscriminant.Phase444

#print axioms TenthDiscriminant.Phase444.derivative_square_le
#print axioms TenthDiscriminant.Phase444.normalized_penalty_lower
#print axioms TenthDiscriminant.Phase444.normalized_original_gram_upper
#audit_namespace TenthDiscriminant.Phase444
