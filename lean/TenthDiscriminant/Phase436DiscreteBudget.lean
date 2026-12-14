import TenthDiscriminant.Phase434RowTransport
import TenthDiscriminant.Phase435DiscreteSums

/-! Phase436: aggregate the checked ordinary-jet row bound using exact
disjoint blocks of ORIGINAL rows. No asymptotic replacement, no C1,
no new observation, and no global classification premise. -/
namespace TenthDiscriminant.Phase436
open FirstCertificate Phase434 Phase435
open scoped BigOperators Classical
set_option autoImplicit false
noncomputable section

/-- A finite injection of rectangular blocks into the original row set.
The unselected rows may be omitted only because f is nonnegative. -/
theorem block_sum_lower (q S R lo hi : Nat) (hq : 0 < q)
    (hS : 0 < S) (hhi : hi ≤ 25*q) (hR : 25*S ≤ R)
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
    have hlast : p.1+1 ≤ 25*q := by
      have hh := (Finset.mem_Ico.mp hi').2
      omega
    have hm := Nat.mul_le_mul_right S hlast
    have hc := Nat.mul_le_mul_left q hR
    have hlt : q*w p < q*R := by
      dsimp [w]
      calc
        _ < (p.1+1)*S := hu
        _ ≤ (25*q)*S := hm
        _ = q*(25*S) := by ring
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

/-- Directed rounding of a positive rational into a natural quotient. -/
theorem scaled_floor_le (M a b : Nat) (hM : 0 < M) (hb : 0 < b) :
    ((M*a/b : Nat) : Real)/(M : Real) ≤ (a : Real)/(b : Real) := by
  have h := Nat.div_mul_le_self (M*a) b
  have hR : ((M*a/b : Nat) : Real)*(b : Real) ≤
      (M : Real)*(a : Real) := by exact_mod_cast h
  apply (div_le_div_iff₀ (by exact_mod_cast hM) (by exact_mod_cast hb)).2
  simpa only [mul_comm (a : Real) (M : Real)] using hR

def bandConstant (i : Nat) : Real :=
  (500001/1000000 : Real)+16/((i-16 : Nat) : Real)

theorem bandConstant_pos (i : Nat) : 0 < bandConstant i := by
  unfold bandConstant
  positivity

theorem bandConstant_lt_one (i : Nat) (hi : 49 ≤ i) :
    bandConstant i < 1 := by
  have hd : (33 : Real) ≤ ((i-16 : Nat) : Real) := by
    exact_mod_cast (show 33 ≤ i-16 by omega)
  have he : (16 : Real)/((i-16 : Nat) : Real) ≤ 16/33 := by
    exact (div_le_div_iff₀ (by linarith) (by norm_num)).2 (by linarith)
  unfold bandConstant
  linarith

/-- Relate the exact natural prefix to the actual band logarithm. -/
theorem radial_prefix_lower (i : Nat) (hi : 49 ≤ i) :
    (logMassScaled i : Real)/1000000000000 ≤ -Real.log (bandConstant i) := by
  have hn : 16000000 ≤ 499999*(i-16) := by omega
  have hd : 0 < zDen i := by unfold zDen; omega
  have hdR : (0 : Real) < zDen i := by exact_mod_cast hd
  have ht : (0 : Real) < ((i-16 : Nat) : Real) := by
    exact_mod_cast (show 0 < i-16 by omega)
  let b := bandConstant i
  have hb : 0 < b := bandConstant_pos i
  have hb1 : b < 1 := bandConstant_lt_one i hi
  let z : Real := (1-b)/(1+b)
  have hz0 : 0 ≤ z := div_nonneg (by linarith) (by linarith)
  have hz1 : z < 1 := (div_lt_one (by linarith : 0 < 1+b)).2 (by linarith)
  have hz : z = (zNum i : Real)/(zDen i : Real) := by
    dsimp [z,b,bandConstant,zNum,zDen]
    rw [Nat.cast_sub hn]
    push_cast
    field_simp [ht.ne',hdR.ne'] <;> ring
  have hprefix : oddLogPrefix 4 z =
      (radialPrefixNum i : Real)/(radialPrefixDen i : Real) := by
    rw [hz]
    unfold radialPrefixNum radialPrefixDen
    push_cast
    norm_num [oddLogPrefix,oddLogTerm,Finset.sum_range_succ]
    <;> field_simp [hdR.ne'] <;> ring
  have htform : (1/b-1)/(1/b+1) = z := by
    dsimp [z]
    have hp : 0 < 1/b+1 := by positivity
    field_simp [hb.ne',hp.ne'] <;> ring <;> simp
  have hlog := log_transform_identity (1/b) (by positivity)
  rw [htform,Real.log_div (by norm_num) hb.ne',Real.log_one,zero_sub] at hlog
  have hodd := oddLogPrefix_le 4 z hz0 hz1
  rw [hlog,hprefix] at hodd
  have hround := scaled_floor_le 1000000000000 (radialPrefixNum i)
    (radialPrefixDen i) (by decide)
    (by unfold radialPrefixDen; positivity)
  exact hround.trans hodd

def radialPenalty (S r : Nat) : Real := -Real.log (bandBase S r)
def invActive (rho S r : Nat) : Real :=
  if rho+S ≤ r then 1/(r : Real) else 0
def invSqActive (rho S r : Nat) : Real :=
  if rho+S ≤ r then 1/(r : Real)^2 else 0

def factLinear (S : Nat) : Real := ((S : Real)-1)*((S : Real)-2)
def factQuadratic (S : Nat) : Real := factLinear S*(2*(S : Real)-3)/6

theorem radialPenalty_nonneg (S r : Nat) : 0 ≤ radialPenalty S r := by
  unfold radialPenalty
  exact neg_nonneg.mpr (Real.log_nonpos (bandBase_pos S r).le (bandBase_le_one S r))

theorem invActive_nonneg (rho S r : Nat) : 0 ≤ invActive rho S r := by
  unfold invActive
  split_ifs <;> positivity

theorem invSqActive_nonneg (rho S r : Nat) : 0 ≤ invSqActive rho S r := by
  unfold invSqActive
  split_ifs <;> positivity

theorem radial_sum_lower (R S : Nat) (hS : 0 < S) (hR : 25*S ≤ R) :
    ((S/16 : Nat) : Real)*(175225390992815/1000000000000 : Real) ≤
      ∑ r ∈ Finset.range R,radialPenalty S r := by
  have hs := block_sum_lower 16 S R 49 400 (by decide) hS (by decide) hR
    (radialPenalty S) (fun i => (logMassScaled i : Real)/1000000000000)
    (fun r _ => radialPenalty_nonneg S r) (by
      intro i hi k hk
      obtain ⟨hil,hih⟩ := Finset.mem_Ico.mp hi
      have he := block_band 16 S i k (by decide) hS (Finset.mem_range.mp hk)
      unfold radialPenalty bandBase bandIndex
      rw [he,if_pos ⟨hil,hih⟩]
      exact radial_prefix_lower i hil)
  rw [← Finset.sum_div,← Nat.cast_sum,finite_radial_sum] at hs
  exact hs

/-- Every selected factorial row activates the same guarded derivative
factor, and its reciprocal is at least the right-endpoint reciprocal. -/
theorem factorial_block_geometry (rho S i k : Nat) (hS : 0 < S)
    (hrho : 6*rho ≤ S) (hi : 75 ≤ i) (hk : k < S/64) :
    rho+S ≤ bandStart 64 S i+k ∧
      (0 : Real) < ((bandStart 64 S i+k : Nat) : Real) ∧
      (64 : Real)*(bandStart 64 S i+k : Nat) < (i+1 : Nat)*(S : Real) := by
  obtain ⟨hl,hu⟩ := block_index_bounds 64 S i k (by decide) hk
  have hm := Nat.mul_le_mul_right S hi
  have ha : rho+S ≤ bandStart 64 S i+k := by omega
  exact ⟨ha,by exact_mod_cast (show 0 < bandStart 64 S i+k by omega),
    by exact_mod_cast hu⟩

theorem inv_sum_lower (rho R S : Nat) (hS : 0 < S)
    (hR : 25*S ≤ R) (hrho : 6*rho ≤ S) :
    ((S/64 : Nat) : Real)*(64/(S : Real))*
      (3053931409349/1000000000000 : Real) ≤
      ∑ r ∈ Finset.range R,invActive rho S r := by
  have hsR : (0 : Real) < S := by exact_mod_cast hS
  have hs := block_sum_lower 64 S R 75 1600 (by decide) hS (by decide) hR
    (invActive rho S)
    (fun i => (64/(S : Real))*(((1000000000000/(i+1) : Nat) : Real)/1000000000000))
    (fun r _ => invActive_nonneg rho S r) (by
      intro i hi k hk
      obtain ⟨ha,hp,hu⟩ := factorial_block_geometry rho S i k hS hrho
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
  rw [← Finset.mul_sum,← Finset.sum_div,← Nat.cast_sum,finite_reciprocal_sum] at hs
  convert hs using 1 <;> ring

theorem invSq_sum_lower (rho R S : Nat) (hS : 0 < S)
    (hR : 25*S ≤ R) (hrho : 6*rho ≤ S) :
    ((S/64 : Nat) : Real)*(64/(S : Real)^2)*
      (807682224140/1000000000000 : Real) ≤
      ∑ r ∈ Finset.range R,invSqActive rho S r := by
  have hsR : (0 : Real) < S := by exact_mod_cast hS
  have hs := block_sum_lower 64 S R 75 1600 (by decide) hS (by decide) hR
    (invSqActive rho S)
    (fun i => (64/(S : Real)^2)*
      (((64*1000000000000/(i+1)^2 : Nat) : Real)/1000000000000))
    (fun r _ => invSqActive_nonneg rho S r) (by
      intro i hi k hk
      obtain ⟨ha,hp,hu⟩ := factorial_block_geometry rho S i k hS hrho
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
  rw [← Finset.mul_sum,← Finset.sum_div,← Nat.cast_sum,finite_square_reciprocal_sum] at hs
  convert hs using 1 <;> ring

/-- Lower floor count with all remainders retained. -/
theorem cast_floor_uniform (S q : Nat) (hq : 0 < q) (hS : 40000000 ≤ S) :
    ((1/(q : Real))-1/40000000)*(S : Real) ≤ ((S/q : Nat) : Real) := by
  have hqR : (0 : Real) < q := by exact_mod_cast hq
  have hS0 : (40000000 : Real) ≤ S := by exact_mod_cast hS
  have hn : S ≤ q*(S/q)+q := by
    have hdiv := Nat.mod_add_div S q
    have hmod := Nat.mod_lt S hq
    omega
  have hc : (S : Real) ≤ (q : Real)*((S/q : Nat) : Real)+q := by exact_mod_cast hn
  have hd : (S : Real)/(q : Real) ≤ ((S/q : Nat) : Real)+1 := by
    apply (div_le_iff₀ hqR).2
    nlinarith only [hc]
  have he : ((1/(q : Real))-1/40000000)*(S : Real) =
      (S : Real)/(q : Real)-(S : Real)/40000000 := by ring
  rw [he]
  linarith only [hd,hS0]

/-- Normalize the three disjoint-block budgets without identifying any
different determinant or using an asymptotic aspect ratio. -/
theorem normalized_penalty_lower (rho R S : Nat) (hS : 40000000 ≤ S)
    (hR : 25*S ≤ R) (hK : (R : Real) ≤ (25000001/1000000 : Real)*S)
    (hrho : 6*rho ≤ S) :
    (22839/1000000 : Real) ≤
      (((S : Real)-1)*(∑ r ∈ Finset.range R,radialPenalty S r) +
       factLinear S*(∑ r ∈ Finset.range R,invActive rho S r) +
       factQuadratic S*(∑ r ∈ Finset.range R,invSqActive rho S r))/(R : Real)^2 := by
  have hsN : 0 < S := by omega
  have hrN : 0 < R := by omega
  have hs : (0 : Real) < S := by exact_mod_cast hsN
  have hr : (0 : Real) < R := by exact_mod_cast hrN
  have hs0 : (40000000 : Real) ≤ S := by exact_mod_cast hS
  let A : Real := 1-1/40000000
  let B : Real := 1-2/40000000
  let C : Real := 2-3/40000000
  let E : Real := 1-64/40000000
  let M0 : Real := 175225390992815/1000000000000
  let M1 : Real := 3053931409349/1000000000000
  let M2 : Real := 807682224140/1000000000000
  let c0 : Real := A*(1/16-1/40000000)*M0
  let c1 : Real := A*B*E*M1
  let c2 : Real := A*B*C*E*M2/6
  have ha : A*(S : Real) ≤ (S : Real)-1 := by dsimp [A]; linarith
  have hb : B*(S : Real) ≤ (S : Real)-2 := by dsimp [B]; linarith
  have hc : C*(S : Real) ≤ 2*(S : Real)-3 := by dsimp [C]; linarith
  have h16 := cast_floor_uniform S 16 (by decide) hS
  have h64 := cast_floor_uniform S 64 (by decide) hS
  have hrad := radial_sum_lower R S hsN hR
  have hfirst := inv_sum_lower rho R S hsN hR hrho
  have hsecond := invSq_sum_lower rho R S hsN hR hrho
  have hradsum : (1/16-1/40000000 : Real)*S*M0 ≤
      ∑ r ∈ Finset.range R,radialPenalty S r := by
    apply (mul_le_mul_of_nonneg_right h16 (by dsimp [M0]; norm_num)).trans
    exact hrad
  have h64a : E ≤ ((S/64 : Nat) : Real)*(64/(S : Real)) := by
    have hm := mul_le_mul_of_nonneg_right h64
      (by positivity : 0 ≤ 64/(S : Real))
    change ((1/64-1/40000000 : Real)*(S : Real))*(64/(S : Real)) ≤
      ((S/64 : Nat) : Real)*(64/(S : Real)) at hm
    have he : ((1/64-1/40000000 : Real)*(S : Real))*(64/(S : Real))=E := by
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
      (∑ r ∈ Finset.range R,radialPenalty S r) := by
    have hm := mul_le_mul ha hradsum
      (mul_nonneg (mul_nonneg (by norm_num : (0 : Real) ≤ 1/16-1/40000000)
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
  have hR2 : (R : Real)^2 ≤ (25000001/1000000 : Real)^2*(S : Real)^2 := by
    have hh := pow_le_pow_left₀ hr.le hK 2
    simpa only [mul_pow] using hh
  have hcoef : (22839/1000000 : Real)*(25000001/1000000)^2 ≤ c0+c1+c2 := by
    norm_num [c0,c1,c2,A,B,C,E,M0,M1,M2]
  have hmul := mul_le_mul_of_nonneg_right hcoef (sq_nonneg (S : Real))
  have hmulR := mul_le_mul_of_nonneg_left hR2
    (by norm_num : (0 : Real) ≤ 22839/1000000)
  apply (le_div_iff₀ (sq_pos_of_pos hr)).2
  calc
    (22839/1000000 : Real)*(R : Real)^2 ≤
        (22839/1000000 : Real)*((25000001/1000000 : Real)^2*(S : Real)^2) := hmulR
    _ = ((22839/1000000 : Real)*(25000001/1000000 : Real)^2)*(S : Real)^2 := by ring
    _ ≤ (c0+c1+c2)*(S : Real)^2 := hmul
    _ = c0*(S : Real)^2+c1*(S : Real)^2+c2*(S : Real)^2 := by ring
    _ ≤ _ := add_le_add (add_le_add h0 h1) h2

/-- Logarithmic derivative factor: the two factorial corrections apply
only on the active rows. The inactive rows keep the original bound. -/
theorem derivative_log_le (rho S r : Nat) (hrho : 0 < rho) (hS : 3 ≤ S) :
    Real.log (derivativeFactor rho S r) ≤
      (2*(S-1) : Nat)*max 0 (Real.log ((r : Real)/rho)) -
      factLinear S*invActive rho S r - factQuadratic S*invSqActive rho S r := by
  have hrhoR : (0 : Real) < rho := by exact_mod_cast hrho
  unfold derivativeFactor invActive invSqActive
  split_ifs with h
  · have hr : 0 < r := by omega
    have hrR : (0 : Real) < r := by exact_mod_cast hr
    have hj : S-1 ≤ r := by omega
    have hfp : 0 < (r+1-(S-1))^(S-1) := pow_pos (by omega) _
    have hf : 0 < r.descFactorial (S-1) :=
      hfp.trans_le (Nat.pow_sub_le_descFactorial r (S-1))
    have hfR : (0 : Real) < r.descFactorial (S-1) := by exact_mod_cast hf
    have hratio : (1 : Real) ≤ (r : Real)/rho :=
      (le_div_iff₀ hrhoR).2 (by
        rw [one_mul]
        exact_mod_cast (show rho ≤ r by omega))
    have hmax := Real.log_nonneg hratio
    rw [max_eq_right hmax,Real.log_pow,Real.log_div hfR.ne' (pow_ne_zero _ hrhoR.ne'),
      Real.log_pow,Real.log_div hrR.ne' hrhoR.ne']
    have hh := twice_log_desc_ratio_le r (S-1) hr hj
    rw [Real.log_div hfR.ne' (pow_ne_zero _ hrR.ne'),Real.log_pow] at hh
    unfold factQuadratic factLinear
    push_cast [Nat.cast_sub (show 1 ≤ S by omega)] at hh ⊢
    ring_nf at hh ⊢
    linarith only [hh]
  · rw [Real.log_pow,log_max_one_ratio rho r hrho]
    ring_nf
    <;> rfl

theorem row_log_le (rho S r s : Nat) (n : Real)
    (hrho : 0 < rho) (hS : 3 ≤ S) (hn : 0 < n) :
    Real.log (2*n*S*rowSquareBound rho S r s) ≤
      SharpRadialDetBound.rowLog S rho n r s -
      (2*s : Nat)*radialPenalty S r -
      factLinear S*invActive rho S r - factQuadratic S*invSqActive rho S r := by
  have hr : (0 : Real) < rho := by exact_mod_cast hrho
  have hs : (0 : Real) < S := by exact_mod_cast (show 0 < S by omega)
  have hb := bandBase_pos S r
  have hf := derivativeFactor_pos rho S r hrho (by omega)
  have hd := derivative_log_le rho S r hrho hS
  have hB := rowSquareBound_pos rho S r s hrho (by omega)
  rw [Real.log_mul (show (2*n*(S : Real)) ≠ 0 by positivity) hB.ne']
  unfold rowSquareBound SharpRadialDetBound.rowLog radialPenalty
  have hp := pow_ne_zero (2*(r+s)) hr.ne'
  rw [Real.log_mul (pow_ne_zero (2*s) hb.ne') (mul_ne_zero hp hf.ne'),
    Real.log_mul hp hf.ne',Real.log_pow,Real.log_pow]
  linarith only [hd]

/-- Exact row aggregation on the original Gram. Only generic geometric
guards are required; this theorem does not assume a discriminant bound. -/
theorem normalized_original_gram_upper (Q : Finset (Int × Int)) (D R S rho : Nat) (n : Real)
    (hD : 0 < D) (hS : 40000000 ≤ S) (hR : 25*S ≤ R)
    (hK : (R : Real) ≤ (25000001/1000000 : Real)*S)
    (hrho : 1000 ≤ rho) (hrhoS : 6*rho ≤ S) (hrhoR : rho < R)
    (hcard : 2*(R-1)+(S-1) < Q.card) (hnpos : 0 < n)
    (hn : (Q.card : Real) ≤ n) (hbound : ∀ q ∈ Q, ‖pairEval D q‖ ≤ rho) :
    Real.log ((integerRectangularTraceGram Q D S R S).det : Real)/
      comparisonScale R S ≤ enderUpperB R S S rho n/comparisonScale R S-22839/1000000 := by
  have hSn : 0 < S := by omega
  have hRn : 0 < R := by omega
  have hs : (0 : Real) < S := by exact_mod_cast hSn
  have hr : (0 : Real) < R := by exact_mod_cast hRn
  have hscale := comparisonScale_pos R S hRn hSn
  have hu := Phase434.integer_log_upper Q D R S rho n hD (by omega) (by omega)
    hrho hcard hnpos hn hbound
  have hrow :
    (∑ r ∈ Finset.range R, ∑ s ∈ Finset.range S,
      Real.log (2*n*S*rowSquareBound rho S r s)) ≤
      ∑ r ∈ Finset.range R, ∑ s ∈ Finset.range S,
      (SharpRadialDetBound.rowLog S rho n r s - (2*s : Nat)*radialPenalty S r -
        factLinear S*invActive rho S r-factQuadratic S*invSqActive rho S r) := by
    apply Finset.sum_le_sum
    intro r _
    apply Finset.sum_le_sum
    intro s _
    exact row_log_le rho S r s n (by omega) (by omega) hnpos
  have hinner (r : Nat) :
    (∑ s ∈ Finset.range S, (2*s : Nat)*radialPenalty S r) =
      (S : Real)*((S : Real)-1)*radialPenalty S r := by
    push_cast
    rw [← Finset.sum_mul,← Finset.mul_sum,sum_linear_real]
    ring
  have hsum :
      (∑ r ∈ Finset.range R, ∑ s ∈ Finset.range S,
        (SharpRadialDetBound.rowLog S rho n r s - (2*s : Nat)*radialPenalty S r -
          factLinear S*invActive rho S r-factQuadratic S*invSqActive rho S r)) =
      (∑ r ∈ Finset.range R, ∑ s ∈ Finset.range S,SharpRadialDetBound.rowLog S rho n r s) -
      (S : Real)*(((S : Real)-1)*(∑ r ∈ Finset.range R,radialPenalty S r) +
       factLinear S*(∑ r ∈ Finset.range R,invActive rho S r) +
       factQuadratic S*(∑ r ∈ Finset.range R,invSqActive rho S r)) := by
    simp only [Finset.sum_sub_distrib,hinner,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    have e0 : (∑ r ∈ Finset.range R, (S : Real)*((S : Real)-1)*radialPenalty S r) =
        (S : Real)*((S : Real)-1)*(∑ r ∈ Finset.range R,radialPenalty S r) := by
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
  have hpen' : (22839/1000000 : Real)*comparisonScale R S ≤
      (S : Real)*(((S : Real)-1)*(∑ r ∈ Finset.range R,radialPenalty S r) +
       factLinear S*(∑ r ∈ Finset.range R,invActive rho S r) +
       factQuadratic S*(∑ r ∈ Finset.range R,invSqActive rho S r)) := by
    unfold comparisonScale
    nlinarith only [hscaled]
  have hlog : Real.log ((integerRectangularTraceGram Q D S R S).det : Real) ≤
      enderUpperB R S S rho n-(22839/1000000 : Real)*comparisonScale R S := by
    linarith only [hu,hrow,hbase,hpen']
  have hh := div_le_div_of_nonneg_right hlog hscale.le
  rw [sub_div,mul_div_assoc,div_self hscale.ne',mul_one] at hh
  exact hh

end
end TenthDiscriminant.Phase436

#print axioms TenthDiscriminant.Phase436.block_sum_lower
#print axioms TenthDiscriminant.Phase436.radial_prefix_lower
#print axioms TenthDiscriminant.Phase436.normalized_penalty_lower
#print axioms TenthDiscriminant.Phase436.normalized_original_gram_upper
#audit_namespace TenthDiscriminant.Phase436
