import TenthDiscriminant.LogEnclosure
import TenthDiscriminant.AxiomAudit

/-! Phase435: discrete summation ingredients for the same-Gram upper.
No integral estimate or determinant cutoff is asserted in this module.
Exact finite arithmetic is kept separate from source-level transport. -/
namespace TenthDiscriminant.Phase435
open scoped BigOperators
set_option autoImplicit false
noncomputable section

/-- A one-term odd-log prefix already proves the quadratic decay.
No extra differentiability or numerical approximation is required. -/
theorem log_one_sub_quadratic_le (x : Real) (hx : 0 ≤ x) (hx1 : x < 1) :
    Real.log (1-x) ≤ -x-x^2/2 := by
  let z : Real := x/(2-x)
  have h1 : 0 < 1-x := by linarith
  have h2 : 0 < 2-x := by linarith
  have hz0 : 0 ≤ z := div_nonneg hx h2.le
  have hz1 : z < 1 := (div_lt_one h2).2 (by linarith)
  have hden : 0 < 1/(1-x)+1 := by positivity
  have htrans : (1/(1-x)-1)/(1/(1-x)+1) = z := by
    dsimp [z]
    field_simp [h1.ne',h2.ne',hden.ne'] <;> ring <;> simp
  have hlog := log_transform_identity (1/(1-x)) (by positivity)
  rw [htrans,Real.log_div (by norm_num) h1.ne',Real.log_one,zero_sub] at hlog
  have hp := oddLogPrefix_le 1 z hz0 hz1
  have he : oddLogPrefix 1 z = 2*z := by
    norm_num [oddLogPrefix,oddLogTerm,Finset.sum_range_succ]
  rw [he,hlog] at hp
  have hquad : x+x^2/2 ≤ 2*z := by
    dsimp [z]
    rw [← mul_div_assoc]
    apply (le_div_iff₀ h2).2
    nlinarith only [mul_nonneg hx (sq_nonneg x)]
  linarith only [hp,hquad]

/-- Log of the actual falling factorial ratio, not a rising factorial. -/
theorem log_desc_ratio_sum (r J : Nat) (hr : 0 < r) (hJ : J ≤ r) :
    Real.log ((r.descFactorial J : Real)/(r : Real)^J) =
      ∑ k ∈ Finset.range J, Real.log (1-(k : Real)/(r : Real)) := by
  have hrR : (0 : Real) < r := by exact_mod_cast hr
  induction J with
  | zero => simp [Nat.descFactorial]
  | succ J ih =>
    have hJr : J ≤ r := by omega
    have hfp : 0 < (r+1-J)^J := pow_pos (by omega) _
    have hf : 0 < r.descFactorial J :=
      hfp.trans_le (Nat.pow_sub_le_descFactorial r J)
    have hfR : (0 : Real) < r.descFactorial J := by exact_mod_cast hf
    have hsR : (0 : Real) < ((r-J : Nat) : Real) := by
      exact_mod_cast (show 0 < r-J by omega)
    have hratio : ((r-J : Nat) : Real)/(r : Real) =
        1-(J : Real)/(r : Real) := by
      rw [Nat.cast_sub hJr]
      field_simp [hrR.ne'] <;> ring
    calc
      _ = Real.log (((r.descFactorial J : Real)/(r : Real)^J)*
          (((r-J : Nat) : Real)/(r : Real))) := by
        congr 1
        rw [Nat.descFactorial_succ,Nat.cast_mul,pow_succ]
        field_simp [hrR.ne'] <;> ring
      _ = Real.log ((r.descFactorial J : Real)/(r : Real)^J) +
          Real.log (((r-J : Nat) : Real)/(r : Real)) := by
        rw [Real.log_mul (div_pos hfR (pow_pos hrR _)).ne'
          (div_pos hsR hrR).ne']
      _ = _ := by rw [ih hJr,hratio,Finset.sum_range_succ]

theorem sum_linear_real (J : Nat) :
    (∑ k ∈ Finset.range J, (k : Real)) =
      (J : Real)*((J : Real)-1)/2 := by
  induction J with
  | zero => simp
  | succ J ih => rw [Finset.sum_range_succ,ih,Nat.cast_succ]; ring

theorem sum_square_real (J : Nat) :
    (∑ k ∈ Finset.range J, (k : Real)^2) =
      (J : Real)*((J : Real)-1)*(2*(J : Real)-1)/6 := by
  induction J with
  | zero => simp
  | succ J ih => rw [Finset.sum_range_succ,ih,Nat.cast_succ]; ring

theorem twice_log_desc_ratio_le (r J : Nat) (hr : 0 < r) (hJ : J ≤ r) :
    2*Real.log ((r.descFactorial J : Real)/(r : Real)^J) ≤
      -(J : Real)*((J : Real)-1)/(r : Real) -
      (J : Real)*((J : Real)-1)*(2*(J : Real)-1)/(6*(r : Real)^2) := by
  have hrR : (0 : Real) < r := by exact_mod_cast hr
  have hs : (∑ k ∈ Finset.range J,
      2*Real.log (1-(k : Real)/(r : Real))) ≤
      ∑ k ∈ Finset.range J,
        (-(2*(k : Real))/(r : Real)-(k : Real)^2/(r : Real)^2) := by
    apply Finset.sum_le_sum
    intro k hk
    have hklt : k < r := (Finset.mem_range.mp hk).trans_le hJ
    have hkr : (k : Real) < (r : Real) := by exact_mod_cast hklt
    have h := log_one_sub_quadratic_le ((k : Real)/(r : Real))
      (by positivity) ((div_lt_one hrR).2 hkr)
    rw [div_pow] at h
    have hm := mul_le_mul_of_nonneg_left h (by norm_num : (0 : Real) ≤ 2)
    convert hm using 1 <;> ring
  have he : (∑ k ∈ Finset.range J,
        (-(2*(k : Real))/(r : Real)-(k : Real)^2/(r : Real)^2)) =
      (-(2 : Real)/(r : Real))*(∑ k ∈ Finset.range J, (k : Real)) -
      (1/(r : Real)^2)*(∑ k ∈ Finset.range J, (k : Real)^2) := by
    rw [Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro k hk
      ring
    · apply Finset.sum_congr rfl
      intro k hk
      ring
  rw [← Finset.mul_sum,← log_desc_ratio_sum r J hr hJ,he,
    sum_linear_real,sum_square_real] at hs
  convert hs using 1 <;> ring

/-- Explicit block start; using a selected block avoids ceil cardinality
and fiber counting machinery. Every selected row is an original row. -/
def bandStart (q S i : Nat) : Nat := (i*S+q-1)/q

theorem bandStart_bounds (q S i : Nat) (hq : 0 < q) :
    i*S ≤ q*bandStart q S i ∧ q*bandStart q S i ≤ i*S+q-1 := by
  unfold bandStart
  have hdiv := Nat.mod_add_div (i*S+q-1) q
  have hmod := Nat.mod_lt (i*S+q-1) hq
  omega

theorem block_index_bounds (q S i k : Nat) (hq : 0 < q) (hk : k < S/q) :
    i*S ≤ q*(bandStart q S i+k) ∧
      q*(bandStart q S i+k) < (i+1)*S := by
  obtain ⟨hlo,hhi⟩ := bandStart_bounds q S i hq
  have hmul := Nat.mul_le_mul_left q (show k+1 ≤ S/q by omega)
  rw [Nat.mul_add,Nat.mul_one] at hmul
  have hdiv : q*(S/q) ≤ S := by
    simpa only [Nat.mul_comm] using Nat.div_mul_le_self S q
  constructor
  · rw [Nat.mul_add]
    omega
  · rw [Nat.mul_add,Nat.add_mul,Nat.one_mul]
    omega

theorem block_band (q S i k : Nat) (hq : 0 < q) (hS : 0 < S)
    (hk : k < S/q) :
    q*(bandStart q S i+k)/S = i := by
  obtain ⟨hlo,hhi⟩ := block_index_bounds q S i k hq hk
  have hl := (Nat.le_div_iff_mul_le hS).2 hlo
  have hh := (Nat.div_lt_iff_lt_mul hS).2 hhi
  omega

theorem blocks_injective (q S i j k l : Nat) (hq : 0 < q) (hS : 0 < S)
    (hk : k < S/q) (hl : l < S/q)
    (h : bandStart q S i+k = bandStart q S j+l) : i=j ∧ k=l := by
  have he := congrArg (fun r : Nat => q*r/S) h
  change q*(bandStart q S i+k)/S = q*(bandStart q S j+l)/S at he
  rw [block_band q S i k hq hS hk,block_band q S j l hq hS hl] at he
  subst j
  exact ⟨rfl,by omega⟩

/-- Finite integer certificate; denominator lcm(1,3,5,7)=105.
The analytic identification with the odd prefix is a separate step. -/
def zNum (i : Nat) : Nat := 499999*(i-16)-16000000
def zDen (i : Nat) : Nat := 1500001*(i-16)+16000000

def radialPrefixNum (i : Nat) : Nat :=
  2*(105*zNum i*zDen i^6+35*zNum i^3*zDen i^4+
    21*zNum i^5*zDen i^2+15*zNum i^7)

def radialPrefixDen (i : Nat) : Nat := 105*zDen i^7
def logMassScaled (i : Nat) : Nat :=
  1000000000000*radialPrefixNum i/radialPrefixDen i

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
theorem finite_radial_sum :
    (∑ i ∈ Finset.Ico 49 400, logMassScaled i) = 175225390992815 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
theorem finite_reciprocal_sum :
    (∑ i ∈ Finset.Ico 75 1600, 1000000000000/(i+1)) = 3053931409349 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
theorem finite_square_reciprocal_sum :
    (∑ i ∈ Finset.Ico 75 1600, (64*1000000000000)/(i+1)^2) = 807682224140 := by
  decide +kernel

end
end TenthDiscriminant.Phase435

#print axioms TenthDiscriminant.Phase435.log_one_sub_quadratic_le
#print axioms TenthDiscriminant.Phase435.twice_log_desc_ratio_le
#print axioms TenthDiscriminant.Phase435.blocks_injective
#print axioms TenthDiscriminant.Phase435.finite_radial_sum
#audit_namespace TenthDiscriminant.Phase435
