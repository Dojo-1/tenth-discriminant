import TenthDiscriminant.RadialJetMajorant
import TenthDiscriminant.Phase435DiscreteSums

/-! Local source transports for the Phase441 candidate. Both estimates
use the original ordinary derivatives, not a new Gram or selected minor.
Uniform summation and actual-field transport remain separate. -/
namespace TenthDiscriminant.Phase442
open scoped BigOperators
set_option autoImplicit false
noncomputable section

def radialBand (i : Nat) : Real :=
  (500001/1000000 : Real)+(1-500001/1000000)*(64/(i : Real))

/-- The sharper radial multiplier applies to ALL original derivatives
within each eligible row. The row coordinate is an explicit integer
band; no asymptotic ratio is substituted. -/
theorem banded_ordinary_jet (rho S r s j i : Nat)
    (hrho : 1000 ≤ rho) (hS : 0 < S) (hs : s < S) (hj : j < S)
    (hi : 64 ≤ i) (hblock : i*S ≤ 64*r) (hjr : j ≤ r)
    (z : Complex) (hz : ‖z‖ ≤ rho) :
    ‖RadialJetMajorant.jet (rho^2/2 : Nat) r s j z‖ ≤
      radialBand i^s*(r.descFactorial j : Real)*(rho : Real)^(r+s-j) := by
  have hm := Nat.mul_le_mul_right S hi
  have hSr : S ≤ r := by omega
  have hr : 0 < r := by omega
  have hrR : (0 : Real) < r := by exact_mod_cast hr
  have hiR : (0 : Real) < i := by exact_mod_cast (show 0 < i by omega)
  have hc : i*j ≤ 64*r := (Nat.mul_le_mul_left i hj.le).trans hblock
  have hratio : (j : Real)/(r : Real) ≤ 64/(i : Real) := by
    apply (div_le_div_iff₀ hrR hiR).2
    have hcR : (i : Real)*j ≤ 64*(r : Real) := by exact_mod_cast hc
    linarith only [hcR]
  apply RadialJetMajorant.Phase442.ordinary_jet_gain rho r s j hrho hr (by omega)
    hjr _ _ z hz
  unfold radialBand
  exact add_le_add_left (mul_le_mul_of_nonneg_left hratio (by norm_num)) _

theorem radialBand_pos (i : Nat) : 0 < radialBand i := by
  unfold radialBand
  exact add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg (by norm_num) (by positivity))

theorem radialBand_le_one (i : Nat) (hi : 64 ≤ i) : radialBand i ≤ 1 := by
  have hiR : (64 : Real) ≤ i := by exact_mod_cast hi
  have h : (64 : Real)/(i : Real) ≤ 1 := (div_le_one (by linarith)).2 hiR
  unfold radialBand
  linarith only [h]

/-- Exact derivative-depth remainder relative to the old crude row
maximum. Guard j<=r excludes vanishing high derivatives from logarithms.
The comparison is valid also at j=0, with its polynomial corrections zero. -/
theorem short_factorial_log (rho r J j : Nat) (hrho : 0 < rho)
    (hrrho : rho ≤ r) (hj : j ≤ r) (hJ : j ≤ J) :
    2*Real.log ((r.descFactorial j : Real)/(rho : Real)^j) ≤
      2*(J : Real)*Real.log ((r : Real)/rho) -
      (2*((J : Real)-j)*Real.log ((r : Real)/rho) +
        (j : Real)*((j : Real)-1)/(r : Real) +
        (j : Real)*((j : Real)-1)*(2*(j : Real)-1)/(6*(r : Real)^2)) := by
  have hr : 0 < r := by omega
  have hrR : (0 : Real) < r := by exact_mod_cast hr
  have hpR : (0 : Real) < rho := by exact_mod_cast hrho
  have hfp : 0 < (r+1-j)^j := pow_pos (by omega) _
  have hf : 0 < r.descFactorial j := hfp.trans_le (Nat.pow_sub_le_descFactorial r j)
  have hfR : (0 : Real) < r.descFactorial j := by exact_mod_cast hf
  have hlog := Phase435.twice_log_desc_ratio_le r j hr hj
  have he : 2*Real.log ((r.descFactorial j : Real)/(rho : Real)^j) =
      2*(j : Real)*Real.log ((r : Real)/rho) +
      2*Real.log ((r.descFactorial j : Real)/(r : Real)^j) := by
    rw [Real.log_div hfR.ne' (pow_ne_zero _ hpR.ne'),
      Real.log_div hfR.ne' (pow_ne_zero _ hrR.ne'),Real.log_div hrR.ne' hpR.ne',
      Real.log_pow,Real.log_pow]
    ring
  rw [he]
  calc
    _ ≤ 2*(j : Real)*Real.log ((r : Real)/rho) +
        (-(j : Real)*((j : Real)-1)/(r : Real) -
          (j : Real)*((j : Real)-1)*(2*(j : Real)-1)/(6*(r : Real)^2)) :=
      add_le_add_left hlog _
    _ = _ := by ring

/-- The local short sector lies above rho when rho<=S/6; the high
derivatives remain exactly zero, as in the original source. -/
theorem short_band_guard (rho S r i : Nat) (hS : 0 < S)
    (hrho : 6*rho ≤ S) (hi : 11 ≤ i) (hblock : i*S ≤ 64*r) :
    rho ≤ r := by
  have hm := Nat.mul_le_mul_right S hi
  omega

end
end TenthDiscriminant.Phase442

#print axioms TenthDiscriminant.RadialJetMajorant.Phase442.coefficient_positive_expansion
#print axioms TenthDiscriminant.RadialJetMajorant.Phase442.coefficient_sharp
#print axioms TenthDiscriminant.RadialJetMajorant.Phase442.ordinary_jet_gain
#print axioms TenthDiscriminant.Phase442.banded_ordinary_jet
#print axioms TenthDiscriminant.Phase442.short_factorial_log
#audit_namespace TenthDiscriminant.RadialJetMajorant.Phase442
#audit_namespace TenthDiscriminant.Phase442
