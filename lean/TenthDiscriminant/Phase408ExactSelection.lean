import TenthDiscriminant.Phase407FoldedColumnTransport
import TenthDiscriminant.FloorSum

/-!
Phase408: exact selection budget on the folded original column universe.
The finite deficit is evaluated without constructing a production matrix.
Research candidate; compilation and independent review remain required.
-/
namespace TenthDiscriminant.Phase408
open scoped BigOperators Classical
open TenthDiscriminant.Phase406 TenthDiscriminant.Phase407
set_option autoImplicit false
noncomputable section

/-- Twice the deficit for one floor layer, on a complete derivative
range containing every block with positive deficit. -/
theorem layer_deficit_twice (J P q : Nat) (hP : 0 < P)
    (hq : q*P ≤ J) :
    2*(∑ j ∈ Finset.range J, (q-j/P)) = P*q*(q+1) := by
  classical
  have hsub : Finset.range (q*P) ⊆ Finset.range J :=
    Finset.range_mono hq
  have hsum : (∑ j ∈ Finset.range (q*P), (q-j/P)) =
      ∑ j ∈ Finset.range J, (q-j/P) := by
    apply Finset.sum_subset hsub
    intro j hj hjnot
    have hge : q*P ≤ j := by simpa only [Finset.mem_range,not_lt] using hjnot
    have hdiv := (Nat.le_div_iff_mul_le hP).2 hge
    omega
  rw [← hsum]
  have hpoint : ∀ j ∈ Finset.range (q*P), j/P ≤ q := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    apply Nat.div_le_of_le_mul
    simpa only [Nat.mul_comm] using hj'.le
  have he : (∑ j ∈ Finset.range (q*P), (q-j/P)) =
      q*P*q-floorSum (q*P) P := by
    rw [Finset.sum_tsub_distrib _ hpoint]
    simp [floorSum,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
  have hle : floorSum (q*P) P ≤ q*P*q := by
    unfold floorSum
    calc
      _ ≤ ∑ j ∈ Finset.range (q*P), q :=
        Finset.sum_le_sum hpoint
      _ = _ := by simp
  have hdiv : q*P/P=q := Nat.mul_div_cancel q hP
  have hmod : q*P%P=0 := by simp
  have hfloor := floorSum_scaled (q*P) P
  rw [hdiv,hmod] at hfloor
  simp only [mul_zero,add_zero] at hfloor
  have hcancel := Nat.sub_add_cancel hle
  rw [he]
  nlinarith only [hfloor,hcancel]

/-- Selection inequality for one complete derivative layer. The same
finite slot universe is used as in the actual folded Gram. -/
theorem layer_floorSum_le_selection {κ : Type*} [Fintype κ] [DecidableEq κ]
    (J P n : Nat) (hP : 0 < P) (hC : 0 < Fintype.card κ)
    (hcap : n ≤ Fintype.card κ * J)
    (f : Fin n → Fin J × κ) (hf : Function.Injective f) :
    floorSum n (Fintype.card κ*P) ≤
      ∑ i : Fin n, ((f i).1.val/P) := by
  classical
  let C := Fintype.card κ
  let B := C*P
  let q := n/B
  let r := n%B
  have hB : 0 < B := Nat.mul_pos hC hP
  have hdecomp : B*q+r=n := Nat.div_add_mod n B
  have hqp : q*P ≤ J := by
    have hh : C*(q*P) ≤ C*J := by
      calc
        C*(q*P) = B*q := by dsimp [B]; ring
        _ ≤ n := by omega
        _ ≤ C*J := hcap
    exact Nat.le_of_mul_le_mul_left hh hC
  have hdual := injection_threshold_bound n
    (fun c : Fin J × κ => c.1.val/P) q f hf
  have hsum : (∑ c : Fin J × κ, (q-c.1.val/P)) =
      C*(∑ j ∈ Finset.range J, (q-j/P)) := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum]
    exact congrArg (fun z : Nat => C*z)
      (Fin.sum_univ_eq_sum_range (fun j : Nat => q-j/P) J)
  rw [hsum] at hdual
  have hdef := layer_deficit_twice J P q hP hqp
  have hdefC := congrArg (fun x : Nat => C*x) hdef
  have hfloor := floorSum_scaled n B
  change 2*floorSum n B+B*q=B*q^2+2*q*r at hfloor
  have hdecompQ := congrArg (fun x : Nat => 2*q*x) hdecomp
  have hB' : B=C*P := rfl
  change floorSum n B ≤ _
  nlinarith only [hdual,hdefC,hfloor,hdecompQ,
    show B*q*(q+1)=C*(P*q*(q+1)) by dsimp [B]; ring]

/-- Five layers, with a common injection, not five independent
determinants. -/
def selectionCost (n C p : Nat) : Nat :=
  ∑ e ∈ Finset.Ico 2 7, floorSum n (C*p^e)

theorem selectionCost_le_folded_selection
    (D rho J n p : Nat) (hD : 0 < D) (hp : 0 < p)
    (hC : 0 < (ellipsePairs D rho).card)
    (hcap : n ≤ (ellipsePairs D rho).card*J)
    (f : Fin n → FoldSlot (ellipsePairs D rho) J)
    (hf : Function.Injective f) :
    selectionCost n (ellipsePairs D rho).card p ≤
      ∑ i : Fin n, fiveWeight p (f i).1.val := by
  classical
  unfold selectionCost fiveWeight
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro e he
  have hcard := ellipse_folded_point_card D rho hD
  have h := layer_floorSum_le_selection J (p^e) n
    (pow_pos hp _) (by rwa [hcard]) (by rwa [hcard]) f hf
  rwa [hcard] at h

/-- A sharper finite rounding bound, using the exact division remainder
rather than charging one full floor per selected column. -/
theorem floorSum_quadratic_lower (n B : Nat) (hB : 0 < B) :
    n^2 ≤ 2*B*floorSum n B+B*n := by
  let q := n/B
  let r := n%B
  have hd : B*q+r=n := Nat.div_add_mod n B
  have hs : 2*floorSum n B+B*q=B*q^2+2*q*r :=
    floorSum_scaled n B
  have hsm := congrArg (fun x : Nat => B*x) hs
  have hdm := congrArg (fun x : Nat => B*x) hd
  have hd2 := congrArg (fun x : Nat => x^2) hd
  have hr : r ≤ B := (Nat.mod_lt n hB).le
  have hrem : r*r ≤ B*r := Nat.mul_le_mul_right r hr
  nlinarith only [hsm,hdm,hd2,hrem]

/-- Actual original binary divisor with its explicit finite selection
budget. No injection premise remains at this interface. -/
theorem binary_original_selection_dvd (D rho J R S : Nat)
    (hD : 0 < D) (hC : 0 < (ellipsePairs D rho).card)
    (hcap : R*S ≤ (ellipsePairs D rho).card*J) :
    (2 : Int)^(Phase331.jointBinaryGramExponent R S+
      2*selectionCost (R*S) (ellipsePairs D rho).card 2) ∣
      (integerRectangularTraceGram (ellipsePairs D rho) D J R S).det := by
  have h := binary_folded_joint_dvd D rho J R S hD
    (selectionCost (R*S) (ellipsePairs D rho).card 2)
    (fun f hf => selectionCost_le_folded_selection
      D rho J (R*S) 2 hD (by decide) hC hcap f hf)
  rw [binaryNullBidirectionalBasisExponent_sum] at h
  simpa only [Phase331.jointBinaryGramExponent, Nat.mul_add, Nat.add_assoc] using h

/-- The selected odd prime receives a replacement row-plus-column
exponent on the original Gram. -/
theorem odd_original_selection_dvd
    (D rho J R S p : Nat) [Fact p.Prime] (hD : 0 < D)
    (hp2 : p ≠ 2) (hnonsquare : ¬ IsSquare (-(D : ZMod p)))
    (hselected : Phase323.selectedOddHorizontalPrime p)
    (hC : 0 < (ellipsePairs D rho).card)
    (hcap : R*S ≤ (ellipsePairs D rho).card*J) :
    (p : Int)^(2*(Phase323.extendedOddValuationWeight R S p+
      selectionCost (R*S) (ellipsePairs D rho).card p)) ∣
      (integerRectangularTraceGram (ellipsePairs D rho) D J R S).det := by
  have h := odd_folded_joint_dvd D rho J R S p hD hp2 hnonsquare
    (selectionCost (R*S) (ellipsePairs D rho).card p)
    (fun f hf => selectionCost_le_folded_selection
      D rho J (R*S) p hD (Fact.out : p.Prime).pos hC hcap f hf)
  rw [Finset.sum_add_distrib,sum_rectangularBasisExponent,
    Phase228.sum_horizontalBasisExponent] at h
  simpa only [Phase323.extendedOddValuationWeight,if_pos hselected,
    Phase259.floorMass] using h

end
end TenthDiscriminant.Phase408

#print axioms TenthDiscriminant.Phase408.layer_deficit_twice
#print axioms TenthDiscriminant.Phase408.layer_floorSum_le_selection
#print axioms TenthDiscriminant.Phase408.floorSum_quadratic_lower
#print axioms TenthDiscriminant.Phase408.binary_original_selection_dvd
#print axioms TenthDiscriminant.Phase408.odd_original_selection_dvd
