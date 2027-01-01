import TenthDiscriminant.Phase525Field

/-! Research-only bridge. The exact ellipse count must independently supply
1000*M ≤ 57009*S. No field cutoff is asserted here. -/
namespace Phase528

theorem budget (S k N M : ℕ) (hs : 7470000 ≤ S)
    (hk : k = 7*S/40) (rowsHigh : 20*S^2 ≤ N)
    (points : 1000*M ≤ 57009*S) :
    17540*S^3 + 10000*M*k*(k+1) ≤ 10000*N*k := by
  have e : 100230*S + 570090*(k+1) ≤ 200000*S := by omega
  have g : 17540*S ≤ 100230*k := by omega
  have l := Nat.mul_le_mul_right (S^2) g
  have u := Nat.mul_le_mul_right (S*k) e
  have v := Nat.mul_le_mul_right k rowsHigh
  have w := Nat.mul_le_mul_right (k*(k+1)) points
  nlinarith only [l,u,v,w]

end Phase528
