import TenthDiscriminant.Phase511Gram

namespace TenthDiscriminant.Phase512
open Phase498 Phase499

/-- All active jet terms preserve the integer label and the selected section. -/
theorem preserved_labels (R S : ℕ) (i : Fin (R*S)) (t : ℕ)
    (hi : selected S (i.val/S) (i.val%S)) (ht : t ≤ i.val%S) :
    let j := targetFin R S i t
    ((j.val/S : ℕ) : ℤ) - (j.val%S : ℕ) = ((i.val/S : ℕ) : ℤ) - (i.val%S : ℕ) ∧
    indexOfRow S (j.val/S) (j.val%S) = indexOfRow S (i.val/S) (i.val%S) ∧
    selected S (j.val/S) (j.val%S) := by
  have hS : 0 < S := by
    by_contra! h
    have hz : S = 0 := by omega
    have hlt := i.isLt
    simp [hz] at hlt
  have hv := section_valid _ _ _ hS hi
  have ht' : t ≤ min (i.val/S) (i.val%S) := by omega
  obtain ⟨hr,hs⟩ := targetFin_labels R S i t ht'
  have he : indexOfRow S ((targetFin R S i t).val/S) ((targetFin R S i t).val%S) =
      indexOfRow S (i.val/S) (i.val%S) := by
    unfold indexOfRow
    rw [hr,hs]
    congr 1
    omega
  dsimp only
  refine ⟨?_,he,?_⟩
  · rw [hr,hs]
    omega
  · unfold selected
    rw [he]
    exact hi

end TenthDiscriminant.Phase512
