/-
Candidate companion to the uploaded L37_CognifoldOperator.lean.
Not compiled here. Keep separate from the tenth-discriminant Lean root.
The original uses the finite Pi (sup) norm; this patch only concerns
its abstract normed-space definitions, not the Euclidean Hecke model.
-/
import ConnectionLaplacian.L37_CognifoldOperator

namespace ConnectionLaplacian

theorem cogplus_isometry_forces_identity {n : ℕ} (cp : CogPlus n)
    (hcp : ∀ v, norm (cp.proj v) = norm v) : ∀ v, cp.proj v = v := by
  intro v
  have hz : cp.proj (cp.proj v - v) = 0 := by
    rw [map_sub, cp.idempotent, sub_self]
  have hn : norm (cp.proj v - v) = 0 := by
    rw [← hcp, hz, norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

theorem cognifold_step_succeeds_iff_local_nonzero {n : ℕ}
    (ft : FractalThread n) (sw : AdiabaticSwirl n) (cp : CogPlus n)
    (s : CognifoldState n) :
    (∃ s' : CognifoldState n, cognifold_step ft sw cp s = some s') ↔
      cp.proj (sw.map (ft.map s.vec)) ≠ 0 := by
  classical
  by_cases hv : cp.proj (sw.map (ft.map s.vec)) ≠ 0
  · simp [cognifold_step, hv]
  · simp [cognifold_step, hv]

end ConnectionLaplacian
