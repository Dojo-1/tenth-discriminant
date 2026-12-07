import Mathlib

/-! Research-only elementary integer divisibility draft.
Not imported by the verified library root. No Lean compilation claimed.
The ideal-index and norm bridge is separate from this integer identity. -/
namespace TenthDiscriminant.Phase421
set_option autoImplicit false

def ContentDivides (t a b r s e c : Int) : Prop :=
  t ∣ a*b ∧ t ∣ -(a*s) ∧ t ∣ a ∧ t ∣ -(b*r) ∧
  t ∣ b ∧ t ∣ r*s-c ∧ t ∣ e-r-s

/-- The nonzero entries of the four product-lattice columns have exactly
    the common divisors of `a`, `b`, and `e-r-s`, assuming the first root
    congruence. This is an integer lemma, not yet an ideal-content theorem. -/
theorem contentDivides_iff (t a b r s e c : Int)
    (hr : a ∣ r*r-e*r+c) :
    ContentDivides t a b r s e c ↔
      t ∣ a ∧ t ∣ b ∧ t ∣ e-r-s := by
  constructor
  · intro h
    rcases h with ⟨_,_,ha,_,hb,_,he⟩
    exact ⟨ha,hb,he⟩
  · rintro ⟨⟨u,hu⟩,⟨v,hv⟩,⟨w,hw⟩⟩
    obtain ⟨k,hk⟩ := hr
    unfold ContentDivides
    refine ⟨⟨u*b, by rw [hu]; ring⟩,
      ⟨-(u*s), by rw [hu]; ring⟩, ⟨u,hu⟩,
      ⟨-(v*r), by rw [hv]; ring⟩, ⟨v,hv⟩,
      ⟨-(u*k)-r*w, ?_⟩, ⟨w,hw⟩⟩
    calc
      r*s-c = -(r*r-e*r+c)-r*(e-r-s) := by ring
      _ = t*(-(u*k)-r*w) := by rw [hk,hu,hw]; ring

end TenthDiscriminant.Phase421
