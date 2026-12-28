import TenthDiscriminant.Phase498Bridge

namespace TenthDiscriminant.Phase514
open Finset
noncomputable section
set_option maxHeartbeats 3000000

/-- A row of degree s uses (2k+2)s binary choices. We keep the subsets
of size s, so the number of retained coordinates is a binomial coefficient. -/
def dim (k s : ℕ) := (2*k+2)*s
def layer (k s : ℕ) := (range (dim k s)).powersetCard s
def left (a b : ℝ) (U : Finset ℕ) (i : ℕ) := if i ∈ U then a else b
def right (a b : ℝ) (U : Finset ℕ) (i : ℕ) := if i ∈ U then -b else a
def entry (D U V : Finset ℕ) (a b : ℝ) :=
  (∏ i ∈ V, left a b U i) * ∏ i ∈ D \ V, right a b U i

/-- Sum over every output subset. Distinct inputs differ at some coordinate,
where the two contributions cancel. Equal inputs give a² + b² at each step. -/
theorem orthogonal (D U W : Finset ℕ) (hU : U ⊆ D) (hW : W ⊆ D)
    (a b : ℝ) :
    ∑ V ∈ D.powerset, entry D U V a b * entry D W V a b =
      if U = W then (a^2+b^2)^D.card else 0 := by
  let f := fun i => left a b U i * left a b W i
  let g := fun i => right a b U i * right a b W i
  have he : (∑ V ∈ D.powerset, entry D U V a b * entry D W V a b) =
      ∏ i ∈ D, (f i + g i) := by
    rw [prod_add]
    apply sum_congr rfl
    intro V _
    simp only [entry,f,g,prod_mul_distrib]
    ring
  rw [he]
  split
  · rename_i h
    subst W
    have hh (i : ℕ) : f i + g i = a^2+b^2 := by
      unfold f g left right
      split <;> ring
    simp only [hh,prod_const]
  · rename_i h
    have hn : ∃ i ∈ D, f i + g i = 0 := by
      by_contra! hh
      apply h
      ext i
      constructor
      · intro hi
        by_contra hj
        apply hh i (hU hi)
        simp only [f,g,left,right,if_pos hi,if_neg hj]
        ring
      · intro hi
        by_contra hj
        apply hh i (hW hi)
        simp only [f,g,left,right,if_pos hi,if_neg hj]
        ring
    obtain ⟨i,hi,hz⟩ := hn
    exact prod_eq_zero hi hz

/-- Add the selected columns first. Orthogonality controls the squared norm
of the sum. Keeping only the selected output coordinates can only reduce it. -/
theorem compress (D : Finset ℕ) (P : Finset (Finset ℕ)) (hp : P ⊆ D.powerset)
    (a b L : ℝ) (hl : 0 < L) (he : (a^2+b^2)^D.card = L^2) :
    |∑ V ∈ P, ∑ U ∈ P, entry D U V a b| ≤ P.card*L := by
  let F := fun V => ∑ U ∈ P, entry D U V a b
  have hs : (∑ V ∈ D.powerset, F V ^ 2) = (P.card:ℝ)*L^2 := by
    simp only [F,sq,sum_mul,mul_sum]
    rw [sum_comm]
    have aux (U : Finset ℕ) (hu : U ∈ P) :
        (∑ V ∈ D.powerset, ∑ W ∈ P, entry D W V a b * entry D U V a b) = L^2 := by
      rw [sum_comm]
      rw [sum_eq_single U]
      · rw [orthogonal D U U (mem_powerset.mp (hp hu)) (mem_powerset.mp (hp hu)),if_pos rfl,he]
      · intro W hw hn
        rw [orthogonal D W U (mem_powerset.mp (hp hw)) (mem_powerset.mp (hp hu)), if_neg hn]
      · exact fun hn => False.elim (hn hu)
    refine (sum_congr rfl aux).trans ?_
    simp [sq]
  have hcap : (∑ V ∈ P, F V ^ 2) ≤ (P.card:ℝ)*L^2 :=
    (sum_le_sum_of_subset_of_nonneg hp (fun i _ _ => sq_nonneg (F i))).trans_eq hs
  have h1 := sum_nonneg (s := P) (fun i _ => sq_nonneg (F i - L))
  have h2 := sum_nonneg (s := P) (fun i _ => sq_nonneg (F i + L))
  simp only [sub_sq,add_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,
    sum_const,nsmul_eq_mul] at h1 h2
  change |∑ V ∈ P, F V| ≤ _
  apply abs_le.mpr
  constructor
  · by_contra! hbad
    linarith only [mul_lt_mul_of_pos_left hbad hl,hcap,h2]
  · by_contra! hbad
    linarith only [mul_lt_mul_of_pos_left hbad hl,hcap,h1]

theorem split_prod (A U : Finset ℕ) (a b : ℝ) :
    (∏ i ∈ A, if i ∈ U then a else b) =
    a^(A ∩ U).card * b^(A \ U).card := by

  have h1 : (∏ i ∈ A ∩ U, if i ∈ U then a else b) = ∏ _i ∈ A ∩ U, a :=
    prod_congr rfl (fun i hi => if_pos (mem_inter.mp hi).2)
  have h2 : (∏ i ∈ A \ U, if i ∈ U then a else b) = ∏ _i ∈ A \ U, b :=
    prod_congr rfl (fun i hi => if_neg (mem_sdiff.mp hi).2)
  have hd : Disjoint (A ∩ U) (A \ U) := disjoint_left.mpr
    (fun _ hi hj => (mem_sdiff.mp hj).2 (mem_inter.mp hi).2)
  have he : A ∩ U ∪ (A \ U) = A := by ext i; simp; tauto
  conv_lhs => rw [← he,prod_union hd]
  rw [h1,h2,prod_const,prod_const]

/-- If two s-subsets differ by j replacements, j factors change from x
to x − v. All terms still have leading coefficient one. -/
def piece (s j : ℕ) (v x : ℝ) := x^(s-j)*(x-v)^j

theorem entry_formula (k s : ℕ) (U V : Finset ℕ) (hu : U ∈ layer k s) (hv : V ∈ layer k s)
    (a b v x : ℝ) (ha : a^2 = x) (hb : b^2 = v-x) :
    entry (range (dim k s)) U V a b =
      x^(k*s)*piece s (V \ U).card v x := by
  let D := range (dim k s)
  obtain ⟨hU,huc⟩ := mem_powersetCard.mp hu
  obtain ⟨hV,hvc⟩ := mem_powersetCard.mp hv
  have hD : D.card = 2*(k*s)+2*s := by unfold D dim; rw [card_range]; ring
  have h1 := card_sdiff_add_card_inter V U
  have h2 : ((D \ V) ∩ U).card = (V \ U).card := by
    have hs : ((D \ V) ∩ U) = U \ V := by
      ext i
      simp only [mem_sdiff,mem_inter]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hU h.1,h.2⟩,h.1⟩⟩
    rw [hs]
    have h3 := card_sdiff_add_card_inter U V
    rw [inter_comm U V] at h3
    omega
  have h3 := card_sdiff_add_card_inter (D \ V) U
  have h4 : (D \ V).card = D.card - V.card := by
    have hh := card_sdiff_add_card_inter D V
    rw [inter_eq_right.mpr hV] at hh
    omega
  change entry D U V a b = _
  unfold entry left right piece
  rw [split_prod,split_prod,h2]
  have he : (V ∩ U).card + ((D \ V) \ U).card = 2*(k*s)+2*(s-(V \ U).card) := by omega
  have he' : b*(-b) = x-v := by linarith
  rw [← he',← ha, mul_pow]
  calc
    _ = a^((V ∩ U).card + ((D \ V) \ U).card) * (b^(V \ U).card * (-b)^(V \ U).card) := by rw [pow_add]; ring
    _ = _ := by rw [he,pow_add,pow_mul,pow_mul]; ring

def average (k s : ℕ) (f : ℕ → ℝ) :=
  (∑ V ∈ layer k s, ∑ U ∈ layer k s, f (V \ U).card) / ((layer k s).card:ℝ)^2

theorem layer_card (k s : ℕ) : (layer k s).card = (dim k s).choose s := by
  simp [layer]
theorem layer_pos (k s : ℕ) : 0 < ((layer k s).card:ℝ) := by
  rw [layer_card]
  exact_mod_cast Nat.choose_pos (show s ≤ dim k s by unfold dim; nlinarith)

/-- Set a² = x and b² = v − x. After averaging, one factor of the
layer size survives in the denominator. This is the gain used by the jets. -/
theorem rotation (k s : ℕ) (v x : ℝ) (hv : 0 < v) (hx : 0 ≤ x) (h : x ≤ v) :
    x^(k*s)*|average k s (fun j => piece s j v x)| ≤ v^((k+1)*s)/((layer k s).card:ℝ) := by
  have hp := layer_pos k s
  have hs : layer k s ⊆ (range (dim k s)).powerset :=
    fun _ hi => mem_powerset.mpr (mem_powersetCard.mp hi).1
  have ha := Real.sq_sqrt hx
  have hb := Real.sq_sqrt (sub_nonneg.mpr h)
  have he : (Real.sqrt x ^2 + Real.sqrt (v-x)^2)^(range (dim k s)).card =
      (v^((k+1)*s))^2 := by
    rw [ha,hb,show x+(v-x)=v by ring,card_range,← pow_mul]
    unfold dim
    congr 1
    ring
  have hc := compress _ _ hs _ _ _ (pow_pos hv ((k+1)*s)) he
  have eq : (∑ V ∈ layer k s, ∑ U ∈ layer k s,
      entry (range (dim k s)) U V (Real.sqrt x) (Real.sqrt (v-x))) =
      x^(k*s)*(∑ V ∈ layer k s, ∑ U ∈ layer k s, piece s (V \ U).card v x) := by
    simp only [mul_sum]
    apply sum_congr rfl
    intro V hV
    apply sum_congr rfl
    intro U hU
    exact entry_formula k s U V hU hV _ _ _ _ ha hb
  rw [eq,abs_mul,abs_of_nonneg (pow_nonneg hx _)] at hc
  unfold average
  rw [abs_div,abs_of_pos (pow_pos hp 2),← mul_div_assoc]
  calc
    _ ≤ _ := div_le_div_of_nonneg_right hc (sq_nonneg _)
    _ = _ := by field_simp <;> ring

end
end TenthDiscriminant.Phase514
