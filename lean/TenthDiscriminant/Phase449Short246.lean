import TenthDiscriminant.Phase443TangentBudget

/-! Phase449: smaller-domain short-sector witnesses. Reuse the checked
affine tangent lemma and all unchanged radial/long-sector objects.
Only the size debt and rational floors are different. -/
namespace TenthDiscriminant.Phase449Short
open Phase435 Phase436 Phase443
open scoped BigOperators Classical
set_option autoImplicit false
noncomputable section

def shortData246 (i : Nat) : Nat × Nat × Nat :=
  match i with
  | 11 => (30771658666,6,61355852246)
  | 12 => (117783035656,24,232653239324)
  | 13 => (197825743329,41,387428218974)
  | 14 => (271933715483,59,527381460100)
  | 15 => (340926586970,76,655458295502)
  | 16 => (405465108108,94,771574512615)
  | 17 => (466089729922,113,877555952164)
  | 18 => (523248143753,131,975531317332)
  | 19 => (577315364981,150,1064508243877)
  | 20 => (628608659210,169,1146371407452)
  | 21 => (677398822890,188,1220465137749)
  | 22 => (723918838214,208,1289766011551)
  | 23 => (768370600785,228,1352208820515)
  | 24 => (810930215204,248,1409639389889)
  | 25 => (851752209724,268,1462472689464)
  | 26 => (890972922878,289,1508936902023)
  | 27 => (928713250861,309,1551358881941)
  | 28 => (965080895031,330,1590360080168)
  | 29 => (1000172214843,352,1625020177577)
  | 30 => (1034073766518,373,1656887551393)
  | 31 => (1066863589341,394,1683251588035)
  | 32 => (1098612287656,416,1708314035486)
  | 33 => (1129383946322,438,1729310765738)
  | 34 => (1159236909471,460,1746528723355)
  | 35 => (1188224446341,482,1760229618606)
  | 36 => (1216395323302,505,1772858404669)
  | 37 => (1243794297476,527,1780997928523)
  | 38 => (1270462544529,550,1788109553266)
  | 39 => (1296438030877,573,1792190442648)
  | 40 => (1321755838759,596,1793427639899)
  | 41 => (1346448451168,619,1791993602347)
  | 42 => (1370546002438,643,1788583784017)
  | 43 => (1394076499538,666,1783671365839)
  | 44 => (1417066017763,690,1775816188245)
  | 45 => (1439538873615,713,1765812410442)
  | 46 => (1461517780334,737,1754373229786)
  | 47 => (1483023985555,761,1740781806611)
  | 48 => (1504077394752,785,1725151869635)
  | 49 => (1524696681955,810,1707880159370)
  | 50 => (1544899389273,834,1689115282736)
  | 51 => (1564702016569,858,1667850352230)
  | 52 => (1584120102426,883,1645599651663)
  | 53 => (1603168297397,908,1621533050465)
  | 54 => (1621860430409,932,1595318223522)
  | 55 => (1640209569077,957,1567990865121)
  | 56 => (1658228074580,982,1539087012446)
  | 57 => (1675927651679,1007,1508678173896)
  | 58 => (1693319394391,1024,1476970078737)
  | 59 => (1710413827750,1024,1445925785470)
  | 60 => (1727220946067,1024,1416106640941)
  | 61 => (1743750248018,1024,1387443494754)
  | 62 => (1760010768890,1024,1359872203668)
  | 63 => (1776011110236,1024,1333333192999)
  | 64 => (1791759467204,1024,1307771062798)
  | 65 => (1807263653740,1024,1283134233644)
  | 66 => (1822531125870,1024,1259374627492)
  | 67 => (1837569003234,1024,1236447379650)
  | 68 => (1852384089019,1024,1214310578412)
  | 69 => (1866982888439,1024,1192925029339)
  | 70 => (1881371625889,1024,1172254041526)
  | 71 => (1895556260879,1024,1152263233511)
  | 72 => (1909542502850,1024,1132920356790)
  | 73 => (1923335824976,1024,1114195135092)
  | 74 => (1936941477024,1024,1096059117834)
  | _ => (0,0,0)

def shortShift246 (i : Nat) : Nat := if i < 22 then 0 else if i < 43 then 1 else 2
def shortLogRat246 (i : Nat) : Rat := ((shortData246 i).1 : Rat)/1000000000000
def shortTRat246 (i : Nat) : Rat := ((shortData246 i).2.1 : Rat)/1024
def shortVRat246 (i : Nat) : Rat := ((i : Rat)+1)/64
def shortMRat246 (i : Nat) : Rat := ((shortData246 i).2.2 : Rat)/1000000000000
def shortBaseRat246 (i : Nat) : Rat :=
  let L := shortLogRat246 i
  let v := shortVRat246 i
  let t := shortTRat246 i
  2*L-t^2/v-2*t^3/(3*v^2)-(1/36000000)*(2*L+1/v+1/(2*v^2))
def shortSlopeRat246 (i : Nat) : Rat :=
  let L := shortLogRat246 i
  let v := shortVRat246 i
  let t := shortTRat246 i
  (-2 : Rat)*L+2*t/v+t^2/v^2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem finite_short_table246 : ∀ a : Fin 64,
    let i := a.val+11
    checkPositiveLogBounds 8 (6*(i : Rat)/64) (shortShift246 i) (shortLogRat246 i) 3 = true ∧
    shortMRat246 i ≤ shortBaseRat246 i ∧
    shortMRat246 i ≤ shortBaseRat246 i+shortSlopeRat246 i := by
  intro a
  fin_cases a <;> first
    | decide +kernel
    | norm_num [shortData246,shortShift246,shortLogRat246,shortTRat246,shortVRat246,
        shortMRat246,shortBaseRat246,shortSlopeRat246,checkPositiveLogBounds,
        binaryLogLowerRat,binaryLogUpperRat,oddLogPrefixRat,
        oddLogRemainderRat,Finset.sum_range_succ]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
theorem finite_short_sum246 :
    (∑ i ∈ Finset.Ico 11 75,(shortData246 i).2.2) = 89172696063109 := by
  decide +kernel

theorem short_table_real246 (i : Nat) (hi : 11 ≤ i) (hi' : i < 75) :
    (shortLogRat246 i : Real) ≤ Real.log (6*(i : Real)/64) ∧
    (shortMRat246 i : Real) ≤ tangentBase (shortLogRat246 i) (shortVRat246 i)
      (shortTRat246 i) (1/36000000) ∧
    (shortMRat246 i : Real) ≤ tangentBase (shortLogRat246 i) (shortVRat246 i)
      (shortTRat246 i) (1/36000000)+tangentSlope (shortLogRat246 i) (shortVRat246 i) (shortTRat246 i) := by
  have h := finite_short_table246 (⟨i-11,by omega⟩ : Fin 64)
  change checkPositiveLogBounds 8 (6*((i-11+11 : Nat) : Rat)/64)
    (shortShift246 (i-11+11)) (shortLogRat246 (i-11+11)) 3 = true ∧
    shortMRat246 (i-11+11) ≤ shortBaseRat246 (i-11+11) ∧
    shortMRat246 (i-11+11) ≤ shortBaseRat246 (i-11+11)+shortSlopeRat246 (i-11+11) at h
  rw [Nat.sub_add_cancel hi] at h
  obtain ⟨hlog,h0,h1⟩ := h
  have hl := (checkPositiveLogBounds_sound 8 (6*(i : Rat)/64)
    (shortShift246 i) (shortLogRat246 i) 3 hlog).1
  have h0R : (shortMRat246 i : Real) ≤ (shortBaseRat246 i : Real) := by exact_mod_cast h0
  have h1R : (shortMRat246 i : Real) ≤ ((shortBaseRat246 i+shortSlopeRat246 i : Rat) : Real) := by
    exact_mod_cast h1
  constructor
  · push_cast at hl
    exact hl
  · constructor
    · unfold shortBaseRat246 at h0R
      push_cast at h0R
      simpa only [tangentBase] using h0R
    · unfold shortBaseRat246 shortSlopeRat246 at h1R
      push_cast at h1R
      simpa only [tangentBase,tangentSlope] using h1R

/-- Transport the normalized tangent lower to actual integer rows and
ordinary derivative depths, including the zero-depth case. -/
theorem short_row_loss246 (rho S r j i : Nat) (hS : 36000000 ≤ S)
    (hrho : 0 < rho) (hrhoS : 6*rho ≤ S)
    (hi : 11 ≤ i) (hi' : i < 75)
    (hlo : i*S ≤ 64*r) (hhi : 64*r < (i+1)*S)
    (hj : j ≤ r) (hjS : j < S) :
    (S : Real)*(shortMRat246 i : Real) ≤
      2*((S : Real)-1-j)*Real.log ((r : Real)/rho) +
      (j : Real)*((j : Real)-1)/(r : Real) +
      (j : Real)*((j : Real)-1)*(2*(j : Real)-1)/(6*(r : Real)^2) := by
  have hSn : 0 < S := by omega
  have hs : (0 : Real) < S := by exact_mod_cast hSn
  have hs0 : (36000000 : Real) ≤ S := by exact_mod_cast hS
  have hrrho := Phase442.short_band_guard rho S r i hSn hrhoS hi hlo
  have hrn : 0 < r := by omega
  have hr : (0 : Real) < r := by exact_mod_cast hrn
  have hp : (0 : Real) < rho := by exact_mod_cast hrho
  let x : Real := (j : Real)/S
  let u : Real := (r : Real)/S
  let a : Real := 1/(S : Real)
  let v : Real := (shortVRat246 i : Real)
  let L : Real := (shortLogRat246 i : Real)
  let t : Real := (shortTRat246 i : Real)
  let e : Real := 1/36000000
  let ell : Real := Real.log ((r : Real)/rho)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hx1 : x ≤ 1 := by
    dsimp [x]
    apply (div_le_one hs).2
    exact_mod_cast hjS.le
  have hu : 0 < u := by dsimp [u]; positivity
  have hv : v = ((i : Real)+1)/64 := by dsimp [v,shortVRat246]; push_cast <;> rfl
  have huv : u ≤ v := by
    rw [hv]
    dsimp [u]
    apply (div_le_div_iff₀ hs (by norm_num : (0 : Real)<64)).2
    have h := (show (64 : Real)*(r : Real) < ((i : Real)+1)*S by exact_mod_cast hhi)
    linarith only [h]
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hae : a ≤ e := by
    dsimp [a,e]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs0
  have hjSreal : (j : Real)+1 ≤ S := by exact_mod_cast (show j+1 ≤ S by omega)
  have hrem : 0 ≤ 1-x-a := by
    have he : 1-x-a = ((S : Real)-j-1)/(S : Real) := by
      dsimp [x,a]
      field_simp [hs.ne'] <;> ring
    rw [he]
    exact div_nonneg (by linarith) hs.le
  have hn : 0 ≤ x*(x-a) ∧ 0 ≤ x*(x-a)*(2*x-a) := by
    by_cases hz : j = 0
    · simp [x,hz]
    · have hax : a ≤ x := by
        dsimp [a,x]
        exact div_le_div_of_nonneg_right (by exact_mod_cast (show 1 ≤ j by omega)) hs.le
      exact ⟨mul_nonneg hx (by linarith),mul_nonneg (mul_nonneg hx (by linarith)) (by linarith)⟩
  have hL : 0 ≤ L := by
    dsimp [L,shortLogRat246]
    push_cast
    positivity
  have ht : 0 ≤ t := by
    dsimp [t,shortTRat246]
    push_cast
    positivity
  obtain ⟨hlog,h0,h1⟩ := short_table_real246 i hi hi'
  have hratio : (6*(i : Real)/64) ≤ (r : Real)/rho := by
    have hSratio : (6 : Real)*rho ≤ S := by exact_mod_cast hrhoS
    have hrow : (i : Real)*S ≤ 64*(r : Real) := by exact_mod_cast hlo
    have hm := mul_le_mul_of_nonneg_left hSratio (show (0 : Real) ≤ i by positivity)
    apply (div_le_div_iff₀ (by norm_num : (0 : Real)<64) hp).2
    nlinarith only [hm,hrow]
  have hiR : (0 : Real) < i := by exact_mod_cast (show 0 < i by omega)
  have hLell : L ≤ ell := hlog.trans
    (Real.log_le_log (by positivity) hratio)
  have h := affine_tangent_loss x u v a e L ell t (shortMRat246 i : Real)
    hx hx1 hu huv ha hae hrem hn.1 hn.2 hL hLell ht h0 h1
  calc
    _ ≤ (S : Real)*(2*(1-x-a)*ell+x*(x-a)/u+x*(x-a)*(2*x-a)/(6*u^2)) :=
      mul_le_mul_of_nonneg_left h hs.le
    _ = _ := by
      dsimp [x,u,a,ell]
      field_simp [hs.ne',hr.ne'] <;> ring

/-- The actual derivative ratio satisfies the short-band loss; the
high derivatives j>r are zero, not inputs to a logarithm. -/
theorem short_row_log246 (rho S r j i : Nat) (hS : 36000000 ≤ S)
    (hrho : 0 < rho) (hrhoS : 6*rho ≤ S)
    (hi : 11 ≤ i) (hi' : i < 75)
    (hlo : i*S ≤ 64*r) (hhi : 64*r < (i+1)*S)
    (hj : j ≤ r) (hjS : j < S) :
    2*Real.log ((r.descFactorial j : Real)/(rho : Real)^j) ≤
      2*((S : Real)-1)*Real.log ((r : Real)/rho)-(S : Real)*(shortMRat246 i : Real) := by
  have hrrho := Phase442.short_band_guard rho S r i (by omega) hrhoS hi hlo
  have hl := Phase442.short_factorial_log rho r (S-1) j hrho hrrho hj (by omega)
  rw [Nat.cast_sub (show 1≤S by omega),Nat.cast_one] at hl
  have h := short_row_loss246 rho S r j i hS hrho hrhoS hi hi' hlo hhi hj hjS
  linarith only [hl,h]

def shortLoss246 (S r : Nat) : Real :=
  if 11 ≤ rowIndex S r ∧ rowIndex S r < 75 then
    ((shortData246 (rowIndex S r)).2.2 : Real)/1000000000000 else 0

theorem shortLoss_nonneg246 (S r : Nat) : 0 ≤ shortLoss246 S r := by
  unfold shortLoss246
  split_ifs <;> positivity

theorem short_sum_lower246 (R S : Nat) (hS : 0 < S) (hR : 25*S ≤ R) :
    ((S/64 : Nat) : Real)*(89172696063109/1000000000000 : Real) ≤
      ∑ r ∈ Finset.range R,shortLoss246 S r := by
  have hs := block_sum_lower 64 S R 11 75 (by decide) hS (by decide) hR
    (shortLoss246 S) (fun i => ((shortData246 i).2.2 : Real)/1000000000000)
    (fun r _ => shortLoss_nonneg246 S r) (by
      intro i hi k hk
      obtain ⟨hil,hih⟩ := Finset.mem_Ico.mp hi
      have he := block_band 64 S i k (by decide) hS (Finset.mem_range.mp hk)
      unfold shortLoss246 rowIndex
      rw [he,if_pos ⟨hil,hih⟩])
  rw [← Finset.sum_div,← Nat.cast_sum,finite_short_sum246] at hs
  exact hs

end
end TenthDiscriminant.Phase449Short

#print axioms TenthDiscriminant.Phase449Short.short_row_log246
#print axioms TenthDiscriminant.Phase449Short.short_sum_lower246
#audit_namespace TenthDiscriminant.Phase449Short
