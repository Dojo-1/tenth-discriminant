import TenthDiscriminant.Phase442LocalTransport
import TenthDiscriminant.Phase436DiscreteBudget

/-! Phase443: replace a derivative-band minimum with an affine tangent
certificate. Every estimate is on the checked Phase442 original row.
The radial and short-sector sums are finite certificates, not a new
actual-field bound. -/
namespace TenthDiscriminant.Phase443
open Phase435 Phase436
open scoped BigOperators Classical
set_option autoImplicit false
noncomputable section

def tangentBase (L v t e : Real) : Real :=
  2*L-t^2/v-2*t^3/(3*v^2)-e*(2*L+1/v+1/(2*v^2))

def tangentSlope (L v t : Real) : Real :=
  -2*L+2*t/v+t^2/v^2

/-- Uniform loss for every normalized derivative x, including x=0.
The actual factorial numerators are nonnegative on integer depths.
No optimization or derivative-grid assumption is used in this lemma. -/
theorem affine_tangent_loss (x u v a e L ell t m : Real)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hu : 0 < u) (huv : u ≤ v)
    (ha : 0 ≤ a) (hae : a ≤ e)
    (hrem : 0 ≤ 1-x-a)
    (hn2 : 0 ≤ x*(x-a)) (hn3 : 0 ≤ x*(x-a)*(2*x-a))
    (hL : 0 ≤ L) (hLell : L ≤ ell) (ht : 0 ≤ t)
    (hm0 : m ≤ tangentBase L v t e)
    (hm1 : m ≤ tangentBase L v t e+tangentSlope L v t) :
    m ≤ 2*(1-x-a)*ell+x*(x-a)/u+x*(x-a)*(2*x-a)/(6*u^2) := by
  have hv : 0 < v := hu.trans_le huv
  have hxa : x*a ≤ e := by
    have hh := mul_le_mul_of_nonneg_right hx1 ha
    rw [one_mul] at hh
    exact hh.trans hae
  have hax2 : a*x^2 ≤ e := by
    have hs : x^2 ≤ 1 := by
      simpa using pow_le_pow_left₀ hx hx1 2
    have hh := mul_le_mul_of_nonneg_left hs ha
    rw [mul_one] at hh
    exact hh.trans hae
  have hfirst : 2*(1-x-e)*L ≤ 2*(1-x-a)*ell := by
    calc
      _ ≤ 2*(1-x-a)*L := mul_le_mul_of_nonneg_right (by linarith) hL
      _ ≤ _ := mul_le_mul_of_nonneg_left hLell (by linarith)
  have hquad : (x^2-e)/v ≤ x*(x-a)/u := by
    calc
      _ ≤ x*(x-a)/v := div_le_div_of_nonneg_right (by nlinarith only [hxa]) hv.le
      _ ≤ _ := div_le_div_of_nonneg_left hn2 hu huv
  have hcube : (2*x^3-3*e)/(6*v^2) ≤ x*(x-a)*(2*x-a)/(6*u^2) := by
    have hn : 2*x^3-3*e ≤ x*(x-a)*(2*x-a) := by
      nlinarith only [hax2,mul_nonneg hx (sq_nonneg a)]
    calc
      _ ≤ x*(x-a)*(2*x-a)/(6*v^2) :=
        div_le_div_of_nonneg_right hn (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left hn3 (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le huv 2) (by norm_num))
  have hsquare : 2*t*x-t^2 ≤ x^2 := by nlinarith only [sq_nonneg (x-t)]
  have hcubic : 3*t^2*x-2*t^3 ≤ x^3 := by
    nlinarith only [mul_nonneg (sq_nonneg (x-t)) (show 0 ≤ x+2*t by linarith)]
  have hq : (2*t*x-t^2-e)/v ≤ x*(x-a)/u :=
    (div_le_div_of_nonneg_right (sub_le_sub_right hsquare e) hv.le).trans hquad
  have hc : (2*(3*t^2*x-2*t^3)-3*e)/(6*v^2) ≤
      x*(x-a)*(2*x-a)/(6*u^2) := by
    have hh : 2*(3*t^2*x-2*t^3)-3*e ≤ 2*x^3-3*e := by linarith only [hcubic]
    exact (div_le_div_of_nonneg_right hh (by positivity : 0 ≤ 6*v^2)).trans hcube
  have hmin : m ≤ tangentBase L v t e+tangentSlope L v t*x := by
    calc
      m = (1-x)*m+x*m := by ring
      _ ≤ (1-x)*tangentBase L v t e+x*(tangentBase L v t e+tangentSlope L v t) :=
        add_le_add (mul_le_mul_of_nonneg_left hm0 (by linarith))
          (mul_le_mul_of_nonneg_left hm1 hx)
      _ = _ := by ring
  calc
    _ ≤ tangentBase L v t e+tangentSlope L v t*x := hmin
    _ = 2*(1-x-e)*L+(2*t*x-t^2-e)/v+
        (2*(3*t^2*x-2*t^3)-3*e)/(6*v^2) := by
      unfold tangentBase tangentSlope
      field_simp [hv.ne'] <;> ring
    _ ≤ _ := add_le_add (add_le_add hfirst hq) hc

/-! The table stores only rational witnesses, not a real-valued oracle.
Its log and endpoint inequalities are checked by the kernel on Fin 64. -/
def shortData (i : Nat) : Nat × Nat × Nat :=
  match i with
  | 11 => (30771658666,6,61355894163)
  | 12 => (117783035656,24,232653276241)
  | 13 => (197825743329,41,387428251915)
  | 14 => (271933715483,59,527381489828)
  | 15 => (340926586970,76,655458322600)
  | 16 => (405465108108,94,771574537534)
  | 17 => (466089729922,113,877555975259)
  | 18 => (523248143753,131,975531338887)
  | 19 => (577315364981,150,1064508264122)
  | 20 => (628608659210,169,1146371426574)
  | 21 => (677398822890,188,1220465155902)
  | 22 => (723918838214,208,1289766028863)
  | 23 => (768370600785,228,1352208837094)
  | 24 => (810930215204,248,1409639405826)
  | 25 => (851752209724,268,1462472704837)
  | 26 => (890972922878,289,1508936916898)
  | 27 => (928713250861,309,1551358896375)
  | 28 => (965080895031,330,1590360094211)
  | 29 => (1000172214843,352,1625020191272)
  | 30 => (1034073766518,373,1656887564777)
  | 31 => (1066863589341,394,1683251601141)
  | 32 => (1098612287656,416,1708314048344)
  | 33 => (1129383946322,438,1729310778372)
  | 34 => (1159236909471,460,1746528735789)
  | 35 => (1188224446341,482,1760229630859)
  | 36 => (1216395323302,505,1772858416760)
  | 37 => (1243794297476,527,1780997940467)
  | 38 => (1270462544529,550,1788109565079)
  | 39 => (1296438030877,573,1792190454343)
  | 40 => (1321755838759,596,1793427651486)
  | 41 => (1346448451168,619,1791993613837)
  | 42 => (1370546002438,643,1788583795421)
  | 43 => (1394076499538,666,1783671377165)
  | 44 => (1417066017763,690,1775816199501)
  | 45 => (1439538873615,713,1765812421634)
  | 46 => (1461517780334,737,1754373240922)
  | 47 => (1483023985555,761,1740781817697)
  | 48 => (1504077394752,785,1725151880676)
  | 49 => (1524696681955,810,1707880170371)
  | 50 => (1544899389273,834,1689115293702)
  | 51 => (1564702016569,858,1667850363165)
  | 52 => (1584120102426,883,1645599662571)
  | 53 => (1603168297397,908,1621533061350)
  | 54 => (1621860430409,932,1595318234386)
  | 55 => (1640209569077,957,1567990875968)
  | 56 => (1658228074580,982,1539087023278)
  | 57 => (1675927651679,1007,1508678184717)
  | 58 => (1693319394391,1024,1476970089549)
  | 59 => (1710413827750,1024,1445925796275)
  | 60 => (1727220946067,1024,1416106651741)
  | 61 => (1743750248018,1024,1387443505550)
  | 62 => (1760010768890,1024,1359872214463)
  | 63 => (1776011110236,1024,1333333203794)
  | 64 => (1791759467204,1024,1307771073595)
  | 65 => (1807263653740,1024,1283134244443)
  | 66 => (1822531125870,1024,1259374638297)
  | 67 => (1837569003234,1024,1236447390460)
  | 68 => (1852384089019,1024,1214310589229)
  | 69 => (1866982888439,1024,1192925040165)
  | 70 => (1881371625889,1024,1172254052360)
  | 71 => (1895556260879,1024,1152263244355)
  | 72 => (1909542502850,1024,1132920367645)
  | 73 => (1923335824976,1024,1114195145959)
  | 74 => (1936941477024,1024,1096059128712)
  | _ => (0,0,0)

def shortShift (i : Nat) : Nat := if i < 22 then 0 else if i < 43 then 1 else 2
def shortLogRat (i : Nat) : Rat := ((shortData i).1 : Rat)/1000000000000
def shortTRat (i : Nat) : Rat := ((shortData i).2.1 : Rat)/1024
def shortVRat (i : Nat) : Rat := ((i : Rat)+1)/64
def shortMRat (i : Nat) : Rat := ((shortData i).2.2 : Rat)/1000000000000
def shortBaseRat (i : Nat) : Rat :=
  let L := shortLogRat i
  let v := shortVRat i
  let t := shortTRat i
  2*L-t^2/v-2*t^3/(3*v^2)-(1/39000000)*(2*L+1/v+1/(2*v^2))
def shortSlopeRat (i : Nat) : Rat :=
  let L := shortLogRat i
  let v := shortVRat i
  let t := shortTRat i
  (-2 : Rat)*L+2*t/v+t^2/v^2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem finite_short_table : ∀ a : Fin 64,
    let i := a.val+11
    checkPositiveLogBounds 8 (6*(i : Rat)/64) (shortShift i) (shortLogRat i) 3 = true ∧
    shortMRat i ≤ shortBaseRat i ∧
    shortMRat i ≤ shortBaseRat i+shortSlopeRat i := by
  intro a
  fin_cases a <;> first
    | decide +kernel
    | norm_num [shortData,shortShift,shortLogRat,shortTRat,shortVRat,
        shortMRat,shortBaseRat,shortSlopeRat,checkPositiveLogBounds,
        binaryLogLowerRat,binaryLogUpperRat,oddLogPrefixRat,
        oddLogRemainderRat,Finset.sum_range_succ]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
theorem finite_short_sum :
    (∑ i ∈ Finset.Ico 11 75,(shortData i).2.2) = 89172696988771 := by
  decide +kernel

theorem short_table_real (i : Nat) (hi : 11 ≤ i) (hi' : i < 75) :
    (shortLogRat i : Real) ≤ Real.log (6*(i : Real)/64) ∧
    (shortMRat i : Real) ≤ tangentBase (shortLogRat i) (shortVRat i)
      (shortTRat i) (1/39000000) ∧
    (shortMRat i : Real) ≤ tangentBase (shortLogRat i) (shortVRat i)
      (shortTRat i) (1/39000000)+tangentSlope (shortLogRat i) (shortVRat i) (shortTRat i) := by
  have h := finite_short_table (⟨i-11,by omega⟩ : Fin 64)
  change checkPositiveLogBounds 8 (6*((i-11+11 : Nat) : Rat)/64)
    (shortShift (i-11+11)) (shortLogRat (i-11+11)) 3 = true ∧
    shortMRat (i-11+11) ≤ shortBaseRat (i-11+11) ∧
    shortMRat (i-11+11) ≤ shortBaseRat (i-11+11)+shortSlopeRat (i-11+11) at h
  rw [Nat.sub_add_cancel hi] at h
  obtain ⟨hlog,h0,h1⟩ := h
  have hl := (checkPositiveLogBounds_sound 8 (6*(i : Rat)/64)
    (shortShift i) (shortLogRat i) 3 hlog).1
  have h0R : (shortMRat i : Real) ≤ (shortBaseRat i : Real) := by exact_mod_cast h0
  have h1R : (shortMRat i : Real) ≤ ((shortBaseRat i+shortSlopeRat i : Rat) : Real) := by
    exact_mod_cast h1
  constructor
  · push_cast at hl
    exact hl
  · constructor
    · unfold shortBaseRat at h0R
      push_cast at h0R
      simpa only [tangentBase] using h0R
    · unfold shortBaseRat shortSlopeRat at h1R
      push_cast at h1R
      simpa only [tangentBase,tangentSlope] using h1R

/-- Transport the normalized tangent lower to actual integer rows and
ordinary derivative depths, including the zero-depth case. -/
theorem short_row_loss (rho S r j i : Nat) (hS : 39000000 ≤ S)
    (hrho : 0 < rho) (hrhoS : 6*rho ≤ S)
    (hi : 11 ≤ i) (hi' : i < 75)
    (hlo : i*S ≤ 64*r) (hhi : 64*r < (i+1)*S)
    (hj : j ≤ r) (hjS : j < S) :
    (S : Real)*(shortMRat i : Real) ≤
      2*((S : Real)-1-j)*Real.log ((r : Real)/rho) +
      (j : Real)*((j : Real)-1)/(r : Real) +
      (j : Real)*((j : Real)-1)*(2*(j : Real)-1)/(6*(r : Real)^2) := by
  have hSn : 0 < S := by omega
  have hs : (0 : Real) < S := by exact_mod_cast hSn
  have hs0 : (39000000 : Real) ≤ S := by exact_mod_cast hS
  have hrrho := Phase442.short_band_guard rho S r i hSn hrhoS hi hlo
  have hrn : 0 < r := by omega
  have hr : (0 : Real) < r := by exact_mod_cast hrn
  have hp : (0 : Real) < rho := by exact_mod_cast hrho
  let x : Real := (j : Real)/S
  let u : Real := (r : Real)/S
  let a : Real := 1/(S : Real)
  let v : Real := (shortVRat i : Real)
  let L : Real := (shortLogRat i : Real)
  let t : Real := (shortTRat i : Real)
  let e : Real := 1/39000000
  let ell : Real := Real.log ((r : Real)/rho)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hx1 : x ≤ 1 := by
    dsimp [x]
    apply (div_le_one hs).2
    exact_mod_cast hjS.le
  have hu : 0 < u := by dsimp [u]; positivity
  have hv : v = ((i : Real)+1)/64 := by dsimp [v,shortVRat]; push_cast <;> rfl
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
    dsimp [L,shortLogRat]
    push_cast
    positivity
  have ht : 0 ≤ t := by
    dsimp [t,shortTRat]
    push_cast
    positivity
  obtain ⟨hlog,h0,h1⟩ := short_table_real i hi hi'
  have hratio : (6*(i : Real)/64) ≤ (r : Real)/rho := by
    have hSratio : (6 : Real)*rho ≤ S := by exact_mod_cast hrhoS
    have hrow : (i : Real)*S ≤ 64*(r : Real) := by exact_mod_cast hlo
    have hm := mul_le_mul_of_nonneg_left hSratio (show (0 : Real) ≤ i by positivity)
    apply (div_le_div_iff₀ (by norm_num : (0 : Real)<64) hp).2
    nlinarith only [hm,hrow]
  have hiR : (0 : Real) < i := by exact_mod_cast (show 0 < i by omega)
  have hLell : L ≤ ell := hlog.trans
    (Real.log_le_log (by positivity) hratio)
  have h := affine_tangent_loss x u v a e L ell t (shortMRat i : Real)
    hx hx1 hu huv ha hae hrem hn.1 hn.2 hL hLell ht h0 h1
  calc
    _ ≤ (S : Real)*(2*(1-x-a)*ell+x*(x-a)/u+x*(x-a)*(2*x-a)/(6*u^2)) :=
      mul_le_mul_of_nonneg_left h hs.le
    _ = _ := by
      dsimp [x,u,a,ell]
      field_simp [hs.ne',hr.ne'] <;> ring

/-- The actual derivative ratio satisfies the short-band loss; the
high derivatives j>r are zero, not inputs to a logarithm. -/
theorem short_row_log (rho S r j i : Nat) (hS : 39000000 ≤ S)
    (hrho : 0 < rho) (hrhoS : 6*rho ≤ S)
    (hi : 11 ≤ i) (hi' : i < 75)
    (hlo : i*S ≤ 64*r) (hhi : 64*r < (i+1)*S)
    (hj : j ≤ r) (hjS : j < S) :
    2*Real.log ((r.descFactorial j : Real)/(rho : Real)^j) ≤
      2*((S : Real)-1)*Real.log ((r : Real)/rho)-(S : Real)*(shortMRat i : Real) := by
  have hrrho := Phase442.short_band_guard rho S r i (by omega) hrhoS hi hlo
  have hl := Phase442.short_factorial_log rho r (S-1) j hrho hrrho hj (by omega)
  rw [Nat.cast_sub (show 1≤S by omega),Nat.cast_one] at hl
  have h := short_row_loss rho S r j i hS hrho hrhoS hi hi' hlo hhi hj hjS
  linarith only [hl,h]

/-! Improved radial prefix, identical four-term odd-log certificate
as Phase435 but now on the checked Phase442 multiplier. -/
def radialNum (i : Nat) : Nat := 499999*(i-64)
def radialDen (i : Nat) : Nat := 1500001*i+499999*64
def radialPrefixN (i : Nat) : Nat :=
  2*(105*radialNum i*radialDen i^6+35*radialNum i^3*radialDen i^4+
    21*radialNum i^5*radialDen i^2+15*radialNum i^7)
def radialPrefixD (i : Nat) : Nat := 105*radialDen i^7
def radialFloor (i : Nat) : Nat := 1000000000000*radialPrefixN i/radialPrefixD i

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
theorem finite_radial_sum :
    (∑ i ∈ Finset.Ico 64 1600,radialFloor i) = 881789125992839 := by
  decide +kernel

theorem radial_prefix_lower (i : Nat) (hi : 64 ≤ i) :
    (radialFloor i : Real)/1000000000000 ≤ -Real.log (Phase442.radialBand i) := by
  let b := Phase442.radialBand i
  have hb : 0 < b := Phase442.radialBand_pos i
  have hb1 : b ≤ 1 := Phase442.radialBand_le_one i hi
  have hiR : (0 : Real) < i := by exact_mod_cast (show 0 < i by omega)
  have hd : 0 < radialDen i := by unfold radialDen; omega
  have hdR : (0 : Real) < radialDen i := by exact_mod_cast hd
  let z : Real := (1-b)/(1+b)
  have hz0 : 0 ≤ z := div_nonneg (by linarith) (by linarith)
  have hz1 : z < 1 := (div_lt_one (by linarith : 0 < 1+b)).2 (by linarith)
  have hz : z = (radialNum i : Real)/(radialDen i : Real) := by
    have hbp : 0 < 1+b := by linarith
    dsimp [z]
    apply (div_eq_div_iff hbp.ne' hdR.ne').2
    dsimp [b,Phase442.radialBand,radialNum,radialDen]
    rw [Nat.cast_mul, Nat.cast_sub hi]
    push_cast
    field_simp [hiR.ne'] <;> ring
  have hprefix : oddLogPrefix 4 z =
      (radialPrefixN i : Real)/(radialPrefixD i : Real) := by
    rw [hz]
    unfold radialPrefixN radialPrefixD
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
  exact (scaled_floor_le 1000000000000 (radialPrefixN i) (radialPrefixD i)
    (by decide) (by unfold radialPrefixD; positivity)).trans hodd

def rowIndex (S r : Nat) : Nat := 64*r/S

def radialBase (S r : Nat) : Real :=
  if 64 ≤ rowIndex S r ∧ rowIndex S r < 1600 then
    Phase442.radialBand (rowIndex S r) else 1

def radialLoss (S r : Nat) : Real := -Real.log (radialBase S r)
def shortLoss (S r : Nat) : Real :=
  if 11 ≤ rowIndex S r ∧ rowIndex S r < 75 then
    ((shortData (rowIndex S r)).2.2 : Real)/1000000000000 else 0

/-- Long-sector mask must be disjoint even if rho is much smaller than
S/6; the old active predicate alone can overlap the short sector. -/
def longInv (rho S r : Nat) : Real :=
  if 75 ≤ rowIndex S r then invActive rho S r else 0
def longInvSq (rho S r : Nat) : Real :=
  if 75 ≤ rowIndex S r then invSqActive rho S r else 0

theorem short_long_disjoint (rho S r : Nat) (h : rowIndex S r < 75) :
    longInv rho S r = 0 ∧ longInvSq rho S r = 0 := by
  have hn : ¬ 75 ≤ rowIndex S r := by omega
  simp [longInv,longInvSq,hn]

theorem radialLoss_nonneg (S r : Nat) : 0 ≤ radialLoss S r := by
  unfold radialLoss radialBase
  split_ifs with h
  · exact neg_nonneg.mpr (Real.log_nonpos (Phase442.radialBand_pos _).le
      (Phase442.radialBand_le_one _ h.1))
  · simp

theorem shortLoss_nonneg (S r : Nat) : 0 ≤ shortLoss S r := by
  unfold shortLoss
  split_ifs <;> positivity

theorem radial_sum_lower (R S : Nat) (hS : 0 < S) (hR : 25*S ≤ R) :
    ((S/64 : Nat) : Real)*(881789125992839/1000000000000 : Real) ≤
      ∑ r ∈ Finset.range R,radialLoss S r := by
  have hs := block_sum_lower 64 S R 64 1600 (by decide) hS (by decide) hR
    (radialLoss S) (fun i => (radialFloor i : Real)/1000000000000)
    (fun r _ => radialLoss_nonneg S r) (by
      intro i hi k hk
      obtain ⟨hil,hih⟩ := Finset.mem_Ico.mp hi
      have he := block_band 64 S i k (by decide) hS (Finset.mem_range.mp hk)
      unfold radialLoss radialBase rowIndex
      rw [he,if_pos ⟨hil,hih⟩]
      exact radial_prefix_lower i hil)
  rw [← Finset.sum_div,← Nat.cast_sum,finite_radial_sum] at hs
  exact hs

theorem short_sum_lower (R S : Nat) (hS : 0 < S) (hR : 25*S ≤ R) :
    ((S/64 : Nat) : Real)*(89172696988771/1000000000000 : Real) ≤
      ∑ r ∈ Finset.range R,shortLoss S r := by
  have hs := block_sum_lower 64 S R 11 75 (by decide) hS (by decide) hR
    (shortLoss S) (fun i => ((shortData i).2.2 : Real)/1000000000000)
    (fun r _ => shortLoss_nonneg S r) (by
      intro i hi k hk
      obtain ⟨hil,hih⟩ := Finset.mem_Ico.mp hi
      have he := block_band 64 S i k (by decide) hS (Finset.mem_range.mp hk)
      unfold shortLoss rowIndex
      rw [he,if_pos ⟨hil,hih⟩])
  rw [← Finset.sum_div,← Nat.cast_sum,finite_short_sum] at hs
  exact hs

end
end TenthDiscriminant.Phase443

#print axioms TenthDiscriminant.Phase443.affine_tangent_loss
#print axioms TenthDiscriminant.Phase443.short_row_log
#print axioms TenthDiscriminant.Phase443.radial_sum_lower
#print axioms TenthDiscriminant.Phase443.short_sum_lower
#audit_namespace TenthDiscriminant.Phase443
