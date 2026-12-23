/-
Three framed links in `ℝ³`: a crossing together with the two ways of smoothing it.
-/
import Canon.Skein.FibreClause
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# A skein triple of framed links in `ℝ³`

The three framed links constructed here agree outside the cube `[-1, 1]³`.  There each of them
consists of two returns, one in the plane `y = 1/2` and one in the plane `y = -1/2`: in the
`(x, z)`-coordinates a return is an arc through `(±1, 0)` of the circle centred at `(0, 1)`, and
it is given some width in the `y`-direction.  The cube itself holds the three pictures of a skein
relation, namely the crossing, the pair of caps and the pair of flat bands.  The crossing link and
the first smoothing are knots; the second smoothing has two components.

Collars come from dilating everything about the axis `x = 0`, `z = 1`.  These dilations preserve
the cone `|x| ≤ 1 - z`.  All three pictures in the cube lie in this cone and the open returns lie
outside it, so that a collar cannot run into itself where the two kinds of pieces are compared.

* `Canon.Skein.HonestPort.Circuit`: closed band curves with dilations, and their framed links.
* `Canon.Skein.HonestPort.LxFull`, `La`, `Lb`: the link with the crossing and the two smoothings.
* `Canon.Skein.HonestPort.honest_triple_facts`: what the three links are in the cube and off it.
* `Canon.Skein.HonestPort.isOrientedBallChart_β`: the cube as an oriented ball in `ℝ³`.
-/

noncomputable section

namespace Canon.Skein.HonestPort

open Canon.Skein Canon.Skein.Kauffman
open Set Topology Real

open scoped Manifold ContDiff

/-- If the fibre clause holds, the ribbon meets the chart exactly in the two given pieces. -/
theorem preimage_ribbon_of_fibreClause
    {X : Type*} [TopologicalSpace X] {B : Set X} {K : FramedLink X B}
    {j : C(StandardBall, X)} {P F F' Q G G' : Set StandardBall}
    (hj : Function.Injective j) (hfib : K.FibreClause j P F F' Q G G') :
    j ⁻¹' K.ribbon = P ∪ Q := by
  obtain ⟨_, _, _, _, _, _, -, -, -, -, -, hpull, hP, hQ⟩ := hfib
  ext t
  constructor
  · rintro ⟨w, hw⟩
    have hin : w ∈ K.toFun ⁻¹' range j := ⟨t, hw.symm⟩
    rw [hpull] at hin
    rcases hin with hm | hm
    · obtain ⟨r, hr, hrw⟩ := hP.1.subset ⟨w, hm, rfl⟩
      have hrt : r = t := hj (hrw.trans hw)
      subst hrt
      exact Or.inl hr
    · obtain ⟨r, hr, hrw⟩ := hQ.1.subset ⟨w, hm, rfl⟩
      have hrt : r = t := hj (hrw.trans hw)
      subst hrt
      exact Or.inr hr
  · rintro (ht | ht)
    · obtain ⟨w, -, hw⟩ := hP.1.symm.subset ⟨t, ht, rfl⟩
      exact ⟨w, hw⟩
    · obtain ⟨w, -, hw⟩ := hQ.1.symm.subset ⟨t, ht, rfl⟩
      exact ⟨w, hw⟩

/-- The ribbon of the crossing is the upper strip together with the lower one. -/
theorem crossingRibbon_eq :
    crossingRibbon = overStrip ∪ underStrip :=
  rfl

/-- The ribbon of the second smoothing is the bottom band together with the top one. -/
theorem bSmoothingRibbon_eq :
    bSmoothingRibbon = bottomBand ∪ topBand := by
  refine Set.ext fun q => ⟨fun hq => ?_, fun hq => ?_⟩
  · obtain ⟨hz, hy⟩ := hq
    rcases hy with hy | hy
    exacts [Or.inr ⟨hz, hy⟩, Or.inl ⟨hz, hy⟩]
  · rcases hq with h | h
    exacts [⟨h.1, Or.inr h.2⟩, ⟨h.1, Or.inl h.2⟩]

/-- The ribbon of the first smoothing is the left cap together with the right one. -/
theorem aSmoothingRibbon_eq :
    aSmoothingRibbon = leftCap ∪ rightCap :=
  Set.ext fun q =>
    ⟨fun hq => (le_total (q.1 : ℝ) 0).elim (fun h => Or.inl ⟨hq, h⟩) fun h => Or.inr ⟨hq, h⟩,
      fun hq => Or.elim hq (fun h => h.1) fun h => h.1⟩

/-! ### The cube in `ℝ³` -/

/-- The space `ℝ³`, as triples of real numbers. -/
abbrev R3 : Type := ℝ × ℝ × ℝ

/-- The cube, included in `ℝ³`. -/
def β : C(StandardBall, R3) :=
  ⟨fun q => (q.1, q.2.1, q.2.2), by fun_prop⟩

/-- The cube carries the topology induced from `ℝ³`. -/
theorem isEmbedding_β :
    IsEmbedding β := by
  have incl : IsEmbedding (Subtype.val : Icc (-1 : ℝ) 1 → ℝ) := IsEmbedding.subtypeVal
  exact incl.prodMap (incl.prodMap incl)

/-- A point is in the cube when each of its coordinates is in `[-1, 1]`. -/
theorem mem_range_β (q : R3) :
    q ∈ range β ↔
      q.1 ∈ Icc (-1 : ℝ) 1 ∧ q.2.1 ∈ Icc (-1 : ℝ) 1 ∧ q.2.2 ∈ Icc (-1 : ℝ) 1 := by
  refine ⟨?_, fun h => ⟨(⟨q.1, h.1⟩, ⟨q.2.1, h.2.1⟩, ⟨q.2.2, h.2.2⟩), rfl⟩⟩
  rintro ⟨p, rfl⟩
  exact ⟨p.1.2, p.2.1.2, p.2.2.2⟩

/-- A criterion for a set in `ℝ³` to be the image of a given part of the cube. -/
theorem image_β_eq {T : Set StandardBall} {V : Set R3}
    (hinto : ∀ t ∈ T, β t ∈ V) (honto : ∀ v ∈ V, ∃ t ∈ T, β t = v) :
    β '' T = V := by
  refine Subset.antisymm ?_ honto
  rintro _ ⟨t, ht, rfl⟩
  exact hinto t ht

/-- The equation of the unit circle in real and imaginary parts. -/
theorem re_sq_add_im_sq (u : Circle) :
    (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
  have key := Circle.normSq_coe u
  rw [Complex.normSq_apply] at key
  linear_combination key

/-! ### Dilating about the line `x = 0`, `z = 1` -/

/-- Scaling by `c` in the `x`- and `z`-directions, with the line `x = 0`, `z = 1` fixed. -/
def dil (c : ℝ) (q : R3) : R3 := (c * q.1, q.2.1, 1 - c * (1 - q.2.2))

/-- Scaling by `1` does nothing. -/
@[simp] theorem dil_one (q : R3) : dil 1 q = q := by
  unfold dil
  simp

/-- The cone `|x| ≤ 1 - z` below the axis. -/
def InCone (q : R3) : Prop := |q.1| ≤ 1 - q.2.2

/-- The cone is invariant under dilations with a positive factor. -/
theorem inCone_dil {r : ℝ} (hr : 0 < r) (q : R3) :
    InCone (dil r q) ↔ InCone q := by
  have hfst : |r * q.1| = r * |q.1| := by rw [abs_mul, abs_of_pos hr]
  have hlast : 1 - (1 - r * (1 - q.2.2)) = r * (1 - q.2.2) := by ring
  change |r * q.1| ≤ 1 - (1 - r * (1 - q.2.2)) ↔ |q.1| ≤ 1 - q.2.2
  rw [hfst, hlast]
  exact ⟨fun hle => le_of_mul_le_mul_left hle hr,
    fun hle => mul_le_mul_of_nonneg_left hle hr.le⟩

/-- The factors that occur in a collar, that is `1 - b/16` for `|b| ≤ 1`. -/
abbrev collarScales : Set ℝ :=
  Icc (15 / 16) (17 / 16)

/-- If two points have a common dilate in the collar, then both or neither are in the cone. -/
theorem inCone_iff_of_dil_eq {r r' : ℝ} {q q' : R3}
    (hr : r ∈ collarScales) (hr' : r' ∈ collarScales) (hpt : dil r q = dil r' q') :
    InCone q ↔ InCone q' := by
  have pos : 0 < r := by linarith [hr.1]
  have pos' : 0 < r' := by linarith [hr'.1]
  rw [← inCone_dil pos q, hpt, inCone_dil pos' q']

/-! ### The parts of the links -/

/-- The return at height `k`: it follows the circle of radius `√2` about `(0, 1)` outside the
cube, and goes from `x = -1` to `x = 1` while `t` goes from `-1` to `1`. -/
def ret (t k : ℝ) : R3 :=
  (√2 * sin (3 * π / 4 * t), k, 1 + √2 * cos (3 * π / 4 * t))

/-- The upper strip of the crossing. -/
def over (t w : ℝ) : R3 :=
  (t, t / 2 + w, (1 - |t|) / 2)

/-- The lower strip of the crossing. -/
def under (t w : ℝ) : R3 :=
  (t, -t / 2 + w, -((1 - |t|) / 2))

/-- The `y`-coordinate of a cap, before scaling. -/
def capY (u : ℝ) : ℝ :=
  max (-1) (min 1 (2 * u))

/-- How far a cap reaches into the cube in the `x`-direction, before scaling. -/
def capX (u : ℝ) : ℝ :=
  min 1 (2 - 2 * |u|)

/-- The cap at the face `x = ε` for a sign `ε`.  It is made of the parts in `|x| ≤ 1` of the
squares of radius `1/2 + w` with centre `(ε, 0)`. -/
def cap (ε u w : ℝ) : R3 :=
  (ε * (1 - (1 / 2 + w) * capX u), (1 / 2 + w) * capY u, 0)

/-- The line at height `k` in a flat band. -/
def flat (t k : ℝ) : R3 :=
  (t, k, 0)

theorem ret_one (k : ℝ) : ret 1 k = (1, k, 0) := by
  have hroot : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hangle : 3 * π / 4 * 1 = π - π / 4 := by ring
  have hsin : sin (3 * π / 4 * 1) = √2 / 2 := by
    rw [hangle, Real.sin_pi_sub, Real.sin_pi_div_four]
  have hcos : cos (3 * π / 4 * 1) = -(√2 / 2) := by
    rw [hangle, Real.cos_pi_sub, Real.cos_pi_div_four]
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · change √2 * sin (3 * π / 4 * 1) = 1
    rw [hsin]
    linear_combination (1 / 2) * hroot
  · change 1 + √2 * cos (3 * π / 4 * 1) = 0
    rw [hcos]
    linear_combination (-1 / 2) * hroot

theorem ret_neg_one (k : ℝ) : ret (-1) k = (-1, k, 0) := by
  have hroot : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hangle : 3 * π / 4 * (-1) = -(π - π / 4) := by ring
  have hsin : sin (3 * π / 4 * (-1)) = -(√2 / 2) := by
    rw [hangle, Real.sin_neg, Real.sin_pi_sub, Real.sin_pi_div_four]
  have hcos : cos (3 * π / 4 * (-1)) = -(√2 / 2) := by
    rw [hangle, Real.cos_neg, Real.cos_pi_sub, Real.cos_pi_div_four]
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · change √2 * sin (3 * π / 4 * (-1)) = -1
    rw [hsin]
    linear_combination (-1 / 2) * hroot
  · change 1 + √2 * cos (3 * π / 4 * (-1)) = 0
    rw [hcos]
    linear_combination (-1 / 2) * hroot

/-- The cone contains no interior point of a return. -/
theorem not_inCone_ret {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) (k : ℝ) :
    ¬ InCone (ret t k) := by
  intro hin
  simp only [InCone, ret, abs_mul, abs_of_nonneg (sqrt_nonneg 2)] at hin
  have hquot : 0 < 3 * π / 4 := by positivity
  have hsmall : |3 * π / 4 * t| < 3 * π / 4 := by
    rw [abs_mul, abs_of_pos hquot]
    exact mul_lt_of_lt_one_right hquot (abs_lt.2 ht)
  set α := 3 * π / 4 * t
  have hαπ : |α| ≤ π := by linarith [pi_pos]
  have hshift : 0 < sin (|α| + π / 4) := by
    apply sin_pos_of_pos_of_lt_pi
    · positivity
    · linarith
  rw [sin_add, cos_pi_div_four, sin_pi_div_four, cos_abs,
    ← abs_sin_eq_sin_abs_of_abs_le_pi hαπ] at hshift
  linarith

/-- The cube contains no interior point of a return. -/
theorem ret_notMem_range_β {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) (k : ℝ) :
    ret t k ∉ range β := by
  intro hcube
  obtain ⟨hx, -, hz⟩ := (mem_range_β _).1 hcube
  refine not_inCone_ret ht k ?_
  simp only [InCone, ret] at hx hz ⊢
  have hround : (√2 * sin (3 * π / 4 * t)) ^ 2 + (√2 * cos (3 * π / 4 * t)) ^ 2 = 2 := by
    have hroot : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    linear_combination 2 * sin_sq_add_cos_sq (3 * π / 4 * t) +
      (sin (3 * π / 4 * t) ^ 2 + cos (3 * π / 4 * t) ^ 2) * hroot
  set A := √2 * sin (3 * π / 4 * t)
  set C := √2 * cos (3 * π / 4 * t)
  have hA : A ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
  have hC0 : C ≤ 0 := by linarith [hz.2]
  have hC : C ≤ -1 := by nlinarith [hC0]
  exact abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem inCone_over {t : ℝ} (ht : |t| ≤ 1) (w : ℝ) :
    InCone (over t w) := by
  change |t| ≤ 1 - (1 - |t|) / 2
  linarith

theorem inCone_under {t : ℝ} (ht : |t| ≤ 1) (w : ℝ) :
    InCone (under t w) := by
  change |t| ≤ 1 - -((1 - |t|) / 2)
  linarith

theorem inCone_flat {t : ℝ} (ht : |t| ≤ 1) (k : ℝ) :
    InCone (flat t k) := by
  change |t| ≤ 1 - 0
  linarith

theorem capX_mem {u : ℝ} (hu : |u| ≤ 1) : capX u ∈ Icc (0 : ℝ) 1 := by
  unfold capX
  exact ⟨le_min (by norm_num) (by linarith), min_le_left _ _⟩

theorem abs_capY_le (u : ℝ) : |capY u| ≤ 1 := by
  unfold capY
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem inCone_cap {ε u w : ℝ} (hε : |ε| = 1) (hu : |u| ≤ 1)
    (hw : |w| ≤ 1 / 4) : InCone (cap ε u w) := by
  have hreach := capX_mem hu
  have hwidth := abs_le.1 hw
  have hlow : 0 ≤ (1 / 2 + w) * capX u := mul_nonneg (by linarith [hwidth.1]) hreach.1
  have hup : (1 / 2 + w) * capX u ≤ 1 := by nlinarith [hreach.1, hreach.2, hwidth.2]
  change |ε * (1 - (1 / 2 + w) * capX u)| ≤ 1 - 0
  rw [abs_mul, hε, one_mul, abs_le]
  constructor <;> linarith

theorem ret_inj {r r' t t' k k' : ℝ}
    (hr : r ∈ collarScales) (hr' : r' ∈ collarScales)
    (ht : t ∈ Ioo (-1 : ℝ) 1) (ht' : t' ∈ Ioo (-1 : ℝ) 1)
    (hpt : dil r (ret t k) = dil r' (ret t' k')) :
    r = r' ∧ t = t' ∧ k = k' := by
  have pos : 0 < r := by linarith [hr.1]
  have pos' : 0 < r' := by linarith [hr'.1]
  simp only [ret, dil, Prod.mk.injEq] at hpt
  obtain ⟨hx, hy, hz⟩ := hpt
  set α := 3 * π / 4 * t with hα
  set α' := 3 * π / 4 * t' with hα'
  have hroot : √2 ≠ 0 := by positivity
  have hS : r * sin α = r' * sin α' := mul_left_cancel₀ hroot (by linarith)
  have hC : r * cos α = r' * cos α' := mul_left_cancel₀ hroot (by linarith)
  -- the distance from the axis determines the factor
  have hsq : r ^ 2 = r' ^ 2 := by
    calc r ^ 2 = (r * sin α) ^ 2 + (r * cos α) ^ 2 := by
          linear_combination (-r ^ 2) * sin_sq_add_cos_sq α
      _ = (r' * sin α') ^ 2 + (r' * cos α') ^ 2 := by rw [hS, hC]
      _ = r' ^ 2 := by linear_combination r' ^ 2 * sin_sq_add_cos_sq α'
  have hrr : r = r' := (pow_left_inj₀ pos.le pos'.le two_ne_zero).1 hsq
  subst hrr
  have hsin : sin α = sin α' := mul_left_cancel₀ pos.ne' hS
  have hcos : cos α = cos α' := mul_left_cancel₀ pos.ne' hC
  -- the angles differ by less than a full turn
  have hturn : cos (α - α') = 1 := by
    rw [Real.cos_sub, hsin, hcos]
    linear_combination sin_sq_add_cos_sq α'
  have hm₁ : 0 < π * (2 + (t - t')) := mul_pos pi_pos (by linarith [ht.1, ht'.2])
  have hm₂ : 0 < π * (2 - (t - t')) := mul_pos pi_pos (by linarith [ht.2, ht'.1])
  have hlow : -(2 * π) < α - α' := by linarith [pi_pos]
  have hup : α - α' < 2 * π := by linarith [pi_pos]
  have hzero : α - α' = 0 := (Real.cos_eq_one_iff_of_lt_of_lt hlow hup).1 hturn
  have hπ : π * t = π * t' := by linarith
  exact ⟨rfl, mul_left_cancel₀ pi_pos.ne' hπ, hy⟩

theorem over_inj {r r' t t' w w' : ℝ}
    (hr : r ∈ collarScales) (hr' : r' ∈ collarScales)
    (hpt : dil r (over t w) = dil r' (over t' w')) :
    r = r' ∧ t = t' ∧ w = w' := by
  have pos : 0 < r := by linarith [hr.1]
  have pos' : 0 < r' := by linarith [hr'.1]
  simp only [over, dil, Prod.mk.injEq] at hpt
  obtain ⟨hx, hy, hz⟩ := hpt
  have hsize : r * |t| = r' * |t'| := by
    calc r * |t| = |r * t| := by rw [abs_mul, abs_of_pos pos]
      _ = |r' * t'| := by rw [hx]
      _ = r' * |t'| := by rw [abs_mul, abs_of_pos pos']
  have hrr : r = r' := by linarith
  subst hrr
  have htt : t = t' := mul_left_cancel₀ pos.ne' hx
  subst htt
  exact ⟨rfl, rfl, by linarith⟩

theorem under_inj {r r' t t' w w' : ℝ}
    (hr : r ∈ collarScales) (hr' : r' ∈ collarScales)
    (hpt : dil r (under t w) = dil r' (under t' w')) :
    r = r' ∧ t = t' ∧ w = w' := by
  have pos : 0 < r := by linarith [hr.1]
  have pos' : 0 < r' := by linarith [hr'.1]
  simp only [under, dil, Prod.mk.injEq] at hpt
  obtain ⟨hx, hy, hz⟩ := hpt
  have hsize : r * |t| = r' * |t'| := by
    calc r * |t| = |r * t| := by rw [abs_mul, abs_of_pos pos]
      _ = |r' * t'| := by rw [hx]
      _ = r' * |t'| := by rw [abs_mul, abs_of_pos pos']
  have hrr : r = r' := by linarith
  subst hrr
  have htt : t = t' := mul_left_cancel₀ pos.ne' hx
  subst htt
  exact ⟨rfl, rfl, by linarith⟩

theorem over_ne_under {r r' t t' w w' : ℝ}
    (hr : r ∈ collarScales) (hr' : r' ∈ collarScales)
    (ht : |t| ≤ 1) (ht' : |t'| ≤ 1) (hw : |w| ≤ 1 / 4) (hw' : |w'| ≤ 1 / 4) :
    dil r (over t w) ≠ dil r' (under t' w') := by
  intro hpt
  have pos : 0 < r := by linarith [hr.1]
  have pos' : 0 < r' := by linarith [hr'.1]
  simp only [over, under, dil, Prod.mk.injEq] at hpt
  obtain ⟨hx, hy, hz⟩ := hpt
  obtain ⟨lo, hi⟩ := abs_le.1 hw
  obtain ⟨lo', hi'⟩ := abs_le.1 hw'
  -- `t` and `t'` have the same sign, so the `y`-coordinates bound the sum of their sizes
  have hsum : |t| + |t'| ≤ 1 := by
    rcases le_total 0 t with hsgn | hsgn
    · have hsgn' : 0 ≤ t' :=
        le_of_mul_le_mul_left (by linarith [mul_nonneg pos.le hsgn]) pos'
      linarith [abs_of_nonneg hsgn, abs_of_nonneg hsgn']
    · have hsgn' : t' ≤ 0 :=
        le_of_mul_le_mul_left (by linarith [mul_nonneg pos.le (neg_nonneg.2 hsgn)]) pos'
      linarith [abs_of_nonpos hsgn, abs_of_nonpos hsgn']
  have hupper : r * (1 + |t|) ≤ 17 / 16 * (1 + |t|) :=
    mul_le_mul_of_nonneg_right hr.2 (by positivity)
  have hlower : 15 / 16 * (3 - |t'|) ≤ r' * (3 - |t'|) :=
    mul_le_mul_of_nonneg_right hr'.1 (by linarith)
  linarith [abs_nonneg t, abs_nonneg t']

theorem max_capX_abs_capY (u : ℝ) :
    max (capX u) |capY u| = 1 := by
  obtain hu | hu := le_total |u| (1 / 2)
  · have hX : capX u = 1 := by
      unfold capX
      exact min_eq_left (by linarith)
    rw [hX]
    exact max_eq_left (abs_capY_le u)
  · have hY : |capY u| = 1 := by
      obtain hsgn | hsgn := le_total 0 u
      · rw [abs_of_nonneg hsgn] at hu
        have hbig : (1 : ℝ) ≤ 2 * u := by linarith
        have hval : capY u = 1 := by
          unfold capY
          rw [min_eq_left hbig]
          exact max_eq_right (by norm_num)
        rw [hval, abs_one]
      · rw [abs_of_nonpos hsgn] at hu
        have hsmall : 2 * u ≤ -1 := by linarith
        have hone : 2 * u ≤ 1 := by linarith
        have hval : capY u = -1 := by
          unfold capY
          rw [min_eq_right hone]
          exact max_eq_left hsmall
        rw [hval, abs_neg, abs_one]
    rw [hY]
    exact max_eq_right (min_le_left _ _)

theorem cap_coord_inj {u v : ℝ} (_hu : |u| ≤ 1) (_hv : |v| ≤ 1)
    (hfst : capX u = capX v) (hsnd : capY u = capY v) : u = v := by
  -- the parameter can be read off from the two coordinates
  have recover : ∀ s : ℝ, capY s * (2 - capX s) = 2 * s := by
    intro s
    rcases le_total |s| (1 / 2) with hmid | hend
    · obtain ⟨hlo, hhi⟩ := abs_le.1 hmid
      have hsy : capY s = 2 * s := by
        rw [capY, min_eq_right (by linarith), max_eq_right (by linarith)]
      have hsx : capX s = 1 := by rw [capX, min_eq_left (by linarith)]
      rw [hsy, hsx]
      ring
    · have hsx : capX s = 2 - 2 * |s| := by rw [capX, min_eq_right (by linarith)]
      rcases le_total 0 s with hsgn | hsgn
      · rw [abs_of_nonneg hsgn] at hend hsx
        have hsy : capY s = 1 := by
          rw [capY, min_eq_left (by linarith), max_eq_right (by linarith)]
        rw [hsy, hsx]
        ring
      · rw [abs_of_nonpos hsgn] at hend hsx
        have hsy : capY s = -1 := by
          rw [capY, min_eq_right (by linarith), max_eq_left (by linarith)]
        rw [hsy, hsx]
        ring
  have hru := recover u
  have hrv := recover v
  rw [hfst, hsnd] at hru
  linarith

theorem cap_inj {r r' ε ε' u u' w w' : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hε' : ε' = 1 ∨ ε' = -1)
    (hr : r ∈ collarScales) (hr' : r' ∈ collarScales)
    (hu : |u| ≤ 1) (hu' : |u'| ≤ 1) (hw : |w| ≤ 1 / 4) (hw' : |w'| ≤ 1 / 4)
    (hpt : dil r (cap ε u w) = dil r' (cap ε' u' w')) :
    r = r' ∧ ε = ε' ∧ u = u' ∧ w = w' := by
  have pos : 0 < r := by linarith [hr.1]
  simp only [cap, dil, Prod.mk.injEq] at hpt
  obtain ⟨hx, hy, hz⟩ := hpt
  have hrr : r = r' := by linarith
  subst hrr
  obtain ⟨lo, hi⟩ := abs_le.1 hw
  obtain ⟨lo', hi'⟩ := abs_le.1 hw'
  have hfst := mul_left_cancel₀ pos.ne' hx
  -- a cap does not reach the plane `x = 0`, so its side is determined
  have hlt : (1 / 2 + w) * capX u < 1 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hi) (capX_mem hu).1, (capX_mem hu).2]
  have hlt' : (1 / 2 + w') * capX u' < 1 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hi') (capX_mem hu').1, (capX_mem hu').2]
  have hside : ε = ε' := by
    rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;>
      first | rfl | (exfalso; linarith)
  subst hside
  have hreach : (1 / 2 + w) * capX u = (1 / 2 + w') * capX u' := by
    obtain rfl | rfl := hε <;> linarith
  -- the radius is the maximum norm
  have radius : ∀ R s : ℝ, 0 ≤ R → R = max (R * capX s) |R * capY s| := by
    intro R s hR
    rw [abs_mul, abs_of_nonneg hR, ← mul_max_of_nonneg _ _ hR, max_capX_abs_capY, mul_one]
  have hradii : 1 / 2 + w = 1 / 2 + w' :=
    (radius (1 / 2 + w) u (by linarith)).trans
      (by rw [hreach, hy]; exact (radius (1 / 2 + w') u' (by linarith)).symm)
  have hww : w = w' := by linarith
  subst hww
  have hradius : 0 < 1 / 2 + w := by linarith
  refine ⟨rfl, rfl, ?_, rfl⟩
  exact cap_coord_inj hu hu' (mul_left_cancel₀ hradius.ne' hreach)
    (mul_left_cancel₀ hradius.ne' hy)

/-! ### Framed links out of closed bands -/

/-- The time `s ∈ [0, 4)` at which `exp (π s / 2)` is the given point `p` of the circle. -/
def turn (p : Circle) : ℝ :=
  toIcoMod two_pi_pos 0 (Complex.arg p) / (π / 2)

theorem turn_mem (p : Circle) :
    turn p ∈ Ico (0 : ℝ) 4 := by
  have hquarter : 0 < π / 2 := by positivity
  have hangle := toIcoMod_mem_Ico two_pi_pos 0 (Complex.arg p)
  refine ⟨div_nonneg hangle.1 hquarter.le, ?_⟩
  rw [turn, div_lt_iff₀ hquarter]
  linarith [hangle.2]

theorem exp_turn (p : Circle) :
    Circle.exp (π / 2 * turn p) = p := by
  have hred := toIcoMod_add_toIcoDiv_zsmul two_pi_pos 0 (Complex.arg p)
  rw [zsmul_eq_mul] at hred
  have hangle : π / 2 * turn p = toIcoMod two_pi_pos 0 (Complex.arg p) := by
    rw [turn, mul_div_cancel₀ _ (by positivity)]
  have hexp : Circle.exp (π / 2 * turn p) = Circle.exp (Complex.arg p) := by
    rw [hangle, Circle.exp_eq_exp]
    use -toIcoDiv two_pi_pos 0 (Complex.arg p)
    push_cast
    linarith
  exact hexp.trans (Circle.exp_arg p)

theorem turn_exp {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 4) :
    turn (Circle.exp (π / 2 * s)) = s := by
  obtain ⟨hlo, hhi⟩ := turn_mem (Circle.exp (π / 2 * s))
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (exp_turn (Circle.exp (π / 2 * s)))
  have hquarter : π / 2 ≠ 0 := by positivity
  have hshift : turn (Circle.exp (π / 2 * s)) = s + 4 * m := by
    refine mul_left_cancel₀ hquarter ?_
    linear_combination hm
  have hm₁ : m < 1 := by
    have hreal : (m : ℝ) < 1 := by linarith [hs.1]
    exact_mod_cast hreal
  have hm₂ : -1 < m := by
    have hreal : (-1 : ℝ) < m := by linarith [hs.2]
    exact_mod_cast hreal
  have hm₀ : m = 0 := by omega
  rw [hshift, hm₀, Int.cast_zero, mul_zero, add_zero]

theorem turn_exp_four :
    turn (Circle.exp (π / 2 * 4)) = 0 := by
  have hround : Circle.exp (π / 2 * 4) = Circle.exp (π / 2 * 0) := by
    rw [show π / 2 * 4 = 2 * π by ring, Circle.exp_two_pi, mul_zero, Circle.exp_zero]
  rw [hround]
  exact turn_exp ⟨le_rfl, by norm_num⟩

/-- Finitely many closed bands `q j`, run through in the time `[0, 4]` and of width `|w| ≤ 1/4`,
such that all their dilations in the collar are disjoint. -/
structure Circuit where
  /-- How many bands there are. -/
  n : ℕ
  /-- The position on a band at a given time and width. -/
  q : Fin n → ℝ → ℝ → R3
  /-- Each band depends continuously on time and width. -/
  cont : ∀ j, ContinuousOn (fun y : ℝ × ℝ => q j y.1 y.2) (Icc 0 4 ×ˢ univ)
  /-- Each band returns to its start at time `4`. -/
  closed : ∀ j w, q j 4 w = q j 0 w
  /-- A dilated point determines its band, time, width and dilation. -/
  inj : ∀ j j', ∀ s ∈ Ico (0 : ℝ) 4, ∀ s' ∈ Ico (0 : ℝ) 4,
    ∀ w w', |w| ≤ 1 / 4 → |w'| ≤ 1 / 4 →
    ∀ r ∈ collarScales, ∀ r' ∈ collarScales,
      dil r (q j s w) = dil r' (q j' s' w') →
      j = j' ∧ s = s' ∧ w = w' ∧ r = r'

namespace Circuit

variable (L : Circuit)

/-- The map of the collared bands: the last coordinate is the dilation. -/
def collarFun (y : Fin L.n × Circle × TrackInterval × TrackInterval) : R3 :=
  dil (1 - y.2.2.2 / 16) (L.q y.1 (turn y.2.1) (y.2.2.1 / 4))

theorem scale_mem (m : TrackInterval) : 1 - (m : ℝ) / 16 ∈ collarScales := by
  refine ⟨?_, ?_⟩ <;> linarith [m.2.1, m.2.2]

theorem width_mem (m : TrackInterval) : |(m : ℝ) / 4| ≤ 1 / 4 := by
  rw [abs_le]
  constructor <;> linarith [m.2.1, m.2.2]

theorem injective_collarFun : Function.Injective L.collarFun := by
  rintro ⟨j, p, m, l⟩ ⟨j', p', m', l'⟩ hpt
  obtain ⟨hj, hs, hw, hr⟩ :=
    L.inj j j' _ (turn_mem p) _ (turn_mem p') _ _ (width_mem m) (width_mem m')
      _ (scale_mem l) _ (scale_mem l') hpt
  have hp : p = p' := by rw [← exp_turn p, hs, exp_turn]
  have hm : m = m' := Subtype.ext (by linarith)
  have hl : l = l' := Subtype.ext (by linarith)
  rw [hj, hp, hm, hl]

/-- At the angle `π s / 2` the band is at its time `s`; this includes the end `s = 4`. -/
theorem q_turn_exp (j : Fin L.n) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 4) (w : ℝ) :
    L.q j (turn (Circle.exp (π / 2 * s))) w = L.q j s w := by
  by_cases hend : s = 4
  · subst hend
    rw [turn_exp_four, L.closed]
  · rw [turn_exp ⟨hs.1, lt_of_le_of_ne hs.2 hend⟩]

theorem continuous_collarFun : Continuous L.collarFun := by
  refine continuous_prod_of_discrete_left.2 fun j => ?_
  -- the circle is a quotient of the time interval
  let wrap : Icc (0 : ℝ) 4 × TrackInterval × TrackInterval →
      Circle × TrackInterval × TrackInterval :=
    fun y => (Circle.exp (π / 2 * y.1), y.2)
  have hwrap : Continuous wrap := by fun_prop
  have hsurj : Function.Surjective wrap := by
    rintro ⟨p, m⟩
    exact ⟨(⟨turn p, (turn_mem p).1, (turn_mem p).2.le⟩, m), Prod.ext (exp_turn p) rfl⟩
  have hband : Continuous fun y : Icc (0 : ℝ) 4 × TrackInterval × TrackInterval =>
      L.q j y.1 (y.2.1 / 4) :=
    (L.cont j).comp_continuous (f := fun y : Icc (0 : ℝ) 4 × TrackInterval × TrackInterval =>
      ((y.1 : ℝ), (y.2.1 : ℝ) / 4)) (by fun_prop) fun y => ⟨y.1.2, trivial⟩
  have hdil : Continuous fun y : Icc (0 : ℝ) 4 × TrackInterval × TrackInterval =>
      dil (1 - y.2.2 / 16) (L.q j y.1 (y.2.1 / 4)) := by
    unfold dil
    fun_prop
  rw [(hwrap.isClosedMap.isQuotientMap hwrap hsurj).continuous_iff]
  refine hdil.congr fun y => ?_
  simp only [Function.comp_apply, collarFun, wrap, L.q_turn_exp j y.1.2]

/-- The collared bands are embedded. -/
theorem isEmbedding_collarFun : IsEmbedding L.collarFun := by
  have hclosed := L.continuous_collarFun.isClosedEmbedding L.injective_collarFun
  exact hclosed.isEmbedding

/-- The unit interval as the middle half of the widths. -/
def width (v : unitInterval) : TrackInterval :=
  ⟨(v : ℝ) - 1 / 2, by constructor <;> linarith [v.2.1, v.2.2]⟩

theorem width_injective : Function.Injective width := by
  intro v v' hv
  have hval := congrArg Subtype.val hv
  simp only [width] at hval
  exact Subtype.ext (by linarith)

/-- The framed link whose ribbons are the middle halves of the bands. -/
@[reducible]
def link :
    FramedLink R3 ∅ where
  n := L.n
  toFun := ⟨fun y => L.collarFun (y.1, y.2.1, width y.2.2, ⟨0, by norm_num⟩),
    L.continuous_collarFun.comp (by unfold width; fun_prop)⟩
  isEmbedding := by
    have hcore : Continuous fun y : Fin L.n × Circle × unitInterval =>
        L.collarFun (y.1, y.2.1, width y.2.2, ⟨0, by norm_num⟩) :=
      L.continuous_collarFun.comp (by unfold width; fun_prop)
    refine (hcore.isClosedEmbedding fun y y' hy => ?_).isEmbedding
    have hparts := L.injective_collarFun hy
    simp only [Prod.mk.injEq, and_true] at hparts
    exact Prod.ext hparts.1 (Prod.ext hparts.2.1 (width_injective hparts.2.2))
  notMem := fun _ hy => hy
  tame := by
    have hthick : Continuous fun y : Fin L.n × Circle × unitInterval × TrackInterval =>
        L.collarFun (y.1, y.2.1, width y.2.2.1, y.2.2.2) :=
      L.continuous_collarFun.comp (by unfold width; fun_prop)
    have hinj : Function.Injective fun y : Fin L.n × Circle × unitInterval × TrackInterval =>
        L.collarFun (y.1, y.2.1, width y.2.2.1, y.2.2.2) := by
      intro y y' hy
      have hparts := L.injective_collarFun hy
      simp only [Prod.mk.injEq] at hparts
      exact Prod.ext hparts.1
        (Prod.ext hparts.2.1 (Prod.ext (width_injective hparts.2.2.1) hparts.2.2.2))
    refine ⟨⟨_, hthick⟩, (hthick.isClosedEmbedding hinj).isEmbedding, fun y m hm => ?_⟩
    obtain rfl : m = ⟨0, by norm_num⟩ := Subtype.ext hm
    rfl

theorem interiorTame : L.link.InteriorTame :=
  ⟨⟨L.collarFun, L.continuous_collarFun⟩, L.isEmbedding_collarFun, fun _ _ _ => rfl⟩

theorem link_apply (j : Fin L.n) (p : Circle) (v : unitInterval) :
    L.link.toFun (j, p, v) = L.q j (turn p) (((v : ℝ) - 1 / 2) / 4) := by
  change dil (1 - 0 / 16) _ = _
  simp [width]

/-- The range of widths that the ribbons of the link occupy. -/
abbrev widths : Set ℝ :=
  Icc (-(1 / 8)) (1 / 8)

theorem exists_width {w : ℝ} (hw : w ∈ widths) :
    ∃ v : unitInterval, ((v : ℝ) - 1 / 2) / 4 = w := by
  have hunit : 4 * w + 1 / 2 ∈ unitInterval := ⟨by linarith [hw.1], by linarith [hw.2]⟩
  exact ⟨⟨4 * w + 1 / 2, hunit⟩, by ring⟩

theorem width_mem_widths (v : unitInterval) : ((v : ℝ) - 1 / 2) / 4 ∈ widths :=
  ⟨by linarith [v.2.1], by linarith [v.2.2]⟩

theorem mem_ribbon {x : R3} :
    x ∈ L.link.ribbon ↔
      ∃ j, ∃ s ∈ Ico (0 : ℝ) 4, ∃ w ∈ widths, L.q j s w = x := by
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨j, p, v⟩, rfl⟩
    exact ⟨j, turn p, turn_mem p, _, width_mem_widths v, (L.link_apply j p v).symm⟩
  · rintro ⟨j, s, hs, w, hw, rfl⟩
    obtain ⟨v, hv⟩ := exists_width hw
    exact ⟨(j, Circle.exp (π / 2 * s), v),
      (L.link_apply _ _ _).trans (by rw [turn_exp hs, hv])⟩

theorem mem_arcBand {k : Fin L.n} {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 2)
    (y : Fin L.n × Circle × unitInterval) :
    y ∈ arcBand k (π / 2 * b) (π / 2) ↔ y.1 = k ∧ turn y.2.1 ∈ Icc b (b + 1) := by
  have hquarter : 0 < π / 2 := by positivity
  refine ⟨?_, ?_⟩
  · rintro ⟨hk, α, hα, hy⟩
    obtain ⟨s, rfl⟩ : ∃ s : ℝ, α = π / 2 * s := ⟨α / (π / 2), by field_simp⟩
    have hs : s ∈ Icc b (b + 1) :=
      ⟨(mul_le_mul_iff_right₀ hquarter).1 hα.1,
        (mul_le_mul_iff_right₀ hquarter).1 (by linarith [hα.2])⟩
    refine ⟨hk, ?_⟩
    rw [← hy, turn_exp ⟨hb.trans hs.1, by linarith [hs.2]⟩]
    exact hs
  · rintro ⟨hk, hs⟩
    have hlower := mul_le_mul_of_nonneg_left hs.1 hquarter.le
    have hupper := mul_le_mul_of_nonneg_left hs.2 hquarter.le
    exact ⟨hk, π / 2 * turn y.2.1, ⟨hlower, by linarith⟩, exp_turn _⟩

/-- What the link does to the part of a ribbon over a quarter of the circle. -/
theorem image_arcBand (k : Fin L.n) {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 2) :
    L.link.toFun '' arcBand k (π / 2 * b) (π / 2) =
      (fun y : ℝ × ℝ => L.q k y.1 y.2) '' (Icc b (b + 1) ×ˢ widths) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨j, p, v⟩, hy, rfl⟩
    obtain ⟨rfl, hs⟩ := (L.mem_arcBand hb hb' _).1 hy
    exact ⟨(turn p, ((v : ℝ) - 1 / 2) / 4), ⟨hs, width_mem_widths v⟩,
      (L.link_apply j p v).symm⟩
  · rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
    obtain ⟨v, rfl⟩ := exists_width hw
    have hs4 : s ∈ Ico (0 : ℝ) 4 := ⟨hb.trans hs.1, by linarith [hs.2]⟩
    refine ⟨(k, Circle.exp (π / 2 * s), v), (L.mem_arcBand hb hb' _).2 ⟨rfl, ?_⟩,
      (L.link_apply _ _ _).trans (by rw [turn_exp hs4])⟩
    rw [turn_exp hs4]
    exact hs

/-- What the link does to a single fibre of a ribbon. -/
theorem image_arcFibre (k : Fin L.n) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 4) :
    L.link.toFun '' arcFibre k (π / 2 * s) = L.q k s '' widths := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨j, p, v⟩, ⟨hj, hp⟩, rfl⟩
    obtain rfl : j = k := hj
    obtain rfl : p = Circle.exp (π / 2 * s) := hp
    refine ⟨_, width_mem_widths v, ?_⟩
    rw [L.link_apply, turn_exp hs]
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨v, hv⟩ := exists_width hw
    exact ⟨(k, _, v), ⟨rfl, rfl⟩, (L.link_apply _ _ _).trans (by rw [turn_exp hs, hv])⟩

/-- If the bands are in the cube exactly during two disjoint quarters, and have the right images
there, then the link satisfies the fibre clause. -/
theorem fibreClause {i₁ i₂ : Fin L.n} {a₁ a₂ : ℝ}
    (lo₁ : 0 ≤ a₁) (hi₁ : a₁ ≤ 2) (lo₂ : 0 ≤ a₂) (hi₂ : a₂ ≤ 2)
    (hsep : i₁ ≠ i₂ ∨ a₁ + 1 < a₂ ∨ a₂ + 1 < a₁)
    {P₁ F₁ F₁' P₂ F₂ F₂' : Set StandardBall}
    (hin : ∀ j, ∀ s ∈ Ico (0 : ℝ) 4, ∀ w ∈ widths, L.q j s w ∈ range β ↔
      j = i₁ ∧ s ∈ Icc a₁ (a₁ + 1) ∨ j = i₂ ∧ s ∈ Icc a₂ (a₂ + 1))
    (hP₁ : (fun y : ℝ × ℝ => L.q i₁ y.1 y.2) '' (Icc a₁ (a₁ + 1) ×ˢ widths) = β '' P₁)
    (hP₂ : (fun y : ℝ × ℝ => L.q i₂ y.1 y.2) '' (Icc a₂ (a₂ + 1) ×ˢ widths) = β '' P₂)
    (hF₁ : L.q i₁ a₁ '' widths = β '' F₁ ∧ L.q i₁ (a₁ + 1) '' widths = β '' F₁' ∨
      L.q i₁ a₁ '' widths = β '' F₁' ∧ L.q i₁ (a₁ + 1) '' widths = β '' F₁)
    (hF₂ : L.q i₂ a₂ '' widths = β '' F₂ ∧ L.q i₂ (a₂ + 1) '' widths = β '' F₂' ∨
      L.q i₂ a₂ '' widths = β '' F₂' ∧ L.q i₂ (a₂ + 1) '' widths = β '' F₂) :
    L.link.FibreClause β P₁ F₁ F₁' P₂ F₂ F₂' := by
  have hlast : ∀ (k : Fin L.n) (b : ℝ), 0 ≤ b → b ≤ 2 →
      L.link.toFun '' arcFibre k (π / 2 * b + π / 2) = L.q k (b + 1) '' widths := by
    intro k b hb hb'
    have hs : b + 1 ∈ Ico (0 : ℝ) 4 := ⟨by linarith, by linarith⟩
    rw [show π / 2 * b + π / 2 = π / 2 * (b + 1) by ring, L.image_arcFibre k hs]
  refine ⟨i₁, i₂, π / 2 * a₁, π / 2, π / 2 * a₂, π / 2,
    by positivity, by linarith [pi_pos], by positivity, by linarith [pi_pos],
    ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · refine Set.disjoint_left.2 fun y hy₁ hy₂ => ?_
    obtain ⟨hk₁, hs₁⟩ := (L.mem_arcBand lo₁ hi₁ y).1 hy₁
    obtain ⟨hk₂, hs₂⟩ := (L.mem_arcBand lo₂ hi₂ y).1 hy₂
    rcases hsep with hne | hlt | hlt
    · exact hne (hk₁.symm.trans hk₂)
    · linarith [hs₁.2, hs₂.1]
    · linarith [hs₂.2, hs₁.1]
  · ext ⟨j, p, v⟩
    rw [mem_preimage, L.link_apply, hin j _ (turn_mem p) _ (width_mem_widths v), mem_union,
      L.mem_arcBand lo₁ hi₁, L.mem_arcBand lo₂ hi₂]
  · exact (L.image_arcBand i₁ lo₁ hi₁).trans hP₁
  · rwa [L.image_arcFibre i₁ ⟨lo₁, by linarith⟩, hlast i₁ a₁ lo₁ hi₁]
  · exact (L.image_arcBand i₂ lo₂ hi₂).trans hP₂
  · rwa [L.image_arcFibre i₂ ⟨lo₂, by linarith⟩, hlast i₂ a₂ lo₂ hi₂]

end Circuit

open Circuit (widths)

/-! ### The pieces inside the cube, in coordinates -/

theorem image_endSeg {c b : ℝ} (hc : |c| ≤ 1) (hb : |b| ≤ 1 / 2) :
    β '' endSeg c b = (fun w => ((c, b + w, 0) : R3)) '' widths := by
  obtain ⟨lo, hi⟩ := abs_le.1 hb
  refine image_β_eq ?_ ?_
  · rintro q ⟨hx, hw, hz⟩
    refine ⟨(q.2.1 : ℝ) - b, abs_le.1 hw, ?_⟩
    simp [β, hx, hz]
  · rintro _ ⟨w, hw, rfl⟩
    have hmem : b + w ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hw.1], by linarith [hw.2]⟩
    refine ⟨(⟨c, abs_le.1 hc⟩, ⟨b + w, hmem⟩, ⟨0, by norm_num⟩), ⟨rfl, abs_le.2 ?_, rfl⟩, rfl⟩
    simpa using hw

theorem image_endNE : β '' endNE = (fun w => ((1, 1 / 2 + w, 0) : R3)) '' widths :=
  image_endSeg (abs_le.2 (by norm_num)) (abs_le.2 (by norm_num))

theorem image_endNW : β '' endNW = (fun w => ((-1, 1 / 2 + w, 0) : R3)) '' widths :=
  image_endSeg (abs_le.2 (by norm_num)) (abs_le.2 (by norm_num))

theorem image_endSE : β '' endSE = (fun w => ((1, -1 / 2 + w, 0) : R3)) '' widths :=
  image_endSeg (abs_le.2 (by norm_num)) (abs_le.2 (by norm_num))

theorem image_endSW : β '' endSW = (fun w => ((-1, -1 / 2 + w, 0) : R3)) '' widths :=
  image_endSeg (abs_le.2 (by norm_num)) (abs_le.2 (by norm_num))

/-- Changing the sign of the width does not change the segment that is swept out. -/
theorem image_neg_widths (f : ℝ → R3) : (fun w => f (-w)) '' widths = f '' widths := by
  ext p
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨-w, ⟨by linarith [hw.2], by linarith [hw.1]⟩, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨-w, ⟨by linarith [hw.2], by linarith [hw.1]⟩, by simp⟩

/-- If a band runs through a given piece over a quarter of its parameters, up to the
reparametrisation `ψ`, then both have the same image. -/
theorem image_piece (piece : ℝ → ℝ → R3) {g : ℝ → ℝ → R3} {a : ℝ} (ψ : ℝ → ℝ)
    (hψ : ψ '' Icc a (a + 1) = Icc (-1) 1)
    (hband : ∀ s ∈ Icc a (a + 1), ∀ w, g s w = piece (ψ s) w) :
    (fun y : ℝ × ℝ => g y.1 y.2) '' (Icc a (a + 1) ×ˢ widths) =
      (fun y : ℝ × ℝ => piece y.1 y.2) '' (Icc (-1) 1 ×ˢ widths) := by
  apply Subset.antisymm
  · rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
    have hv : ψ s ∈ Icc (-1 : ℝ) 1 := by
      rw [← hψ]
      exact ⟨s, hs, rfl⟩
    exact ⟨(ψ s, w), ⟨hv, hw⟩, (hband s hs w).symm⟩
  · rintro _ ⟨⟨v, w⟩, ⟨hv, hw⟩, rfl⟩
    have hv' : v ∈ ψ '' Icc a (a + 1) := by
      rw [hψ]
      exact hv
    obtain ⟨s, hs, rfl⟩ := hv'
    exact ⟨(s, w), ⟨hs, hw⟩, hband s hs w⟩

theorem image_forward (b : ℝ) :
    (fun s => 2 * s - (2 * b + 1)) '' Icc b (b + 1) = Icc (-1) 1 := by
  ext v
  constructor
  · rintro ⟨s, ⟨h0, h1⟩, rfl⟩
    change 2 * s - (2 * b + 1) ∈ Icc (-1 : ℝ) 1
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h0, h1⟩
    refine ⟨(v + (2 * b + 1)) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    change 2 * ((v + (2 * b + 1)) / 2) - (2 * b + 1) = v
    ring

theorem image_backward (b : ℝ) :
    (fun s => 2 * b + 1 - 2 * s) '' Icc b (b + 1) = Icc (-1) 1 := by
  ext v
  constructor
  · rintro ⟨s, ⟨h0, h1⟩, rfl⟩
    change 2 * b + 1 - 2 * s ∈ Icc (-1 : ℝ) 1
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h0, h1⟩
    refine ⟨(2 * b + 1 - v) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    change 2 * b + 1 - 2 * ((2 * b + 1 - v) / 2) = v
    ring

theorem image_overStrip :
    β '' overStrip = (fun y : ℝ × ℝ => over y.1 y.2) '' (Icc (-1) 1 ×ˢ widths) := by
  refine image_β_eq ?_ ?_
  · rintro p ⟨hw, hz⟩
    refine ⟨((p.1 : ℝ), (p.2.1 : ℝ) - p.1 / 2), ⟨p.1.2, abs_le.1 hw⟩, ?_⟩
    simp [over, β, hz]
  · rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
    have hs' : |s| ≤ 1 := abs_le.2 hs
    have hy : s / 2 + w ∈ Icc (-1 : ℝ) 1 := by
      constructor <;> linarith [hs.1, hs.2, hw.1, hw.2]
    have hz : (1 - |s|) / 2 ∈ Icc (-1 : ℝ) 1 := by
      constructor <;> linarith [abs_nonneg s]
    refine ⟨(⟨s, hs⟩, ⟨s / 2 + w, hy⟩, ⟨(1 - |s|) / 2, hz⟩), ⟨abs_le.2 ?_, rfl⟩, rfl⟩
    simpa using hw

theorem image_underStrip :
    β '' underStrip = (fun y : ℝ × ℝ => under y.1 y.2) '' (Icc (-1) 1 ×ˢ widths) := by
  refine image_β_eq ?_ ?_
  · rintro p ⟨hw, hz⟩
    refine ⟨((p.1 : ℝ), (p.2.1 : ℝ) + p.1 / 2), ⟨p.1.2, abs_le.1 hw⟩, ?_⟩
    simp [under, β, hz, neg_div]
  · rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
    have hs' : |s| ≤ 1 := abs_le.2 hs
    have hy : -s / 2 + w ∈ Icc (-1 : ℝ) 1 := by
      constructor <;> linarith [hs.1, hs.2, hw.1, hw.2]
    have hz : -((1 - |s|) / 2) ∈ Icc (-1 : ℝ) 1 := by
      constructor <;> linarith [abs_nonneg s]
    refine ⟨(⟨s, hs⟩, ⟨-s / 2 + w, hy⟩, ⟨-((1 - |s|) / 2), hz⟩), ⟨abs_le.2 ?_, rfl⟩, rfl⟩
    constructor <;> linarith [hw.1, hw.2]

/-- Every point `(X, Y)` with `X ≥ 0` and `max X |Y| = r` is `r` times a point of the curve
`(capX, capY)`. -/
theorem exists_capParam {X Y r : ℝ} (hr : 0 < r) (hX₀ : 0 ≤ X) (hmax : max X |Y| = r) :
    ∃ s ∈ Icc (-1 : ℝ) 1, r * capX s = X ∧ r * capY s = Y := by
  have hside : X / r ≤ 1 := (div_le_one hr).2 ((le_max_left X |Y|).trans_eq hmax)
  have hside₀ : 0 ≤ X / r := div_nonneg hX₀ hr.le
  rcases ((le_max_right X |Y|).trans_eq hmax).lt_or_eq with hin | hend
  · -- the vertical side
    have hXr : X = r := by
      rcases max_choice X |Y| with hc | hc
      · exact hc.symm.trans hmax
      · exact absurd (hc.symm.trans hmax) hin.ne
    have hbound : |Y / r| < 1 := by
      rw [abs_div, abs_of_pos hr]
      exact (div_lt_one hr).2 hin
    obtain ⟨lo, hi⟩ := abs_lt.1 hbound
    have hhalf : |Y / r / 2| ≤ 1 / 2 := by
      rw [abs_le]
      constructor <;> linarith
    refine ⟨Y / r / 2, ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · rw [capX, min_eq_left (by linarith), mul_one]
      exact hXr.symm
    · unfold capY
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      field_simp
  · -- the two horizontal sides
    rcases (abs_eq hr.le).1 hend with hY | hY
    · refine ⟨1 - X / r / 2, ⟨by linarith, by linarith⟩, ?_, ?_⟩
      · unfold capX
        rw [abs_of_nonneg (by linarith), min_eq_right (by linarith)]
        field_simp
        ring
      · rw [capY, min_eq_left (by linarith), max_eq_right (by linarith), mul_one, hY]
    · refine ⟨X / r / 2 - 1, ⟨by linarith, by linarith⟩, ?_, ?_⟩
      · unfold capX
        rw [abs_of_nonpos (by linarith), min_eq_right (by linarith)]
        field_simp
        ring
      · unfold capY
        rw [min_eq_right (by linarith), max_eq_left (by linarith), hY]
        ring

/-- The half of the first smoothing on the side `ε` is parametrised by `cap ε`. -/
theorem image_capStrip {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {T : Set StandardBall}
    (hT : ∀ q, q ∈ T ↔ q ∈ aSmoothingRibbon ∧ 0 ≤ ε * (q.1 : ℝ)) :
    β '' T = (fun y : ℝ × ℝ => cap ε y.1 y.2) '' (Icc (-1) 1 ×ˢ widths) := by
  have hsq : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  refine image_β_eq ?_ ?_
  · intro q hq
    obtain ⟨⟨hz, hx0, hy0, hn⟩, hpos⟩ := (hT q).1 hq
    have habs : |(q.1 : ℝ)| = ε * q.1 := by
      rcases hε with rfl | rfl
      · rw [one_mul] at hpos ⊢
        exact abs_of_nonneg hpos
      · rw [neg_one_mul] at hpos ⊢
        exact abs_of_nonpos (neg_nonneg.1 hpos)
    rw [habs] at hx0 hn
    have hone : ε * (q.1 : ℝ) ≤ 1 := habs.symm.trans_le (abs_le.2 q.1.2)
    -- the distance from the centre of the cap, in the maximum norm
    obtain ⟨r, hr⟩ : ∃ r : ℝ, max (1 - ε * (q.1 : ℝ)) |(q.2.1 : ℝ)| = r := ⟨_, rfl⟩
    have hupper : r ≤ 5 / 8 := hr.symm.trans_le (max_le (by linarith) hy0)
    have hlower : 3 / 8 ≤ r := by
      by_contra! hsmall
      obtain ⟨hsx, hsy⟩ := max_lt_iff.1 (hr.trans_lt hsmall)
      exact hn ⟨by linarith, hsy⟩
    have hrpos : 0 < r := by linarith
    obtain ⟨s, hs, hsX, hsY⟩ := exists_capParam hrpos (sub_nonneg.2 hone) hr
    refine ⟨(s, r - 1 / 2), ⟨hs, by constructor <;> linarith⟩, ?_⟩
    simp only [cap, β, ContinuousMap.coe_mk, add_sub_cancel, hsX, hsY, sub_sub_cancel, hz,
      Prod.mk.injEq, and_true]
    rw [← mul_assoc, hsq, one_mul]
  · rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
    obtain ⟨hcap₀, hcap₁⟩ := capX_mem (abs_le.2 hs)
    have hcapY := abs_capY_le s
    have hr : 0 < 1 / 2 + w := by linarith [hw.1]
    have hxle : (1 / 2 + w) * capX s ≤ 5 / 8 := by nlinarith [hw.2]
    have hxpos : 0 ≤ (1 / 2 + w) * capX s := mul_nonneg hr.le hcap₀
    have hyle : |(1 / 2 + w) * capY s| ≤ 5 / 8 := by
      rw [abs_mul, abs_of_pos hr]
      nlinarith [hw.2]
    have hin : 0 ≤ 1 - (1 / 2 + w) * capX s := by linarith
    have habs : |ε * (1 - (1 / 2 + w) * capX s)| = 1 - (1 / 2 + w) * capX s := by
      rcases hε with rfl | rfl
      · rw [one_mul, abs_of_nonneg hin]
      · rw [neg_one_mul, abs_neg, abs_of_nonneg hin]
    have hxI : ε * (1 - (1 / 2 + w) * capX s) ∈ Icc (-1 : ℝ) 1 :=
      abs_le.1 (habs.trans_le (by linarith))
    have hyI : (1 / 2 + w) * capY s ∈ Icc (-1 : ℝ) 1 :=
      abs_le.1 (hyle.trans (by norm_num))
    refine ⟨(⟨_, hxI⟩, ⟨_, hyI⟩, ⟨0, by norm_num⟩),
      (hT _).2 ⟨⟨rfl, ?_, hyle, ?_⟩, ?_⟩, rfl⟩
    · change 3 / 8 ≤ |ε * _|
      rw [habs]
      linarith
    · rintro ⟨hfar, hnear⟩
      change 5 / 8 < |ε * _| at hfar
      change |(1 / 2 + w) * capY s| < 3 / 8 at hnear
      rw [habs] at hfar
      rw [abs_mul, abs_of_pos hr] at hnear
      have hmax : (1 / 2 + w) * max (capX s) |capY s| < 3 / 8 := by
        rw [mul_max_of_nonneg _ _ hr.le]
        exact max_lt (by linarith) hnear
      rw [max_capX_abs_capY, mul_one] at hmax
      linarith [hw.1]
    · change 0 ≤ ε * (ε * _)
      rw [← mul_assoc, hsq, one_mul]
      linarith

theorem image_rightCap :
    β '' rightCap = (fun y : ℝ × ℝ => cap 1 y.1 y.2) '' (Icc (-1) 1 ×ˢ widths) :=
  image_capStrip (Or.inl rfl) fun q => by simp [rightCap]

theorem image_leftCap :
    β '' leftCap = (fun y : ℝ × ℝ => cap (-1) y.1 y.2) '' (Icc (-1) 1 ×ˢ widths) :=
  image_capStrip (Or.inr rfl) fun q => by simp [leftCap]

theorem image_bandStrip {y₀ : ℝ} (hy₀ : |y₀| ≤ 1 / 2) {T : Set StandardBall}
    (hT : ∀ q, q ∈ T ↔ (q.2.2 : ℝ) = 0 ∧ |(q.2.1 : ℝ) - y₀| ≤ 1 / 8) :
    β '' T = (fun y : ℝ × ℝ => flat y.1 (y₀ + y.2)) '' (Icc (-1) 1 ×ˢ widths) := by
  obtain ⟨lo, hi⟩ := abs_le.1 hy₀
  refine image_β_eq ?_ ?_
  · intro q hq
    obtain ⟨hz, hw⟩ := (hT q).1 hq
    refine ⟨((q.1 : ℝ), (q.2.1 : ℝ) - y₀), ⟨q.1.2, abs_le.1 hw⟩, ?_⟩
    simp [flat, β, hz]
  · rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
    have hmem : y₀ + w ∈ Icc (-1 : ℝ) 1 := by constructor <;> linarith [hw.1, hw.2]
    refine ⟨(⟨s, hs⟩, ⟨y₀ + w, hmem⟩, ⟨0, by norm_num⟩), (hT _).2 ⟨rfl, abs_le.2 ?_⟩, rfl⟩
    simpa using hw

/-! ### Closed curves for the three links -/

/-- The open bands that the three links have in common outside the cube. -/
def returns : Set R3 :=
  {p | ∃ t ∈ Ioo (-1 : ℝ) 1, ∃ h, (|h - 1 / 2| ≤ 1 / 8 ∨ |h + 1 / 2| ≤ 1 / 8) ∧ ret t h = p}

/-- The band of the crossing link: over strip, return, under strip, return. -/
def crossQ (u w : ℝ) : R3 :=
  if u ≤ 1 then over (2 * u - 1) w
  else if u ≤ 2 then ret (3 - 2 * u) (1 / 2 + w)
  else if u ≤ 3 then under (2 * u - 5) w
  else ret (7 - 2 * u) (-1 / 2 + w)

/-- The band of the first smoothing: right cap, return, left cap, return. -/
def capsQ (u w : ℝ) : R3 :=
  if u ≤ 1 then cap 1 (1 - 2 * u) w
  else if u ≤ 2 then ret (3 - 2 * u) (-1 / 2 - w)
  else if u ≤ 3 then cap (-1) (2 * u - 5) w
  else ret (2 * u - 7) (1 / 2 + w)

/-- The least `y`-coordinate on each of the two components of the second smoothing. -/
def lev (j : Fin 2) : ℝ := if j = 0 then -5 / 8 else 3 / 8

theorem lev_zero : lev 0 = -5 / 8 := by simp [lev]

theorem lev_one : lev 1 = 3 / 8 := by
  rw [lev, if_neg (show (1 : Fin 2) ≠ 0 by decide)]

/-- The bands of the second smoothing: each is a flat band followed by its return. -/
def bandsQ (j : Fin 2) (u w : ℝ) : R3 :=
  if u ≤ 1 then flat (2 * u - 1) (lev j + 1 / 8 + w)
  else ret ((5 - 2 * u) / 3) (lev j + 1 / 8 + w)

theorem cap_one (ε w : ℝ) : cap ε 1 w = (ε, 1 / 2 + w, 0) := by
  norm_num [cap, capX, capY]

theorem cap_neg_one (ε w : ℝ) : cap ε (-1) w = (ε, -1 / 2 - w, 0) := by
  norm_num [cap, capX, capY]
  ring

theorem continuous_crossQ : Continuous fun y : ℝ × ℝ => crossQ y.1 y.2 := by
  have cOver : Continuous fun y : ℝ × ℝ => over (2 * y.1 - 1) y.2 := by
    unfold over; fun_prop
  have cUnder : Continuous fun y : ℝ × ℝ => under (2 * y.1 - 5) y.2 := by
    unfold under; fun_prop
  have cRet : Continuous fun y : ℝ × ℝ => ret (3 - 2 * y.1) (1 / 2 + y.2) := by
    unfold ret; fun_prop
  have cRet' : Continuous fun y : ℝ × ℝ => ret (7 - 2 * y.1) (-1 / 2 + y.2) := by
    unfold ret; fun_prop
  refine cOver.if_le (cRet.if_le (cUnder.if_le cRet' continuous_fst continuous_const
    fun y hy => ?_) continuous_fst continuous_const fun y hy => ?_)
    continuous_fst continuous_const fun y hy => ?_ <;>
  norm_num [hy, over, under, ret_one, ret_neg_one]

theorem continuous_capsQ : Continuous fun y : ℝ × ℝ => capsQ y.1 y.2 := by
  have cRight : Continuous fun y : ℝ × ℝ => cap 1 (1 - 2 * y.1) y.2 := by
    unfold cap capX capY; fun_prop
  have cLeft : Continuous fun y : ℝ × ℝ => cap (-1) (2 * y.1 - 5) y.2 := by
    unfold cap capX capY; fun_prop
  have cRet : Continuous fun y : ℝ × ℝ => ret (3 - 2 * y.1) (-1 / 2 - y.2) := by
    unfold ret; fun_prop
  have cRet' : Continuous fun y : ℝ × ℝ => ret (2 * y.1 - 7) (1 / 2 + y.2) := by
    unfold ret; fun_prop
  refine cRight.if_le (cRet.if_le (cLeft.if_le cRet' continuous_fst continuous_const
    fun y hy => ?_) continuous_fst continuous_const fun y hy => ?_)
    continuous_fst continuous_const fun y hy => ?_ <;>
  norm_num [hy, cap_one, cap_neg_one, ret_one, ret_neg_one]

theorem continuous_bandsQ (j : Fin 2) : Continuous fun y : ℝ × ℝ => bandsQ j y.1 y.2 := by
  have cFlat : Continuous fun y : ℝ × ℝ => flat (2 * y.1 - 1) (lev j + 1 / 8 + y.2) := by
    unfold flat; fun_prop
  have cRet : Continuous fun y : ℝ × ℝ => ret ((5 - 2 * y.1) / 3) (lev j + 1 / 8 + y.2) := by
    unfold ret; fun_prop
  refine cFlat.if_le cRet continuous_fst continuous_const fun y hy => ?_
  norm_num [hy, flat, ret_one]

theorem crossQ_cases {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 4) (w : ℝ) :
    (s ∈ Icc (0 : ℝ) 1 ∧ crossQ s w = over (2 * s - 1) w) ∨
    (s ∈ Ioo (1 : ℝ) 2 ∧ crossQ s w = ret (3 - 2 * s) (1 / 2 + w)) ∨
    (s ∈ Icc (2 : ℝ) 3 ∧ crossQ s w = under (2 * s - 5) w) ∨
    (s ∈ Ioo (3 : ℝ) 4 ∧ crossQ s w = ret (7 - 2 * s) (-1 / 2 + w)) := by
  unfold crossQ
  split_ifs with h1 h2 h3
  · left
    exact ⟨⟨hs.1, h1⟩, rfl⟩
  · obtain hlt | rfl := h2.lt_or_eq
    · right; left
      exact ⟨⟨not_le.1 h1, hlt⟩, rfl⟩
    · right; right; left
      exact ⟨⟨le_rfl, by norm_num⟩, by norm_num [ret_neg_one, under]⟩
  · right; right; left
    exact ⟨⟨(not_le.1 h2).le, h3⟩, rfl⟩
  · right; right; right
    exact ⟨⟨not_le.1 h3, hs.2⟩, rfl⟩

theorem capsQ_cases {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 4) (w : ℝ) :
    (s ∈ Icc (0 : ℝ) 1 ∧ capsQ s w = cap 1 (1 - 2 * s) w) ∨
    (s ∈ Ioo (1 : ℝ) 2 ∧ capsQ s w = ret (3 - 2 * s) (-1 / 2 - w)) ∨
    (s ∈ Icc (2 : ℝ) 3 ∧ capsQ s w = cap (-1) (2 * s - 5) w) ∨
    (s ∈ Ioo (3 : ℝ) 4 ∧ capsQ s w = ret (2 * s - 7) (1 / 2 + w)) := by
  unfold capsQ
  split_ifs with h1 h2 h3
  · left
    exact ⟨⟨hs.1, h1⟩, rfl⟩
  · obtain hlt | rfl := h2.lt_or_eq
    · right; left
      exact ⟨⟨not_le.1 h1, hlt⟩, rfl⟩
    · right; right; left
      exact ⟨⟨le_rfl, by norm_num⟩, by norm_num [ret_neg_one, cap_neg_one]⟩
  · right; right; left
    exact ⟨⟨(not_le.1 h2).le, h3⟩, rfl⟩
  · right; right; right
    exact ⟨⟨not_le.1 h3, hs.2⟩, rfl⟩

theorem bandsQ_cases (j : Fin 2) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 4) (w : ℝ) :
    (s ∈ Icc (0 : ℝ) 1 ∧ bandsQ j s w = flat (2 * s - 1) (lev j + 1 / 8 + w)) ∨
    (s ∈ Ioo (1 : ℝ) 4 ∧ bandsQ j s w = ret ((5 - 2 * s) / 3) (lev j + 1 / 8 + w)) := by
  unfold bandsQ
  split_ifs with h1
  · left
    exact ⟨⟨hs.1, h1⟩, rfl⟩
  · right
    exact ⟨⟨not_le.1 h1, hs.2⟩, rfl⟩

/-- The circuit that runs through the crossing and the two returns. -/
def crossCircuit : Circuit where
  n := 1
  q _ := crossQ
  cont := fun _ => continuous_crossQ.continuousOn
  closed := fun _ w => by
    norm_num [over, crossQ, ret_neg_one]
  inj := by
    rintro i j u hu v hv d r hd hr a ha b hb he
    refine ⟨Subsingleton.elim i j, ?_⟩
    -- the strips lie in the cone, the open returns do not
    have hO : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → ∀ y : ℝ, InCone (over (2 * t - 1) y) :=
      fun ht y => inCone_over (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩) y
    have hU : ∀ {t : ℝ}, t ∈ Icc (2 : ℝ) 3 → ∀ y : ℝ, InCone (under (2 * t - 5) y) :=
      fun ht y => inCone_under (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩) y
    have hR : ∀ {t : ℝ}, t ∈ Ioo (1 : ℝ) 2 → ∀ y : ℝ, ¬ InCone (ret (3 - 2 * t) y) :=
      fun ht y => not_inCone_ret ⟨by linarith [ht.2], by linarith [ht.1]⟩ y
    have hR' : ∀ {t : ℝ}, t ∈ Ioo (3 : ℝ) 4 → ∀ y : ℝ, ¬ InCone (ret (7 - 2 * t) y) :=
      fun ht y => not_inCone_ret ⟨by linarith [ht.2], by linarith [ht.1]⟩ y
    obtain ⟨d1, d2⟩ := abs_le.1 hd
    obtain ⟨r1, r2⟩ := abs_le.1 hr
    have hcone := inCone_iff_of_dil_eq ha hb he
    rcases crossQ_cases hu d with ⟨w, p⟩ | ⟨w, p⟩ | ⟨w, p⟩ | ⟨w, p⟩
    -- the first point is on the upper strip
    · rcases crossQ_cases hv r with ⟨w', p'⟩ | ⟨w', p'⟩ | ⟨w', p'⟩ | ⟨w', p'⟩ <;>
        rw [p, p'] at he hcone
      · obtain ⟨a1, a2, a3⟩ := over_inj ha hb he
        exact ⟨by linarith, by linarith, by linarith⟩
      · exact absurd (hcone.1 (hO w _)) (hR w' _)
      · exact absurd he (over_ne_under ha hb
          (abs_le.2 ⟨by linarith [w.1], by linarith [w.2]⟩)
          (abs_le.2 ⟨by linarith [w'.1], by linarith [w'.2]⟩) hd hr)
      · exact absurd (hcone.1 (hO w _)) (hR' w' _)
    -- the first point is on the first return
    · rcases crossQ_cases hv r with ⟨w', p'⟩ | ⟨w', p'⟩ | ⟨w', p'⟩ | ⟨w', p'⟩ <;>
        rw [p, p'] at he hcone
      · exact absurd (hcone.2 (hO w' _)) (hR w _)
      · obtain ⟨a1, a2, a3⟩ := ret_inj ha hb ⟨by linarith [w.2], by linarith [w.1]⟩
          ⟨by linarith [w'.2], by linarith [w'.1]⟩ he
        exact ⟨by linarith, by linarith, by linarith⟩
      · exact absurd (hcone.2 (hU w' _)) (hR w _)
      · linarith [(ret_inj ha hb ⟨by linarith [w.2], by linarith [w.1]⟩
          ⟨by linarith [w'.2], by linarith [w'.1]⟩ he).2.2]
    -- the first point is on the lower strip
    · rcases crossQ_cases hv r with ⟨w', p'⟩ | ⟨w', p'⟩ | ⟨w', p'⟩ | ⟨w', p'⟩ <;>
        rw [p, p'] at he hcone
      · exact absurd he.symm (over_ne_under hb ha
          (abs_le.2 ⟨by linarith [w'.1], by linarith [w'.2]⟩)
          (abs_le.2 ⟨by linarith [w.1], by linarith [w.2]⟩) hr hd)
      · exact absurd (hcone.1 (hU w _)) (hR w' _)
      · obtain ⟨a1, a2, a3⟩ := under_inj ha hb he
        exact ⟨by linarith, by linarith, by linarith⟩
      · exact absurd (hcone.1 (hU w _)) (hR' w' _)
    -- the first point is on the second return
    · rcases crossQ_cases hv r with ⟨w', p'⟩ | ⟨w', p'⟩ | ⟨w', p'⟩ | ⟨w', p'⟩ <;>
        rw [p, p'] at he hcone
      · exact absurd (hcone.2 (hO w' _)) (hR' w _)
      · linarith [(ret_inj ha hb ⟨by linarith [w.2], by linarith [w.1]⟩
          ⟨by linarith [w'.2], by linarith [w'.1]⟩ he).2.2]
      · exact absurd (hcone.2 (hU w' _)) (hR' w _)
      · obtain ⟨a1, a2, a3⟩ := ret_inj ha hb ⟨by linarith [w.2], by linarith [w.1]⟩
          ⟨by linarith [w'.2], by linarith [w'.1]⟩ he
        exact ⟨by linarith, by linarith, by linarith⟩

/-- The circuit that runs through the two caps and the two returns. -/
def capsCircuit : Circuit where
  n := 1
  q _ := capsQ
  cont := fun _ => continuous_capsQ.continuousOn
  closed := fun _ w => by
    norm_num [cap_one, capsQ, ret_one]
  inj := by
    rintro i j u hu v hv d r hd hr a ha b hb he
    refine ⟨Subsingleton.elim i j, ?_⟩
    -- the caps lie in the cone, the open returns do not
    have hA : ∀ {t y : ℝ}, t ∈ Icc (0 : ℝ) 1 → |y| ≤ 1 / 4 → InCone (cap 1 (1 - 2 * t) y) :=
      fun ht hy => inCone_cap (by simp) (abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩) hy
    have hB : ∀ {t y : ℝ}, t ∈ Icc (2 : ℝ) 3 → |y| ≤ 1 / 4 → InCone (cap (-1) (2 * t - 5) y) :=
      fun ht hy => inCone_cap (by simp) (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩) hy
    have hR : ∀ {t : ℝ}, t ∈ Ioo (1 : ℝ) 2 → ∀ y : ℝ, ¬ InCone (ret (3 - 2 * t) y) :=
      fun ht y => not_inCone_ret ⟨by linarith [ht.2], by linarith [ht.1]⟩ y
    have hR' : ∀ {t : ℝ}, t ∈ Ioo (3 : ℝ) 4 → ∀ y : ℝ, ¬ InCone (ret (2 * t - 7) y) :=
      fun ht y => not_inCone_ret ⟨by linarith [ht.1], by linarith [ht.2]⟩ y
    obtain ⟨d1, d2⟩ := abs_le.1 hd
    obtain ⟨r1, r2⟩ := abs_le.1 hr
    have hcone := inCone_iff_of_dil_eq ha hb he
    rcases capsQ_cases hu d with ⟨w, p⟩ | ⟨w, p⟩ | ⟨w, p⟩ | ⟨w, p⟩
    -- the first point is on the right cap
    · rcases capsQ_cases hv r with ⟨w', p'⟩ | ⟨w', p'⟩ | ⟨w', p'⟩ | ⟨w', p'⟩ <;>
        rw [p, p'] at he hcone
      · obtain ⟨a1, -, a2, a3⟩ := cap_inj (Or.inl rfl) (Or.inl rfl) ha hb
          (abs_le.2 ⟨by linarith [w.2], by linarith [w.1]⟩)
          (abs_le.2 ⟨by linarith [w'.2], by linarith [w'.1]⟩) hd hr he
        exact ⟨by linarith, by linarith, by linarith⟩
      · exact absurd (hcone.1 (hA w hd)) (hR w' _)
      · have clash := cap_inj (Or.inl rfl) (Or.inr rfl) ha hb
          (abs_le.2 ⟨by linarith [w.2], by linarith [w.1]⟩)
          (abs_le.2 ⟨by linarith [w'.1], by linarith [w'.2]⟩) hd hr he
        linarith [clash.2.1]
      · exact absurd (hcone.1 (hA w hd)) (hR' w' _)
    -- the first point is on the first return
    · rcases capsQ_cases hv r with ⟨w', p'⟩ | ⟨w', p'⟩ | ⟨w', p'⟩ | ⟨w', p'⟩ <;>
        rw [p, p'] at he hcone
      · exact absurd (hcone.2 (hA w' hr)) (hR w _)
      · obtain ⟨a1, a2, a3⟩ := ret_inj ha hb ⟨by linarith [w.2], by linarith [w.1]⟩
          ⟨by linarith [w'.2], by linarith [w'.1]⟩ he
        exact ⟨by linarith, by linarith, by linarith⟩
      · exact absurd (hcone.2 (hB w' hr)) (hR w _)
      · linarith [(ret_inj ha hb ⟨by linarith [w.2], by linarith [w.1]⟩
          ⟨by linarith [w'.1], by linarith [w'.2]⟩ he).2.2]
    -- the first point is on the left cap
    · rcases capsQ_cases hv r with ⟨w', p'⟩ | ⟨w', p'⟩ | ⟨w', p'⟩ | ⟨w', p'⟩ <;>
        rw [p, p'] at he hcone
      · have clash := cap_inj (Or.inr rfl) (Or.inl rfl) ha hb
          (abs_le.2 ⟨by linarith [w.1], by linarith [w.2]⟩)
          (abs_le.2 ⟨by linarith [w'.2], by linarith [w'.1]⟩) hd hr he
        linarith [clash.2.1]
      · exact absurd (hcone.1 (hB w hd)) (hR w' _)
      · obtain ⟨a1, -, a2, a3⟩ := cap_inj (Or.inr rfl) (Or.inr rfl) ha hb
          (abs_le.2 ⟨by linarith [w.1], by linarith [w.2]⟩)
          (abs_le.2 ⟨by linarith [w'.1], by linarith [w'.2]⟩) hd hr he
        exact ⟨by linarith, by linarith, by linarith⟩
      · exact absurd (hcone.1 (hB w hd)) (hR' w' _)
    -- the first point is on the second return
    · rcases capsQ_cases hv r with ⟨w', p'⟩ | ⟨w', p'⟩ | ⟨w', p'⟩ | ⟨w', p'⟩ <;>
        rw [p, p'] at he hcone
      · exact absurd (hcone.2 (hA w' hr)) (hR' w _)
      · linarith [(ret_inj ha hb ⟨by linarith [w.1], by linarith [w.2]⟩
          ⟨by linarith [w'.2], by linarith [w'.1]⟩ he).2.2]
      · exact absurd (hcone.2 (hB w' hr)) (hR' w _)
      · obtain ⟨a1, a2, a3⟩ := ret_inj ha hb ⟨by linarith [w.1], by linarith [w.2]⟩
          ⟨by linarith [w'.1], by linarith [w'.2]⟩ he
        exact ⟨by linarith, by linarith, by linarith⟩

theorem lev_inj {j k : Fin 2} {r s : ℝ}
    (hr : |r| ≤ 1 / 4) (hs : |s| ≤ 1 / 4)
    (hsum : lev j + 1 / 8 + r = lev k + 1 / 8 + s) :
    j = k ∧ r = s := by
  have two : ∀ m : Fin 2, m = 0 ∨ m = 1 := by decide
  obtain ⟨r1, r2⟩ := abs_le.1 hr
  obtain ⟨s1, s2⟩ := abs_le.1 hs
  rcases two j with rfl | rfl <;> rcases two k with rfl | rfl <;>
    simp only [lev_zero, lev_one] at hsum
  · exact ⟨rfl, by linarith⟩
  · exfalso
    linarith
  · exfalso
    linarith
  · exact ⟨rfl, by linarith⟩

/-- The two circuits that each consist of a flat band and a return. -/
def bandsCircuit : Circuit where
  n := 2
  q := bandsQ
  cont := fun k => (continuous_bandsQ k).continuousOn
  closed := fun _ w => by
    norm_num [flat, bandsQ, ret_neg_one]
  inj := by
    rintro i j u hu v hv d r hd hr a ha b hb he
    have hcone := inCone_iff_of_dil_eq ha hb he
    rcases bandsQ_cases i hu d with ⟨w, p⟩ | ⟨w, p⟩ <;>
      rcases bandsQ_cases j hv r with ⟨w', p'⟩ | ⟨w', p'⟩ <;>
      rw [p, p'] at he hcone
    · simp only [flat, dil, sub_zero, mul_one, sub_right_inj, Prod.mk.injEq] at he
      obtain ⟨hx, hy, rfl⟩ := he
      obtain ⟨rfl, rfl⟩ := lev_inj hd hr hy
      have ha0 : a ≠ 0 := by linarith [ha.1]
      have hs := mul_left_cancel₀ ha0 hx
      exact ⟨rfl, by linarith, rfl, rfl⟩
    · exact absurd (hcone.1 (inCone_flat (abs_le.2 ⟨by linarith [w.1], by linarith [w.2]⟩) _))
        (not_inCone_ret ⟨by linarith [w'.2], by linarith [w'.1]⟩ _)
    · exact absurd (hcone.2 (inCone_flat (abs_le.2 ⟨by linarith [w'.1], by linarith [w'.2]⟩) _))
        (not_inCone_ret ⟨by linarith [w.2], by linarith [w.1]⟩ _)
    · obtain ⟨rfl, hs, hy⟩ := ret_inj ha hb ⟨by linarith [w.2], by linarith [w.1]⟩
        ⟨by linarith [w'.2], by linarith [w'.1]⟩ he
      obtain ⟨rfl, rfl⟩ := lev_inj hd hr hy
      exact ⟨rfl, by linarith, rfl, rfl⟩

/-- The knot that contains the crossing. -/
def LxFull : FramedLink R3 ∅ :=
  crossCircuit.link

/-- The knot obtained by the first smoothing. -/
def La : FramedLink R3 ∅ :=
  capsCircuit.link

/-- The link obtained by the second smoothing; it has two components. -/
def Lb : FramedLink R3 ∅ :=
  bandsCircuit.link

/-- On the second smoothing the `y`-coordinate depends only on the component and the width. -/
theorem Lb_apply_snd (k : Fin 2) (ζ : Circle) (s : unitInterval) :
    (Lb.toFun (k, ζ, s)).2.1 = lev k + (s : ℝ) / 4 := by
  have val : Lb.toFun (k, ζ, s) = _ := bandsCircuit.link_apply k ζ s
  rw [val]
  simp only [bandsCircuit, bandsQ]
  split_ifs
  all_goals
    simp only [flat, ret]
    ring

theorem crossQ_mem_iff {s r : ℝ} (hs : s ∈ Ico (0 : ℝ) 4) (hr : r ∈ widths) :
    crossQ s r ∈ range β ↔ s ∈ Icc (0 : ℝ) 1 ∨ s ∈ Icc (2 : ℝ) 3 := by
  rcases crossQ_cases hs r with ⟨w, e⟩ | ⟨w, e⟩ | ⟨w, e⟩ | ⟨w, e⟩ <;> rw [e]
  · refine iff_of_true (image_subset_range β overStrip ?_) (Or.inl w)
    rw [image_overStrip]
    exact ⟨(2 * s - 1, r), ⟨⟨by linarith [w.1], by linarith [w.2]⟩, hr⟩, rfl⟩
  · refine iff_of_false (ret_notMem_range_β ⟨by linarith [w.2], by linarith [w.1]⟩ _) ?_
    rintro (h | h) <;> linarith [w.1, w.2, h.1, h.2]
  · refine iff_of_true (image_subset_range β underStrip ?_) (Or.inr w)
    rw [image_underStrip]
    exact ⟨(2 * s - 5, r), ⟨⟨by linarith [w.1], by linarith [w.2]⟩, hr⟩, rfl⟩
  · refine iff_of_false (ret_notMem_range_β ⟨by linarith [w.2], by linarith [w.1]⟩ _) ?_
    rintro (h | h) <;> linarith [w.1, w.2, h.1, h.2]

theorem capsQ_mem_iff {s r : ℝ} (hs : s ∈ Ico (0 : ℝ) 4) (hr : r ∈ widths) :
    capsQ s r ∈ range β ↔ s ∈ Icc (0 : ℝ) 1 ∨ s ∈ Icc (2 : ℝ) 3 := by
  rcases capsQ_cases hs r with ⟨w, e⟩ | ⟨w, e⟩ | ⟨w, e⟩ | ⟨w, e⟩ <;> rw [e]
  · refine iff_of_true (image_subset_range β rightCap ?_) (Or.inl w)
    rw [image_rightCap]
    exact ⟨(1 - 2 * s, r), ⟨⟨by linarith [w.2], by linarith [w.1]⟩, hr⟩, rfl⟩
  · refine iff_of_false (ret_notMem_range_β ⟨by linarith [w.2], by linarith [w.1]⟩ _) ?_
    rintro (h | h) <;> linarith [w.1, w.2, h.1, h.2]
  · refine iff_of_true (image_subset_range β leftCap ?_) (Or.inr w)
    rw [image_leftCap]
    exact ⟨(2 * s - 5, r), ⟨⟨by linarith [w.1], by linarith [w.2]⟩, hr⟩, rfl⟩
  · refine iff_of_false (ret_notMem_range_β ⟨by linarith [w.1], by linarith [w.2]⟩ _) ?_
    rintro (h | h) <;> linarith [w.1, w.2, h.1, h.2]

theorem bandsQ_mem_iff (k : Fin 2) {s r : ℝ} (hs : s ∈ Ico (0 : ℝ) 4) (hr : r ∈ widths) :
    bandsQ k s r ∈ range β ↔ s ∈ Icc (0 : ℝ) 1 := by
  rcases bandsQ_cases k hs r with ⟨w, e⟩ | ⟨w, e⟩
  · rw [e]
    refine iff_of_true ((mem_range_β _).2 ⟨⟨?_, ?_⟩, ?_, by norm_num [flat]⟩) w
    · simp only [flat]
      linarith [w.1]
    · simp only [flat]
      linarith [w.2]
    · fin_cases k <;>
        norm_num [lev, flat] <;>
        constructor <;>
        linarith [hr.1, hr.2]
  · rw [e]
    refine iff_of_false (ret_notMem_range_β ⟨by linarith [w.2], by linarith [w.1]⟩ _) ?_
    intro h
    linarith [h.2, w.1]

theorem LxFull_fibreClause :
    LxFull.FibreClause β
      overStrip endSW endNE
      underStrip endNW endSE := by
  -- the four ends of the strips
  have hSW : ∀ r, crossQ 0 r = (-1, -1 / 2 + r, 0) := fun r => by norm_num [crossQ, over]
  have hNE : ∀ r, crossQ (0 + 1) r = (1, 1 / 2 + r, 0) := fun r => by norm_num [crossQ, over]
  have hNW : ∀ r, crossQ 2 r = (-1, 1 / 2 + r, 0) := fun r => by
    norm_num [crossQ, ret_neg_one]
  have hSE : ∀ r, crossQ (2 + 1) r = (1, -1 / 2 + r, 0) := fun r => by
    norm_num [crossQ, under]
  have three : (2 : ℝ) + 1 = 3 := by norm_num
  refine crossCircuit.fibreClause
    (a₁ := 0) (i₁ := (0 : Fin 1))
    (a₂ := 2) (i₂ := (0 : Fin 1))
    le_rfl zero_le_two zero_le_two le_rfl
    ?_ ?_ ?_ ?_ (.inl ⟨?_, ?_⟩) (.inl ⟨?_, ?_⟩)
  · exact .inr (.inl (by norm_num))
  · intro k s hs r hr
    rw [show k = (0 : Fin 1) from Subsingleton.elim (α := Fin 1) _ _]
    refine (crossQ_mem_iff hs hr).trans ?_
    rw [three, zero_add]
    constructor
    · rintro (h | h)
      exacts [Or.inl ⟨rfl, h⟩, Or.inr ⟨rfl, h⟩]
    · rintro (h | h)
      exacts [Or.inl h.2, Or.inr h.2]
  · refine (image_piece over (g := crossQ) _ (image_forward 0) fun s hs r => ?_).trans
      image_overStrip.symm
    norm_num at hs ⊢
    simp [crossQ, hs.2]
  · refine (image_piece under (g := crossQ) _ (image_forward 2) fun s hs r => ?_).trans
      image_underStrip.symm
    have hs4 : s ∈ Ico (0 : ℝ) 4 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rcases crossQ_cases hs4 r with ⟨w, p⟩ | ⟨w, p⟩ | ⟨-, p⟩ | ⟨w, p⟩
    · exfalso
      linarith [w.2, hs.1]
    · exfalso
      linarith [w.2, hs.1]
    · rw [p]
      norm_num
    · exfalso
      linarith [w.1, hs.2]
  · rw [image_endSW]
    exact image_congr fun r _ => hSW r
  · rw [image_endNE]
    exact image_congr fun r _ => hNE r
  · rw [image_endNW]
    exact image_congr fun r _ => hNW r
  · rw [image_endSE]
    exact image_congr fun r _ => hSE r

theorem La_fibreClause :
    La.FibreClause β
      leftCap endSW endNW
      rightCap endSE endNE := by
  -- the four ends of the caps; the lower two are traversed with reversed width
  have hNE : ∀ r, capsQ 0 r = (1, 1 / 2 + r, 0) := fun r => by norm_num [capsQ, cap_one]
  have hSE : ∀ r, capsQ (0 + 1) r = (1, -1 / 2 + -r, 0) := by
    intro r
    norm_num [cap_neg_one, capsQ]
    ring
  have hSW : ∀ r, capsQ 2 r = (-1, -1 / 2 + -r, 0) := by
    intro r
    norm_num [ret_neg_one, capsQ]
    ring
  have hNW : ∀ r, capsQ (2 + 1) r = (-1, 1 / 2 + r, 0) := fun r => by
    norm_num [capsQ, cap_one]
  have three : (2 : ℝ) + 1 = 3 := by norm_num
  refine capsCircuit.fibreClause
    (a₁ := 2) (i₁ := (0 : Fin 1))
    (a₂ := 0) (i₂ := (0 : Fin 1))
    zero_le_two le_rfl le_rfl zero_le_two
    ?_ ?_ ?_ ?_ (.inl ⟨?_, ?_⟩) (.inr ⟨?_, ?_⟩)
  · exact .inr (.inr (by norm_num))
  · intro k s hs r hr
    rw [show k = (0 : Fin 1) from Subsingleton.elim (α := Fin 1) _ _]
    refine (capsQ_mem_iff hs hr).trans ?_
    rw [three, zero_add]
    constructor
    · rintro (h | h)
      exacts [Or.inr ⟨rfl, h⟩, Or.inl ⟨rfl, h⟩]
    · rintro (h | h)
      exacts [Or.inr h.2, Or.inl h.2]
  · refine (image_piece (cap (-1)) (g := capsQ) _ (image_forward 2) fun s hs r => ?_).trans
      image_leftCap.symm
    have hs4 : s ∈ Ico (0 : ℝ) 4 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rcases capsQ_cases hs4 r with ⟨w, p⟩ | ⟨w, p⟩ | ⟨-, p⟩ | ⟨w, p⟩
    · exfalso
      linarith [w.2, hs.1]
    · exfalso
      linarith [w.2, hs.1]
    · rw [p]
      norm_num
    · exfalso
      linarith [w.1, hs.2]
  · refine (image_piece (cap 1) (g := capsQ) _ (image_backward 0) fun s hs r => ?_).trans
      image_rightCap.symm
    norm_num at hs ⊢
    simp [capsQ, hs.2]
  · rw [image_endSW, ← image_neg_widths fun r => ((-1, -1 / 2 + r, 0) : R3)]
    exact image_congr fun r _ => hSW r
  · rw [image_endNW]
    exact image_congr fun r _ => hNW r
  · rw [image_endNE]
    exact image_congr fun r _ => hNE r
  · rw [image_endSE, ← image_neg_widths fun r => ((1, -1 / 2 + r, 0) : R3)]
    exact image_congr fun r _ => hSE r

theorem Lb_fibreClause :
    Lb.FibreClause β
      bottomBand endSW endSE
      topBand endNW endNE := by
  have two : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
  -- the two ends of either band
  have left : ∀ k : Fin 2, ∀ r, bandsQ k 0 r = (-1, lev k + 1 / 8 + r, 0) := fun k r => by
    norm_num [bandsQ, flat]
  have right : ∀ k : Fin 2, ∀ r, bandsQ k (0 + 1) r = (1, lev k + 1 / 8 + r, 0) := fun k r => by
    norm_num [bandsQ, flat]
  have hSW : ∀ r, bandsQ 0 0 r = (-1, -1 / 2 + r, 0) := fun r =>
    (left 0 r).trans (by norm_num [lev_zero])
  have hSE : ∀ r, bandsQ 0 (0 + 1) r = (1, -1 / 2 + r, 0) := fun r =>
    (right 0 r).trans (by norm_num [lev_zero])
  have hNW : ∀ r, bandsQ 1 0 r = (-1, 1 / 2 + r, 0) := fun r =>
    (left 1 r).trans (by norm_num [lev_one])
  have hNE : ∀ r, bandsQ 1 (0 + 1) r = (1, 1 / 2 + r, 0) := fun r =>
    (right 1 r).trans (by norm_num [lev_one])
  refine bandsCircuit.fibreClause
    (a₁ := 0) (i₁ := (0 : Fin 2))
    (a₂ := 0) (i₂ := (1 : Fin 2))
    le_rfl zero_le_two le_rfl zero_le_two
    (Or.inl (show (0 : Fin 2) ≠ 1 by decide))
    ?_ ?_ ?_ (Or.inl ⟨?_, ?_⟩) (Or.inl ⟨?_, ?_⟩)
  · intro k s hs r hr
    refine (bandsQ_mem_iff k hs hr).trans ?_
    rw [zero_add, ← or_and_right]
    exact (and_iff_right (two k)).symm
  · refine (image_piece (fun a b => flat a (-1 / 2 + b)) (g := bandsQ 0) _ (image_forward 0)
      fun s hs r => ?_).trans
      (image_bandStrip (by norm_num [abs_le])
        fun x => by simp [bottomBand, neg_div]).symm
    norm_num at hs ⊢
    simp [bandsQ, hs.2, lev_zero]
    norm_num
  · refine (image_piece (fun a b => flat a (1 / 2 + b)) (g := bandsQ 1) _ (image_forward 0)
      fun s hs r => ?_).trans
      (image_bandStrip (by norm_num [abs_le])
        fun x => Iff.rfl).symm
    norm_num at hs ⊢
    simp [bandsQ, hs.2, lev_one]
    norm_num
  · rw [image_endSW]
    exact image_congr fun r _ => hSW r
  · rw [image_endSE]
    exact image_congr fun r _ => hSE r
  · rw [image_endNW]
    exact image_congr fun r _ => hNW r
  · rw [image_endNE]
    exact image_congr fun r _ => hNE r

theorem La_preimage_ribbon :
    β ⁻¹' La.ribbon = aSmoothingRibbon :=
  (preimage_ribbon_of_fibreClause isEmbedding_β.injective La_fibreClause).trans
    aSmoothingRibbon_eq.symm

theorem Lb_preimage_ribbon :
    β ⁻¹' Lb.ribbon = bSmoothingRibbon := by
  rw [bSmoothingRibbon_eq]
  exact preimage_ribbon_of_fibreClause isEmbedding_β.injective Lb_fibreClause

theorem mem_returns_height {v : ℝ}
    (hv : |v - 1 / 2| ≤ 1 / 8 ∨ |v + 1 / 2| ≤ 1 / 8) :
    (∃ r ∈ widths, v = 1 / 2 + r) ∨ ∃ r ∈ widths, v = -1 / 2 + r := by
  rcases hv with near | near
  · refine Or.inl ⟨v - 1 / 2, abs_le.1 near, ?_⟩
    ring
  · refine Or.inr ⟨v + 1 / 2, abs_le.1 near, ?_⟩
    ring

theorem height_top {r : ℝ} (hr : r ∈ widths) :
    |1 / 2 + r - 1 / 2| ≤ 1 / 8 :=
  abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩

theorem height_bot {r : ℝ} (hr : r ∈ widths) :
    |-1 / 2 + r + 1 / 2| ≤ 1 / 8 :=
  abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩

theorem LxFull_off_ball :
    LxFull.ribbon \ range β = returns := by
  ext x
  constructor
  · rintro ⟨hx, off⟩
    obtain ⟨k, s, hs, r, hr, rfl⟩ := crossCircuit.mem_ribbon.1 hx
    rcases crossQ_cases hs r with ⟨m, -⟩ | ⟨m, e⟩ | ⟨m, -⟩ | ⟨m, e⟩
    · exact absurd ((crossQ_mem_iff hs hr).2 (Or.inl m)) off
    · exact ⟨3 - 2 * s, ⟨by linarith [m.2], by linarith [m.1]⟩, _,
        Or.inl (height_top hr), e.symm⟩
    · exact absurd ((crossQ_mem_iff hs hr).2 (Or.inr m)) off
    · exact ⟨7 - 2 * s, ⟨by linarith [m.2], by linarith [m.1]⟩, _,
        Or.inr (height_bot hr), e.symm⟩
  · rintro ⟨w, hw, v, hv, rfl⟩
    refine ⟨crossCircuit.mem_ribbon.2 ?_, ret_notMem_range_β hw v⟩
    rcases mem_returns_height hv with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    · refine ⟨(0 : Fin 1), (3 - w) / 2,
        ⟨by linarith [hw.2], by linarith [hw.1]⟩, r, hr, ?_⟩
      change crossQ _ r = _
      rw [crossQ, if_neg (by linarith [hw.1, hw.2]), if_pos (by linarith [hw.1, hw.2])]
      congr 1
      ring
    · refine ⟨(0 : Fin 1), (7 - w) / 2,
        ⟨by linarith [hw.2], by linarith [hw.1]⟩, r, hr, ?_⟩
      change crossQ _ r = _
      rw [crossQ, if_neg (by linarith [hw.1, hw.2]), if_neg (by linarith [hw.1, hw.2]),
        if_neg (by linarith [hw.1, hw.2])]
      congr 1
      ring

theorem La_off_ball :
    La.ribbon \ range β = returns := by
  ext x
  constructor
  · rintro ⟨hx, off⟩
    obtain ⟨k, s, hs, r, hr, rfl⟩ := capsCircuit.mem_ribbon.1 hx
    rcases capsQ_cases hs r with ⟨m, -⟩ | ⟨m, e⟩ | ⟨m, -⟩ | ⟨m, e⟩
    · exact absurd ((capsQ_mem_iff hs hr).2 (Or.inl m)) off
    · exact ⟨3 - 2 * s, ⟨by linarith [m.2], by linarith [m.1]⟩, _,
        Or.inr (abs_le.2 ⟨by linarith [hr.2], by linarith [hr.1]⟩), e.symm⟩
    · exact absurd ((capsQ_mem_iff hs hr).2 (Or.inr m)) off
    · exact ⟨2 * s - 7, ⟨by linarith [m.1], by linarith [m.2]⟩, _,
        Or.inl (height_top hr), e.symm⟩
  · rintro ⟨w, hw, v, hv, rfl⟩
    refine ⟨capsCircuit.mem_ribbon.2 ?_, ret_notMem_range_β hw v⟩
    rcases mem_returns_height hv with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    · refine ⟨(0 : Fin 1), (w + 7) / 2,
        ⟨by linarith [hw.1], by linarith [hw.2]⟩, r, hr, ?_⟩
      change capsQ _ r = _
      rw [capsQ, if_neg (by linarith [hw.1, hw.2]), if_neg (by linarith [hw.1, hw.2]),
        if_neg (by linarith [hw.1, hw.2])]
      congr 1
      ring
    · refine ⟨(0 : Fin 1), (3 - w) / 2,
        ⟨by linarith [hw.2], by linarith [hw.1]⟩, -r,
        ⟨by linarith [hr.2], by linarith [hr.1]⟩, ?_⟩
      change capsQ _ (-r) = _
      rw [capsQ, if_neg (by linarith [hw.1, hw.2]), if_pos (by linarith [hw.1, hw.2])]
      congr 1 <;> ring

theorem Lb_off_ball :
    Lb.ribbon \ range β = returns := by
  have two : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
  ext x
  constructor
  · rintro ⟨hx, off⟩
    obtain ⟨k, s, hs, r, hr, rfl⟩ := bandsCircuit.mem_ribbon.1 hx
    rcases bandsQ_cases k hs r with ⟨m, -⟩ | ⟨m, e⟩
    · exact absurd ((bandsQ_mem_iff k hs hr).2 m) off
    · refine ⟨(5 - 2 * s) / 3, ⟨by linarith [m.2], by linarith [m.1]⟩, _, ?_, e.symm⟩
      rcases two k with rfl | rfl
      · exact Or.inr (abs_le.2 (by rw [lev_zero]; constructor <;> linarith [hr.1, hr.2]))
      · exact Or.inl (abs_le.2 (by rw [lev_one]; constructor <;> linarith [hr.1, hr.2]))
  · rintro ⟨w, hw, v, hv, rfl⟩
    refine ⟨bandsCircuit.mem_ribbon.2 ?_, ret_notMem_range_β hw v⟩
    rcases mem_returns_height hv with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    · refine ⟨(1 : Fin 2), (5 - 3 * w) / 2,
        ⟨by linarith [hw.2], by linarith [hw.1]⟩, r, hr, ?_⟩
      change bandsQ 1 _ r = _
      rw [bandsQ, if_neg (by linarith [hw.1, hw.2]), lev_one]
      congr 1 <;> ring
    · refine ⟨(0 : Fin 2), (5 - 3 * w) / 2,
        ⟨by linarith [hw.2], by linarith [hw.1]⟩, r, hr, ?_⟩
      change bandsQ 0 _ r = _
      rw [bandsQ, if_neg (by linarith [hw.1, hw.2]), lev_zero]
      congr 1 <;> ring

/-- Summary of the triple: the numbers of components are `1`, `1` and `2`, all three ribbons agree
with the returns off the cube, and in the cube they are the crossing and its two smoothings. -/
theorem honest_triple_facts :
    LxFull.n = 1 ∧
      La.n = 1 ∧
      Lb.n = 2 ∧
      LxFull.ribbon \ range β = returns ∧
      La.ribbon \ range β = returns ∧
      Lb.ribbon \ range β = returns ∧
      β ⁻¹' LxFull.ribbon = crossingRibbon ∧
      β ⁻¹' La.ribbon = aSmoothingRibbon ∧
      β ⁻¹' Lb.ribbon = bSmoothingRibbon := by
  have inside : β ⁻¹' LxFull.ribbon = crossingRibbon :=
    (preimage_ribbon_of_fibreClause isEmbedding_β.injective LxFull_fibreClause).trans
      crossingRibbon_eq.symm
  exact ⟨rfl, rfl, rfl, LxFull_off_ball, La_off_ball, Lb_off_ball, inside, La_preimage_ribbon,
    Lb_preimage_ribbon⟩

/-! ### Orientation of the cube in space -/

/-- The real vector space `ℝ × ℝ × ℝ` is three-dimensional. -/
theorem finrank_R3 :
    Module.finrank ℝ R3 = 3 :=
  Fact.out

/-- Transporting an orientation along the inverse of a bijection of index sets, and then along the
bijection itself, gives the orientation back. -/
theorem orientation_reindex_reindex_symm
    {W : Type*} [AddCommGroup W] [Module ℝ W] {κ κ' : Type*}
    (f : κ ≃ κ') (u : Orientation ℝ W κ') :
    Orientation.reindex ℝ W f (Orientation.reindex ℝ W f.symm u) = u := by
  rw [← Orientation.reindex_symm]
  exact (Orientation.reindex ℝ W f).apply_symm_apply u

/-- The constant orientation of `ℝ³` which restricts to the standard orientation of the cube. -/
def stdOrientation :
    ManifoldOrientation 𝓘(ℝ, R3) R3 where
  toFun := fun _ =>
    Orientation.reindex ℝ R3
      (finCongr finrank_R3).symm StandardBall.orientation
  eventually_det_pos := fun _ => Filter.Eventually.of_forall fun _ b c hb hc => by
    rw [extChartAt_model_space_eq_id]
    rw [PartialEquiv.refl_coe, mfderiv_id]
    exact (b.orientation_eq_iff_det_pos c).1 (hb.trans hc.symm)

/-- Every preferred chart of `ℝ³` sends a point to itself. -/
theorem extChartAt_R3_apply (p q : R3) :
    extChartAt 𝓘(ℝ, R3) p q = q := by
  rw [extChartAt_model_space_eq_id]
  rfl

/-- With the orientation above, the cube sits in `ℝ³` as an oriented ball; the identity of `ℝ³`
serves as the extension of its inclusion. -/
theorem isOrientedBallChart_β :
    IsOrientedBallChart 𝓘(ℝ, R3) stdOrientation β := by
  refine ⟨inferInstance, univ, id, isOpen_univ, fun _ => trivial, contMDiffOn_id, injOn_id _,
    fun _ _ => ⟨ContinuousLinearEquiv.refl ℝ _, ?_, ?_⟩, fun _ => rfl⟩
  · simp only [id, extChartAt_R3_apply]
    simp only [fderiv_fun_id]
    rfl
  · exact (DFunLike.congr_fun (Orientation.map_refl (M := R3) (R := ℝ) (Fin 3))
      StandardBall.orientation).trans
      (orientation_reindex_reindex_symm (finCongr finrank_R3) _).symm

end Canon.Skein.HonestPort

namespace Canon.Skein.It64

open Canon.Skein.HonestPort

/-- Dilations provide a collar of the crossing link. -/
theorem LxFull_interiorTame :
    HonestPort.LxFull.InteriorTame :=
  crossCircuit.interiorTame

/-- Dilations provide a collar of the first smoothing. -/
theorem La_interiorTame :
    HonestPort.La.InteriorTame :=
  capsCircuit.interiorTame

/-- Dilations provide a collar of the second smoothing. -/
theorem Lb_interiorTame :
    HonestPort.Lb.InteriorTame :=
  bandsCircuit.interiorTame

end Canon.Skein.It64
