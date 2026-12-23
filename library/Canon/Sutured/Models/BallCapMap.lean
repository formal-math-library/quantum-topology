import Canon.Sutured.Models.BallInteriorMaps
import Canon.Sutured.Models.BallMeridian
import Canon.Sutured.Models.BallCornerBand

/-!
# The ball onto one side of the meridian disc

The product neighbourhood of width one of the meridian disc is the slab `|q₀| < m` with
`m² = 1/33`.  The ball maps homeomorphically onto the cap `m ≤ q₀` beside it by a map that scales
the coordinates `q₁`, `q₂` uniformly and is smooth with positive Jacobian inside.

## Main definitions

* `Sutured.Test.meridianCut`: the number `m`.
* `Sutured.Test.capMap`: the map onto the cap.
-/

open scoped Manifold ContDiff Topology
open Module Set Manifold

noncomputable section

namespace Sutured.Test

/-- The first coordinate of the side of the neighbourhood of width one of the meridian disc. -/
def meridianCut : ℝ := bandHeight (meridianWidth 1)

theorem sq_meridianCut : meridianCut ^ 2 = 1 / 33 := by
  have h : meridianWidth 1 ^ 2 = 1 / 32 := by
    rw [meridianWidth, div_pow, sq_bandHeight]; norm_num
  rw [meridianCut, sq_bandHeight, h]; norm_num

theorem meridianCut_pos : 0 < meridianCut := by
  have h : 0 < meridianWidth 1 :=
    div_pos (bandHeight_zero ▸ bandHeight_lt_iff.2 one_pos) (by norm_num)
  exact bandHeight_zero ▸ bandHeight_lt_iff.2 h

theorem strictMono_meridianWidth : StrictMono meridianWidth := fun _ _ h =>
  div_lt_div_of_pos_right (bandHeight_lt_iff.2 h) (by norm_num)

theorem val_meridianMap_zero (p : ClosedBall 2 × ℝ) :
    (meridianMap p).val 0 = bandHeight (meridianWidth p.2) := by
  simp [meridianMap, axisCycle_apply, slicePoint, bandHeight, div_eq_inv_mul]

/-- The neighbourhood over a set of times, by the first coordinate. -/
theorem meridianMap_image (T : Set ℝ) :
    meridianMap '' {p | p.2 ∈ T} = {q | ∃ t ∈ T, q.val 0 = bandHeight (meridianWidth t)} := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.2, hp, val_meridianMap_zero p⟩
  · rintro ⟨t, ht, hq⟩
    set v := axisCycle.symm q.val
    have hv : v 2 = q.val 0 := by
      have := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 0)
        ((axisCycle_apply v).symm.trans (axisCycle.apply_symm_apply q.val))
      simpa using this
    have h2 : v 2 ^ 2 < 1 := by
      have := abs_lt.1 (abs_bandHeight_lt_one (meridianWidth t))
      rw [hv, hq]; nlinarith
    have hk : (sliceBack v).2 = meridianWidth t := by
      have h := slicePoint_apply_two (sliceBack v)
      rw [slicePoint_sliceBack h2, hv, hq, bandHeight] at h
      exact (strictMono_heightFun.injective h).symm
    have hy : ‖(sliceBack v).1‖ ≤ 1 :=
      norm_sliceBack_le h2 ((LinearIsometryEquiv.norm_map _ _).trans_le q.norm_val_le)
    refine ⟨(ClosedBall.mk (unbend (sliceBack v).1 (meridianWidth t))
      (norm_unbend_le hy (sq_meridianWidth_lt t)), t), ht, ClosedBall.ext ?_⟩
    simp [meridianMap, bend_unbend hy (sq_meridianWidth_lt t)]
    rw [show ((sliceBack v).1, meridianWidth t) = sliceBack v from Prod.ext rfl hk.symm,
      slicePoint_sliceBack h2]
    exact axisCycle.apply_symm_apply q.val

/-- The stretch of the horizontal coordinates. -/
def capScale : ℝ := Real.sqrt (32 / 33)

theorem sq_capScale : capScale ^ 2 = 32 / 33 := Real.sq_sqrt (by norm_num)

theorem capScale_pos : 0 < capScale := by unfold capScale; positivity

/-- The ratio of the thicknesses of the two caps over a point. -/
def stretchGain (y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  40 / 33 * (Real.sqrt (1 - axisSq y) + cutHeight) /
    (Real.sqrt (1 - 40 / 33 * axisSq y) + meridianCut)

/-- The map of the cap over the plane at height `c` onto the cap over the plane at height `m`. -/
def stretchPoint (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[capScale / (2 * cutHeight) * y 0, capScale / (2 * cutHeight) * y 1,
    meridianCut + (y 2 - cutHeight) * stretchGain y]

/-- The map of space onto the side `m ≤ q₀`. -/
def capPoint (u : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  axisCycle (stretchPoint (halfPoint 1 u))

theorem stretchGain_pos (y : EuclideanSpace ℝ (Fin 3)) : 0 < stretchGain y := by
  have := cutHeight_pos
  have := meridianCut_pos
  unfold stretchGain
  positivity

theorem stretchPoint_apply_two (y : EuclideanSpace ℝ (Fin 3)) :
    stretchPoint y 2 = meridianCut + (y 2 - cutHeight) * stretchGain y := by
  simp [stretchPoint]

theorem axisSq_stretchPoint (y : EuclideanSpace ℝ (Fin 3)) :
    axisSq (stretchPoint y) = 40 / 33 * axisSq y := by
  have h : (capScale / (2 * cutHeight)) ^ 2 = 40 / 33 := by
    rw [div_pow, mul_pow, sq_capScale, sq_cutHeight]; norm_num
  simp [axisSq, stretchPoint, mul_pow, h]
  ring

/-- The gain carries the thickness of one cap to that of the other. -/
theorem sub_mul_stretchGain {y : EuclideanSpace ℝ (Fin 3)} (h : axisSq y ≤ 4 / 5) :
    (Real.sqrt (1 - axisSq y) - cutHeight) * stretchGain y =
      Real.sqrt (1 - 40 / 33 * axisSq y) - meridianCut := by
  have h1 := Real.sq_sqrt (show 0 ≤ 1 - axisSq y by linarith)
  have h2 := Real.sq_sqrt (show 0 ≤ 1 - 40 / 33 * axisSq y by linarith)
  set A := Real.sqrt (1 - axisSq y)
  set B := Real.sqrt (1 - 40 / 33 * axisSq y)
  have hne : B + meridianCut ≠ 0 :=
    (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) meridianCut_pos).ne'
  rw [stretchGain, mul_div_assoc', div_eq_iff hne]
  linear_combination (40 / 33 : ℝ) * h1 - h2 - (40 / 33 : ℝ) * sq_cutHeight + sq_meridianCut

/-- In the cap over the plane at height `c`. -/
theorem axisSq_le_of_mem_side {y : EuclideanSpace ℝ (Fin 3)} (hy : ‖y‖ ≤ 1)
    (hc : cutHeight ≤ y 2) :
    axisSq y ≤ 4 / 5 ∧ y 2 ≤ Real.sqrt (1 - axisSq y) := by
  have h := axisSq_add_sq_le hy
  have h2 := pow_le_pow_left₀ cutHeight_pos.le hc 2
  rw [sq_cutHeight] at h2
  exact ⟨by linarith, Real.le_sqrt_of_sq_le (by linarith)⟩

theorem stretchPoint_bounds {y : EuclideanSpace ℝ (Fin 3)} (hy : ‖y‖ ≤ 1)
    (hc : cutHeight ≤ y 2) :
    meridianCut ≤ stretchPoint y 2 ∧
      stretchPoint y 2 ≤ Real.sqrt (1 - axisSq (stretchPoint y)) := by
  obtain ⟨ha, hT⟩ := axisSq_le_of_mem_side hy hc
  have hg := stretchGain_pos y
  rw [stretchPoint_apply_two, axisSq_stretchPoint]
  refine ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 hc) hg.le), ?_⟩
  have h := sub_mul_stretchGain ha
  nlinarith [mul_le_mul_of_nonneg_right (sub_le_sub_right hT cutHeight) hg.le]

theorem norm_sq_stretchPoint (y : EuclideanSpace ℝ (Fin 3)) :
    ‖stretchPoint y‖ ^ 2 = axisSq (stretchPoint y) + stretchPoint y 2 ^ 2 :=
  (norm_sq_eq _).trans (by rw [axisSq])

theorem norm_stretchPoint_le {y : EuclideanSpace ℝ (Fin 3)} (hy : ‖y‖ ≤ 1)
    (hc : cutHeight ≤ y 2) : ‖stretchPoint y‖ ≤ 1 := by
  obtain ⟨h1, h2⟩ := stretchPoint_bounds hy hc
  have h3 := pow_le_pow_left₀ (meridianCut_pos.le.trans h1) h2 2
  rw [Real.sq_sqrt (by
    rw [axisSq_stretchPoint]; linarith [(axisSq_le_of_mem_side hy hc).1])] at h3
  refine (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
  rw [norm_sq_stretchPoint]
  linarith

theorem norm_stretchPoint_eq_one_iff {y : EuclideanSpace ℝ (Fin 3)} (hy : ‖y‖ ≤ 1)
    (hc : cutHeight ≤ y 2) : ‖stretchPoint y‖ = 1 ↔ ‖y‖ = 1 := by
  obtain ⟨ha, hT⟩ := axisSq_le_of_mem_side hy hc
  obtain ⟨h1, -⟩ := stretchPoint_bounds hy hc
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg (stretchPoint y)) two_ne_zero,
    ← pow_eq_one_iff_of_nonneg (norm_nonneg y) two_ne_zero, norm_sq_stretchPoint, norm_sq_eq y]
  have hA : ∀ {a t : ℝ}, 0 ≤ t → a ≤ 1 → (a + t ^ 2 = 1 ↔ t = Real.sqrt (1 - a)) :=
    fun {a t} ht ha => ⟨fun h => by rw [show 1 - a = t ^ 2 by linarith, Real.sqrt_sq ht],
      fun h => by rw [h, Real.sq_sqrt (by linarith)]; ring⟩
  rw [show y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = axisSq y + y 2 ^ 2 by rw [axisSq],
    hA (meridianCut_pos.le.trans h1) (by rw [axisSq_stretchPoint]; linarith),
    hA (cutHeight_pos.le.trans hc) (by linarith), axisSq_stretchPoint, stretchPoint_apply_two]
  have h := sub_mul_stretchGain ha
  constructor <;> intro e
  · exact mul_right_cancel₀ (stretchGain_pos y).ne'
      (show y 2 * stretchGain y = Real.sqrt (1 - axisSq y) * stretchGain y by linarith)
  · rw [e]; linarith

theorem injective_stretchPoint : Function.Injective stretchPoint := by
  intro y z h
  have hs : capScale / (2 * cutHeight) ≠ 0 :=
    (div_pos capScale_pos (mul_pos two_pos cutHeight_pos)).ne'
  have e : ∀ i, stretchPoint y i = stretchPoint z i := fun i => by rw [h]
  have h0 : y 0 = z 0 := by simpa [stretchPoint, hs] using e 0
  have h1 : y 1 = z 1 := by simpa [stretchPoint, hs] using e 1
  have h2 := e 2
  rw [stretchPoint_apply_two, stretchPoint_apply_two,
    show stretchGain z = stretchGain y by simp [stretchGain, axisSq, h0, h1]] at h2
  have h2' := mul_right_cancel₀ (stretchGain_pos y).ne' (add_left_cancel h2)
  ext i
  fin_cases i
  exacts [h0, h1, by simpa using h2']

theorem norm_capPoint_le {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ ≤ 1) : ‖capPoint u‖ ≤ 1 := by
  rw [capPoint, LinearIsometryEquiv.norm_map]
  refine norm_stretchPoint_le (norm_halfPoint_le hu) ?_
  have := (signVal_mul_halfPoint_mem (σ := 1) hu).1
  rwa [signVal_one, one_mul] at this

/-- The map of the ball onto the cap `m ≤ q₀`. -/
def capMap (p : ClosedBall 3) : ClosedBall 3 :=
  ClosedBall.mk (capPoint p.val) (norm_capPoint_le p.norm_val_le)

theorem val_capMap_zero (p : ClosedBall 3) :
    (capMap p).val 0 = stretchPoint (halfMap 1 p).val 2 := by
  simp [capMap, capPoint, axisCycle_apply, halfMap]

theorem val_capMap_one (p : ClosedBall 3) : (capMap p).val 1 = capScale * p.val 0 := by
  have := cutHeight_pos.ne'
  simp [capMap, capPoint, axisCycle_apply, stretchPoint, halfPoint]
  field_simp

theorem val_capMap_two (p : ClosedBall 3) : (capMap p).val 2 = capScale * p.val 1 := by
  have := cutHeight_pos.ne'
  simp [capMap, capPoint, axisCycle_apply, stretchPoint, halfPoint]
  field_simp

theorem cutHeight_le_halfMap_two (p : ClosedBall 3) : cutHeight ≤ (halfMap 1 p).val 2 := by
  have h := (signVal_mul_halfPoint_mem (σ := 1) p.norm_val_le).1
  rwa [signVal_one, one_mul] at h

theorem meridianCut_le_capMap_zero (p : ClosedBall 3) : meridianCut ≤ (capMap p).val 0 := by
  rw [val_capMap_zero]
  exact (stretchPoint_bounds (halfMap 1 p).norm_val_le (cutHeight_le_halfMap_two p)).1

theorem norm_capMap_eq (p : ClosedBall 3) :
    ‖(capMap p).val‖ = ‖stretchPoint (halfMap 1 p).val‖ :=
  LinearIsometryEquiv.norm_map _ _

theorem continuous_stretchPoint : Continuous stretchPoint := by
  have hc : ∀ i : Fin 3, Continuous fun u : EuclideanSpace ℝ (Fin 3) => u i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous
  have ha : Continuous axisSq := ((hc 0).pow 2).add ((hc 1).pow 2)
  have hg : Continuous stretchGain :=
    (continuous_const.mul ((continuous_const.sub ha).sqrt.add continuous_const)).div
      ((continuous_const.sub (continuous_const.mul ha)).sqrt.add continuous_const)
      fun y => (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) meridianCut_pos).ne'
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.continuous.comp
    (continuous_pi fun i => ?_)
  fin_cases i
  exacts [continuous_const.mul (hc 0), continuous_const.mul (hc 1),
    continuous_const.add (((hc 2).sub continuous_const).mul hg)]

theorem continuous_capMap : Continuous capMap :=
  (axisCycle.continuous.comp (continuous_stretchPoint.comp
    ((continuous_halfPoint 1).comp ClosedBall.continuous_val))).subtype_mk _

theorem injective_capMap : Function.Injective capMap := fun _ _ h =>
  injective_halfMap 1 (ClosedBall.ext (injective_stretchPoint
    (axisCycle.injective (congrArg ClosedBall.val h))))

theorem range_capMap : range capMap = {q | meridianCut ≤ q.val 0} := by
  ext q
  refine ⟨?_, fun hq => ?_⟩
  · rintro ⟨p, rfl⟩
    exact meridianCut_le_capMap_zero p
  set v := axisCycle.symm q.val with hv
  have hcyc : axisCycle v = q.val := axisCycle.apply_symm_apply _
  have hv2 : v 2 = q.val 0 := by rw [← hcyc, axisCycle_apply]; simp
  have hn : axisSq v + v 2 ^ 2 ≤ 1 :=
    axisSq_add_sq_le ((LinearIsometryEquiv.norm_map _ _).trans_le q.norm_val_le)
  have hm := pow_le_pow_left₀ meridianCut_pos.le
    (show meridianCut ≤ v 2 from hv2 ▸ hq) 2
  rw [sq_meridianCut] at hm
  set s := capScale / (2 * cutHeight)
  have hs : 0 < s := div_pos capScale_pos (mul_pos two_pos cutHeight_pos)
  have hs2 : s ^ 2 = 40 / 33 := by
    simp only [s, div_pow, mul_pow, sq_capScale, sq_cutHeight]; norm_num
  set g := stretchGain !₂[v 0 / s, v 1 / s, 0]
  set y : EuclideanSpace ℝ (Fin 3) := !₂[v 0 / s, v 1 / s, cutHeight + (v 2 - meridianCut) / g]
  have hy2 : y 2 = cutHeight + (v 2 - meridianCut) / g := by simp [y]
  have hg : stretchGain y = g := by simp [g, stretchGain, axisSq, y]
  have hgpos : 0 < g := hg ▸ stretchGain_pos y
  have hay : axisSq v = 40 / 33 * axisSq y := by
    simp [axisSq, y, div_pow, hs2]
    ring
  have ha : axisSq y ≤ 4 / 5 := by linarith
  have hyv : stretchPoint y = v := by
    ext i
    fin_cases i
    · simp [stretchPoint, y, s]
      field_simp [capScale_pos.ne', cutHeight_pos.ne']
    · simp [stretchPoint, y, s]
      field_simp [capScale_pos.ne', cutHeight_pos.ne']
    · show stretchPoint y 2 = v 2
      rw [stretchPoint_apply_two, hg, hy2, add_sub_cancel_left, div_mul_cancel₀ _ hgpos.ne',
        add_sub_cancel]
  have hc : cutHeight ≤ y 2 := by
    rw [hy2]
    exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.2 (hv2 ▸ hq)) hgpos.le)
  have hyn : ‖y‖ ≤ 1 := by
    have hT : v 2 ≤ Real.sqrt (1 - 40 / 33 * axisSq y) :=
      Real.le_sqrt_of_sq_le (by linarith)
    have h := sub_mul_stretchGain ha
    rw [hg] at h
    have hy : y 2 ≤ Real.sqrt (1 - axisSq y) := by
      have : (v 2 - meridianCut) / g ≤ Real.sqrt (1 - axisSq y) - cutHeight := by
        rw [div_le_iff₀ hgpos]; linarith
      linarith
    have h2 := pow_le_pow_left₀ (cutHeight_pos.le.trans hc) hy 2
    rw [Real.sq_sqrt (by linarith)] at h2
    refine (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
    rw [norm_sq_eq]
    rw [axisSq] at h2
    linarith
  obtain ⟨p, hp⟩ : ClosedBall.mk y hyn ∈ range (halfMap 1) := by
    rw [range_halfMap]
    simpa [signVal_one] using hc
  exact ⟨p, ClosedBall.ext (by
    show axisCycle (stretchPoint (halfMap 1 p).val) = q.val
    rw [hp, ClosedBall.val_mk, hyv, hcyc])⟩

/-- The back half of the sphere goes to the plane. -/
theorem capMap_zero_of_nonpos {p : ClosedBall 3} (hp : ‖p.val‖ = 1) (h : p.val 2 ≤ 0) :
    (capMap p).val 0 = meridianCut := by
  have e := halfMap_lower (σ := 1) hp (by rwa [signVal_one, one_mul])
  rw [signVal_one, one_mul] at e
  rw [val_capMap_zero, stretchPoint_apply_two, e, sub_self, zero_mul, add_zero]

theorem capMap_zero_eq_iff {p : ClosedBall 3} (hp : ‖p.val‖ = 1) :
    (capMap p).val 0 = meridianCut ↔ p.val 2 ≤ 0 := by
  refine ⟨fun h => ?_, capMap_zero_of_nonpos hp⟩
  rw [val_capMap_zero, stretchPoint_apply_two, add_eq_left, mul_eq_zero,
    or_iff_left (stretchGain_pos _).ne', sub_eq_zero] at h
  by_contra hlt
  obtain ⟨-, -, e⟩ := halfMap_upper (σ := 1) hp (by rw [signVal_one, one_mul]; linarith)
  rw [h, sq_cutHeight] at e
  nlinarith

theorem norm_capMap_eq_one_iff {p : ClosedBall 3} (hp : ‖p.val‖ = 1) :
    ‖(capMap p).val‖ = 1 ↔ 0 ≤ p.val 2 := by
  rw [norm_capMap_eq, norm_stretchPoint_eq_one_iff (halfMap 1 p).norm_val_le
    (cutHeight_le_halfMap_two p)]
  refine ⟨fun h => ?_, fun h => (halfMap_upper hp (by rwa [signVal_one, one_mul])).1⟩
  by_contra hlt
  have e := halfMap_lower (σ := 1) hp (by rw [signVal_one, one_mul]; linarith)
  rw [signVal_one, one_mul] at e
  have h1 := sum_sq_of_norm_eq_one h
  have h2 := sum_sq_of_norm_eq_one hp
  have h3 := axisSq_halfPoint 1 p.val
  change halfPoint 1 p.val 0 ^ 2 + halfPoint 1 p.val 1 ^ 2 = _ at h3
  rw [e, sq_cutHeight] at h1
  change halfPoint 1 p.val 0 ^ 2 + halfPoint 1 p.val 1 ^ 2 + 1 / 5 = 1 at h1
  rw [h3, axisSq] at h1
  nlinarith

theorem norm_eq_one_of_capMap {p : ClosedBall 3}
    (h : ‖(capMap p).val‖ = 1 ∨ (capMap p).val 0 = meridianCut) : ‖p.val‖ = 1 := by
  refine norm_eq_one_of_halfMap (σ := 1) (h.imp (fun h => ?_) fun h => ?_)
  · rwa [norm_capMap_eq, norm_stretchPoint_eq_one_iff (halfMap 1 p).norm_val_le
      (cutHeight_le_halfMap_two p)] at h
  · rw [val_capMap_zero, stretchPoint_apply_two, add_eq_left, mul_eq_zero,
      or_iff_left (stretchGain_pos _).ne', sub_eq_zero] at h
    rw [h, signVal_one, one_mul]

theorem contDiffAt_stretchPoint {y : EuclideanSpace ℝ (Fin 3)} (h : axisSq y < 4 / 5) :
    ContDiffAt ℝ ∞ stretchPoint y := by
  have hc : ∀ i : Fin 3, ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 3) => v i) y := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contDiffAt
  have ha : ContDiffAt ℝ ∞ axisSq y := ((hc 0).pow 2).add ((hc 1).pow 2)
  have hg : ContDiffAt ℝ ∞ stretchGain y :=
    (contDiffAt_const.mul (((contDiffAt_const.sub ha).sqrt
      (show (1 : ℝ) - axisSq y ≠ 0 by linarith)).add contDiffAt_const)).div
        (((contDiffAt_const.sub (contDiffAt_const.mul ha)).sqrt
          (show (1 : ℝ) - 40 / 33 * axisSq y ≠ 0 by linarith)).add contDiffAt_const)
        (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) meridianCut_pos).ne'
  refine contDiffAt_euclidean.2 fun i => ?_
  fin_cases i
  · simpa [stretchPoint] using contDiffAt_const.mul (hc 0)
  · simpa [stretchPoint] using contDiffAt_const.mul (hc 1)
  · simpa [stretchPoint] using contDiffAt_const.add (((hc 2).sub contDiffAt_const).mul hg)

theorem axisSq_halfPoint_lt {u : EuclideanSpace ℝ (Fin 3)} (hu : axisSq u < 1) :
    axisSq (halfPoint 1 u) < 4 / 5 := by
  have h := axisSq_halfPoint 1 u
  rw [axisSq, h]
  linarith

theorem contDiffAt_capPoint {u : EuclideanSpace ℝ (Fin 3)} (hu : axisSq u < 1) :
    ContDiffAt ℝ ∞ capPoint u :=
  axisCycle.contDiff.contDiffAt.comp u
    ((contDiffAt_stretchPoint (axisSq_halfPoint_lt hu)).comp u (contDiffAt_halfPoint 1 hu))

theorem keepsPositive_fderiv_capPoint {u : EuclideanSpace ℝ (Fin 3)} (hu : axisSq u < 1) :
    KeepsPositive (fderiv ℝ capPoint u) := by
  have hs : DifferentiableAt ℝ stretchPoint (halfPoint 1 u) :=
    (contDiffAt_stretchPoint (axisSq_halfPoint_lt hu)).differentiableAt (by simp)
  have hh : DifferentiableAt ℝ (halfPoint 1) u :=
    (contDiffAt_halfPoint 1 hu).differentiableAt (by simp)
  refine KeepsPositive.fderiv_comp (F := stretchPoint ∘ halfPoint 1) (G := axisCycle)
    (hs.comp u hh) axisCycle.differentiable.differentiableAt ?_
    (KeepsPositive.fderiv_comp hh hs ?_ (det_fderiv_halfPoint_pos 1 hu))
  · have e : fderiv ℝ (axisCycle : EuclideanSpace ℝ (Fin 3) → _) ((stretchPoint ∘ halfPoint 1) u) =
        axisCycle.toContinuousLinearEquiv.toContinuousLinearMap :=
      axisCycle.toContinuousLinearEquiv.toContinuousLinearMap.fderiv
    rw [e]
    intro x hx
    rw [det_triple] at hx ⊢
    simp [axisCycle_apply]
    linarith
  · have hpos : 0 < capScale / (2 * cutHeight) :=
      div_pos capScale_pos (mul_pos two_pos cutHeight_pos)
    refine keepsPositive_fderiv_fibrewise hs hpos hpos (stretchGain_pos (halfPoint 1 u))
      (fun v => by simp [stretchPoint]) (fun v => by simp [stretchPoint]) fun τ => ?_
    simp [stretchPoint, stretchGain, axisSq]
    ring

end Sutured.Test
