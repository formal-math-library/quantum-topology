import Canon.Other.Proofs.Lemmas.Analysis.FibreDiffeomorph
import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransitionSlope
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.Moves
import Canon.Other.Proofs.Manifold.LinearOrientation

/-!
# The view of the box of the nested pants

The box of the nested pants is looked at after a half turn, by which the height `z` falls with the
height of the drawing, and a lean near its bottom and top by which the straight lines that cross
these faces stand upright. Composed with the shifts of the two moves it is the view of the two
nestings.

## Main definitions

* `Canon.RoundPants.boxView`: the coordinates of the drawing.
* `Canon.RoundPants.nestSlide`, `Canon.RoundPants.viewX`: the shifts, and the abscissa in the
  drawing of a point of the middle plane of a nesting.

## Main results

* `Canon.RoundPants.nestView_planePoint`: the view on the middle plane.
-/

noncomputable section

open Set Function Canon.Manifold
open scoped Manifold ContDiff Topology

namespace Canon.RoundPants

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- One up to the distance `r`, zero from `2 r`. -/
def window (r t : ℝ) : ℝ := Real.smoothTransition ((4 * r ^ 2 - t ^ 2) / (3 * r ^ 2))

theorem window_mem (r t : ℝ) : window r t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem window_of_le {r t : ℝ} (hr : 0 < r) (h : |t| ≤ r) : window r t = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).2
    (by nlinarith [sq_abs t, abs_nonneg t]))

theorem window_of_ge {r t : ℝ} (hr : 0 < r) (h : 2 * r ≤ |t|) : window r t = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (by nlinarith [sq_abs t, abs_nonneg t]) (by positivity))

theorem window_of_mem {t : ℝ} (h : -(1 / 20) ≤ t) (h' : t ≤ 1 / 20) : window (1 / 20) t = 1 :=
  window_of_le (by norm_num) (abs_le.2 ⟨h, h'⟩)

theorem window_of_lt {t : ℝ} (h : t ≤ -(1 / 10)) : window (1 / 20) t = 0 :=
  window_of_ge (by norm_num) (le_abs.2 (.inr (by linarith)))

theorem window_of_gt {t : ℝ} (h : 1 / 10 ≤ t) : window (1 / 20) t = 0 :=
  window_of_ge (by norm_num) (le_abs.2 (.inl (by linarith)))

theorem contDiff_window (r : ℝ) : ContDiff ℝ ∞ (window r) :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

theorem abs_deriv_window_le {r : ℝ} (hr : 0 < r) (t : ℝ) :
    |deriv (window r) t| ≤ 8 / (3 * r) := by
  rcases le_or_gt |t| (2 * r) with h | h
  · have hd : HasDerivAt (window r) (deriv Real.smoothTransition
        ((4 * r ^ 2 - t ^ 2) / (3 * r ^ 2)) * (-(2 * t) / (3 * r ^ 2))) t :=
      HasDerivAt.comp t (((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
        _).hasDerivAt) ((((hasDerivAt_pow 2 t).congr_deriv (by simp)).const_sub _).div_const _)
    rw [hd.deriv, abs_mul, abs_of_nonneg (Real.smoothTransition.monotone.deriv_nonneg),
      abs_div, abs_neg, abs_mul, abs_of_pos (show (0 : ℝ) < 3 * r ^ 2 by positivity), abs_two]
    calc _ ≤ 2 * (2 * (2 * r) / (3 * r ^ 2)) :=
          mul_le_mul (deriv_smoothTransition_le_two _) (by gcongr) (by positivity) (by norm_num)
      _ = _ := by field_simp; ring
  · have e : window r =ᶠ[𝓝 t] fun _ ↦ 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds h] with u hu
      exact window_of_ge hr (le_of_lt hu)
    rw [e.deriv_eq, deriv_const, abs_zero]
    positivity

/-- The slopes of the six lines at the bottom of the box, about their feet. -/
def bottomSlope (x : ℝ) : ℝ :=
  4 / 3 * ((window (1 / 20) (x + 5 / 2 - 14 / 75) - window (1 / 20) (x + 5 / 2 + 14 / 75)) +
    (window (1 / 20) (x - 14 / 75) - window (1 / 20) (x + 14 / 75)) +
    (window (1 / 20) (x - 5 / 2 - 14 / 75) - window (1 / 20) (x - 5 / 2 + 14 / 75)))

/-- The slopes of the two lines at the top of the box, about their heads. -/
def topSlope (x : ℝ) : ℝ := 4 / 3 * (window (1 / 20) (x - 58 / 15) - window (1 / 20) (x + 58 / 15))

/-- The distance from a level, cut off near it. -/
def levelRamp (c z : ℝ) : ℝ := (z - c) * window (1 / 2000) (z - c)

/-- The lean of the box. -/
def boxLean (x z : ℝ) : ℝ :=
  levelRamp (7 / 50) z * bottomSlope x + levelRamp (29 / 10) z * topSlope x

theorem abs_levelRamp_le (c z : ℝ) : |levelRamp c z| ≤ 1 / 1000 := by
  rcases le_or_gt |z - c| (1 / 1000) with h | h
  · rw [levelRamp, abs_mul, abs_of_nonneg (window_mem _ _).1]
    nlinarith [(window_mem (1 / 2000) (z - c)).2, abs_nonneg (z - c)]
  · rw [levelRamp, window_of_ge (by norm_num) (by linarith), mul_zero, abs_zero]
    norm_num

theorem levelRamp_of_le {c z : ℝ} (h : |z - c| ≤ 1 / 2000) : levelRamp c z = z - c := by
  rw [levelRamp, window_of_le (by norm_num) h, mul_one]

theorem levelRamp_of_ge {c z : ℝ} (h : 1 / 1000 ≤ |z - c|) : levelRamp c z = 0 := by
  rw [levelRamp, window_of_ge (by norm_num) (by linarith), mul_zero]

theorem contDiff_boxLean : ContDiff ℝ ∞ fun q : ℝ × ℝ ↦ boxLean q.1 q.2 := by
  have := contDiff_window
  unfold boxLean levelRamp bottomSlope topSlope
  fun_prop

theorem exists_hasDerivAt_boxLean (x z : ℝ) :
    ∃ d, HasDerivAt (fun x ↦ boxLean x z) d x ∧ |d| ≤ 3 / 4 := by
  have hw : ∀ a, HasDerivAt (fun x ↦ window (1 / 20) (x + a)) (deriv (window (1 / 20)) (x + a)) x :=
    fun a ↦ HasDerivAt.comp_add_const x a
      (((contDiff_window _).differentiable (by simp) _).hasDerivAt)
  have hb : ∀ a, |deriv (window (1 / 20)) (x + a)| ≤ 160 / 3 := fun a ↦
    (abs_deriv_window_le (by norm_num) _).trans (by norm_num)
  have e : ∀ a b : ℝ, x - a - b = x + (-a - b) ∧ x - a + b = x + (-a + b) := fun a b ↦
    ⟨by ring, by ring⟩
  have hB : ∃ d, HasDerivAt bottomSlope d x ∧ |d| ≤ 4 / 3 * 320 := by
    refine ⟨_, ((((hw (5 / 2 - 14 / 75)).sub (hw (5 / 2 + 14 / 75))).add
      ((hw (-(14 / 75))).sub (hw (14 / 75)))).add ((hw (-(5 / 2) - 14 / 75)).sub
        (hw (-(5 / 2) + 14 / 75))) |>.const_mul (4 / 3)).congr_of_eventuallyEq
          (.of_forall fun y ↦ ?_), ?_⟩
    · simp [bottomSlope, sub_eq_add_neg, add_assoc]
    · rw [abs_mul, abs_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)]
      gcongr
      rw [abs_le]
      constructor <;> linarith [abs_le.1 (hb (5 / 2 - 14 / 75)), abs_le.1 (hb (5 / 2 + 14 / 75)),
        abs_le.1 (hb (-(14 / 75))), abs_le.1 (hb (14 / 75)), abs_le.1 (hb (-(5 / 2) - 14 / 75)),
        abs_le.1 (hb (-(5 / 2) + 14 / 75))]
  have hT : ∃ d, HasDerivAt topSlope d x ∧ |d| ≤ 4 / 3 * 107 := by
    refine ⟨_, (((hw (-(58 / 15))).sub (hw (58 / 15))).const_mul (4 / 3)).congr_of_eventuallyEq
      (.of_forall fun y ↦ ?_), ?_⟩
    · simp [topSlope, sub_eq_add_neg]
    · rw [abs_mul, abs_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)]
      gcongr
      rw [abs_le]
      constructor <;> linarith [abs_le.1 (hb (-(58 / 15))), abs_le.1 (hb (58 / 15))]
  obtain ⟨dB, hdB, hB⟩ := hB
  obtain ⟨dT, hdT, hT⟩ := hT
  refine ⟨_, (hdB.const_mul (levelRamp (7 / 50) z)).add (hdT.const_mul (levelRamp (29 / 10) z)), ?_⟩
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  nlinarith [abs_levelRamp_le (7 / 50) z, abs_levelRamp_le (29 / 10) z,
    abs_nonneg (levelRamp (7 / 50) z), abs_nonneg (levelRamp (29 / 10) z), abs_nonneg dB,
    abs_nonneg dT]

theorem abs_boxLean_le (x z : ℝ) : |boxLean x z| ≤ 1 / 75 := by
  have m := fun a ↦ window_mem (1 / 20) a
  have hs : |bottomSlope x| ≤ 4 ∧ |topSlope x| ≤ 4 / 3 := by
    refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;> simp only [bottomSlope, topSlope] <;>
      linarith [(m (x + 5 / 2 - 14 / 75)).1, (m (x + 5 / 2 - 14 / 75)).2,
        (m (x + 5 / 2 + 14 / 75)).1, (m (x + 5 / 2 + 14 / 75)).2, (m (x - 14 / 75)).1,
        (m (x - 14 / 75)).2, (m (x + 14 / 75)).1, (m (x + 14 / 75)).2,
        (m (x - 5 / 2 - 14 / 75)).1, (m (x - 5 / 2 - 14 / 75)).2, (m (x - 5 / 2 + 14 / 75)).1,
        (m (x - 5 / 2 + 14 / 75)).2, (m (x - 58 / 15)).1, (m (x - 58 / 15)).2,
        (m (x + 58 / 15)).1, (m (x + 58 / 15)).2]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  nlinarith [hs.1, hs.2, abs_levelRamp_le (7 / 50) z, abs_levelRamp_le (29 / 10) z,
    abs_nonneg (bottomSlope x), abs_nonneg (topSlope x)]

/-- The coordinates of the drawing. -/
def boxView (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-(20 / 79) * (v 0 - boxLean (v 0) (v 2)), 50 / 69 * (38 / 25 - v 2), -(10 * v 1)]

theorem contDiff_boxView : ContDiff ℝ ∞ boxView := by
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun v : E3 ↦ v i := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  refine contDiff_euclidean.2 fun i ↦ ?_
  fin_cases i
  exacts [contDiff_const.mul ((hc 0).sub (contDiff_boxLean.comp ((hc 0).prodMk (hc 2)))),
    contDiff_const.mul (contDiff_const.sub (hc 2)), (contDiff_const.mul (hc 1)).neg]

theorem strictMono_sub_boxLean (z : ℝ) : StrictMono fun x ↦ x - boxLean x z :=
  strictMono_of_hasDerivAt_pos
    (fun x ↦ (hasDerivAt_id x).sub (exists_hasDerivAt_boxLean x z).choose_spec.1) fun x ↦ by
    have := abs_le.1 (exists_hasDerivAt_boxLean x z).choose_spec.2
    linarith

theorem bijective_boxView : Bijective boxView := by
  constructor
  · intro v w h
    have h1 : v 1 = w 1 := by simpa [boxView] using congrArg (fun q : E3 ↦ q 2) h
    have h2 : v 2 = w 2 := by simpa [boxView] using congrArg (fun q : E3 ↦ q 1) h
    have h0 : v 0 - boxLean (v 0) (v 2) = w 0 - boxLean (w 0) (v 2) := by
      simpa [boxView, h2] using congrArg (fun q : E3 ↦ q 0) h
    ext i
    fin_cases i
    exacts [(strictMono_sub_boxLean (v 2)).injective h0, h1, h2]
  · intro w
    set z := 38 / 25 - 69 / 50 * w 1 with hz
    set a := -(79 / 20) * w 0 with ha
    have hb := fun x ↦ abs_le.1 (abs_boxLean_le x z)
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (show a - 1 ≤ a + 1 by linarith)
      (Differentiable.continuous fun x ↦ ((hasDerivAt_id x).sub
        (exists_hasDerivAt_boxLean x z).choose_spec.1).differentiableAt).continuousOn
      (show a ∈ Icc ((a - 1) - boxLean (a - 1) z) ((a + 1) - boxLean (a + 1) z) from
        ⟨by linarith [(hb (a - 1)).1], by linarith [(hb (a + 1)).2]⟩)
    refine ⟨!₂[t, -(w 2) / 10, z], ?_⟩
    ext i
    fin_cases i <;> simp [boxView]
    · simp at ht
      linarith
    · linarith
    · ring

theorem det_fderiv_boxView_pos (v : EuclideanSpace ℝ (Fin 3)) :
    0 < LinearMap.det (fderiv ℝ boxView v).toLinearMap := by
  have hd := contDiff_boxView.differentiable (by simp) v
  have hi : ∀ i u, fderiv ℝ boxView v u i =
      fderiv ℝ (fun z ↦ boxView z i) v u := fun i u ↦
    (DFunLike.congr_fun ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp v hd.hasFDerivAt).fderiv
      u).symm
  have h2 : HasFDerivAt (fun z : E3 ↦ z 2) (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : E3 →L[ℝ] ℝ)
      v := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
  have h1 : HasFDerivAt (fun z : E3 ↦ z 1) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) : E3 →L[ℝ] ℝ)
      v := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt
  have e1 : ∀ u, fderiv ℝ boxView v u 1 = -(50 / 69) * u 2 := fun u ↦ by
    rw [hi, show (fun z ↦ boxView z 1) = fun z : E3 ↦ 50 / 69 * (38 / 25 - z 2) from
      funext fun z ↦ by simp [boxView], ((h2.const_sub _).const_mul _).fderiv]
    simp
  have e2 : ∀ u, fderiv ℝ boxView v u 2 = -10 * u 1 := fun u ↦ by
    rw [hi, show (fun z ↦ boxView z 2) = fun z : E3 ↦ -(10 * z 1) from
      funext fun z ↦ by simp [boxView],
      ((h1.const_mul (10 : ℝ)).fun_neg).fderiv]
    simp
  obtain ⟨d, hd', hb⟩ := exists_hasDerivAt_boxLean (v 0) (v 2)
  have e0 : fderiv ℝ boxView v (EuclideanSpace.single 0 1) 0 = -(20 / 79) * (1 - d) := by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hd.hasFDerivAt.hasLineDerivAt (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))
    have k : HasDerivAt (fun t ↦ -(20 / 79) * ((v 0 + t) - boxLean (v 0 + t) (v 2)))
        (-(20 / 79) * (1 - d)) 0 := by
      have hx : HasDerivAt (fun x ↦ x - boxLean x (v 2)) (1 - d) (v 0 + 0) := by
        rw [add_zero]
        exact (hasDerivAt_id _).sub hd'
      exact (hx.comp_const_add (v 0) 0).const_mul _
    exact h.unique (k.congr_of_eventuallyEq (.of_forall fun t ↦ by simp [boxView]))
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, e0, e1, e2]
  linarith [abs_le.1 hb]

/-! ### The views of the nestings -/

variable (σ : Bool)

/-- The shift along the axis of a nesting, the inner pants on the left for `true`. -/
def nestShift : ℝ → ℝ := bif σ then leftShift else rightShift

theorem contDiff_nestShift : ContDiff ℝ ∞ (nestShift σ) := by
  cases σ
  · exact (contDiff_leftShift.comp contDiff_neg).neg
  · exact contDiff_leftShift

theorem neg_one_lt_deriv_nestShift (x : ℝ) : -1 < deriv (nestShift σ) x := by
  cases σ
  · have h : HasDerivAt rightShift (deriv leftShift (-x)) x := by
      refine (((contDiff_leftShift.differentiable (by simp) (-x)).hasDerivAt.comp x
        (hasDerivAt_neg x)).neg.congr_deriv (by simp)).congr_of_eventuallyEq
          (.of_forall fun y ↦ rfl)
    show -1 < deriv rightShift x
    rw [h.deriv]
    exact neg_one_lt_deriv_leftShift _
  · exact neg_one_lt_deriv_leftShift x

/-- The shift of space of a nesting. -/
def nestSlide (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[v 0 + shiftWidth (v 1 ^ 2 + v 2 ^ 2) * nestShift σ (v 0), v 1, v 2]

/-- The view of a nesting. -/
def nestView : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := boxView ∘ nestSlide σ

/-- The abscissa in the drawing of a point of the middle plane of a nesting. -/
def viewX (x z : ℝ) : ℝ :=
  -(20 / 79) * ((x + shiftWidth (z ^ 2) * nestShift σ x) -
    boxLean (x + shiftWidth (z ^ 2) * nestShift σ x) z)

/-- The height in the drawing. -/
def viewY (z : ℝ) : ℝ := 50 / 69 * (38 / 25 - z)

theorem nestView_planePoint (x z : ℝ) :
    nestView σ (planePoint x z) = !₂[viewX σ x z, viewY z, 0] := by
  ext i
  fin_cases i <;> simp [nestView, boxView, nestSlide, viewX, viewY]

theorem strictMono_slid (z : ℝ) :
    StrictMono fun x ↦ x + shiftWidth (z ^ 2) * nestShift σ x := by
  refine strictMono_of_hasDerivAt_pos (fun x ↦ (hasDerivAt_id x).add
    (((contDiff_nestShift σ).differentiable (by simp) x).hasDerivAt.const_mul _)) fun x ↦ ?_
  obtain ⟨h0, h1⟩ := shiftWidth_mem (z ^ 2)
  rcases h0.eq_or_lt with h | h
  · simp [← h]
  · nlinarith [mul_lt_mul_of_pos_left (neg_one_lt_deriv_nestShift σ x) h]

/-- Over a height the abscissa in the drawing falls with that in the nesting. -/
theorem strictAnti_viewX (z : ℝ) : StrictAnti fun x ↦ viewX σ x z := fun a b h ↦ by
  have := strictMono_sub_boxLean z (strictMono_slid σ z h)
  simp only [viewX] at this ⊢
  nlinarith

theorem continuous_viewX : Continuous fun q : ℝ × ℝ ↦ viewX σ q.1 q.2 := by
  have h1 : Continuous shiftWidth := contDiff_shiftWidth.continuous
  have h2 := (contDiff_nestShift σ).continuous
  have h3 : Continuous fun q : ℝ × ℝ ↦ q.1 + shiftWidth (q.2 ^ 2) * nestShift σ q.1 := by fun_prop
  exact continuous_const.mul (h3.sub (contDiff_boxLean.continuous.comp
    (h3.prodMk continuous_snd)))

/-! ### Where the view is affine -/

/-- The abscissas in a nesting of the three holes at the bottom. -/
def holeAbscissas : Fin 3 → ℝ := bif σ then leftCentres else rightCentres

theorem nestShift_near {i : Fin 3} {x : ℝ} (h : |x - holeAbscissas σ i| ≤ 7 / 25) :
    nestShift σ x = nestCentres i - holeAbscissas σ i := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  fin_cases i <;> cases σ <;>
    simp [holeAbscissas, leftCentres, rightCentres, nestShift, rightShift, nestCentres] at h1 h2 ⊢
  · rw [leftShift_of_mem_right ⟨by linarith, by linarith⟩]; norm_num
  · rw [leftShift_of_le (by linarith)]
  · rw [leftShift_of_mem_middle ⟨by linarith, by linarith⟩]
  · rw [leftShift_of_mem_middle ⟨by linarith, by linarith⟩]; norm_num
  · rw [leftShift_of_le (by linarith)]
  · rw [leftShift_of_mem_right ⟨by linarith, by linarith⟩]; norm_num

/-- Near the bottom of the box each straight line through the centre of a hole stands upright in
the drawing, at the place of its foot. -/
theorem viewX_bottom (i : Fin 3) {c z : ℝ} (hc : c = -(4 / 3) ∨ c = 0 ∨ c = 4 / 3)
    (hz : |z - 7 / 50| ≤ 1 / 2000) :
    viewX σ (holeAbscissas σ i + c * z) z = -(20 / 79) * (nestCentres i + c * (7 / 50)) := by
  obtain ⟨hz1, hz2⟩ := abs_le.1 hz
  have hx : |c * z| ≤ 7 / 25 := by
    rw [abs_le]; rcases hc with rfl | rfl | rfl <;> constructor <;> linarith
  have hg := nestShift_near σ (x := holeAbscissas σ i + c * z) (i := i) (by simpa using hx)
  rw [viewX, shiftWidth_of_le (by nlinarith), hg, one_mul,
    show holeAbscissas σ i + c * z + (nestCentres i - holeAbscissas σ i) = nestCentres i + c * z by
      ring]
  have hfar : 1 / 1000 ≤ |z - 29 / 10| := by
    rw [le_abs]; right; linarith
  obtain ⟨hx1, hx2⟩ := abs_le.1 hx
  have key : window (1 / 20) (c * z - 14 / 75) - window (1 / 20) (c * z + 14 / 75) = 3 / 4 * c := by
    rcases hc with rfl | rfl | rfl
    · rw [window_of_lt (by linarith), window_of_mem (by linarith) (by linarith)]; norm_num
    · rw [window_of_lt (by linarith), window_of_gt (by linarith)]; norm_num
    · rw [window_of_mem (by linarith) (by linarith), window_of_gt (by linarith)]; norm_num
  have far : ∀ y, 1 / 2 ≤ y ∨ y ≤ -(1 / 2) →
      window (1 / 20) (y - 14 / 75) - window (1 / 20) (y + 14 / 75) = 0 := fun y hy ↦ by
    rcases hy with hy | hy
    · rw [window_of_gt (by linarith), window_of_gt (by linarith), sub_self]
    · rw [window_of_lt (by linarith), window_of_lt (by linarith), sub_self]
  have hb : bottomSlope (nestCentres i + c * z) = c := by
    fin_cases i <;> simp only [bottomSlope, nestCentres, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one,
      Matrix.cons_val]
    · rw [show -5 / 2 + c * z + 5 / 2 = c * z by ring, key, far _ (.inr (by linarith)),
        far _ (.inr (by linarith))]
      ring
    · rw [far _ (.inl (by linarith)), show 0 + c * z = c * z by ring, key,
        far _ (.inr (by linarith))]
      ring
    · rw [far _ (.inl (by linarith)), far _ (.inl (by linarith)),
        show 5 / 2 + c * z - 5 / 2 = c * z by ring, key]
      ring
  rw [boxLean, levelRamp_of_ge hfar, levelRamp_of_le hz, hb]
  ring

/-- Near the top of the box each straight line through the origin stands upright in the drawing,
at the place of its head. -/
theorem viewX_top {c z : ℝ} (hc : c = -(4 / 3) ∨ c = 0 ∨ c = 4 / 3)
    (hz : |z - 29 / 10| ≤ 1 / 2000) :
    viewX σ (c * z) z = -(20 / 79) * (c * (29 / 10)) := by
  obtain ⟨hz1, hz2⟩ := abs_le.1 hz
  have hfar : 1 / 1000 ≤ |z - 7 / 50| := by
    rw [le_abs]; left; linarith
  have hb : topSlope (c * z) = c := by
    rcases hc with rfl | rfl | rfl <;> rw [topSlope]
    · rw [window_of_lt (by linarith), window_of_mem (by linarith) (by linarith)]; norm_num
    · rw [window_of_lt (by linarith), window_of_gt (by linarith)]; norm_num
    · rw [window_of_mem (by linarith) (by linarith), window_of_gt (by linarith)]; norm_num
  rw [viewX, shiftWidth_of_ge (by nlinarith), zero_mul, add_zero, boxLean, levelRamp_of_ge hfar,
    levelRamp_of_le hz, hb]
  ring

/-- Off the levels of the bottom and the top, where the shift is zero, the view is affine. -/
theorem viewX_affine {x z : ℝ} (hz : 1 / 2 ≤ z ∧ z ≤ 14 / 5)
    (h : nestShift σ x = 0 ∨ 11 / 10 ≤ z) : viewX σ x z = -(20 / 79) * x := by
  have h1 : shiftWidth (z ^ 2) * nestShift σ x = 0 := by
    rcases h with h | h
    · rw [h, mul_zero]
    · rw [shiftWidth_of_ge (by nlinarith), zero_mul]
  rw [viewX, h1, add_zero, boxLean, levelRamp_of_ge (by rw [le_abs]; left; linarith),
    levelRamp_of_ge (by rw [le_abs]; right; linarith)]
  ring

/-- Between the sides of the box the drawing stays inside the cube. -/
theorem abs_viewX_lt {x z : ℝ} (hx : |x| ≤ 39 / 10) : |viewX σ x z| < 1 := by
  have hs : ∀ y, 73 / 20 ≤ |y| → nestShift σ y = 0 := fun y hy ↦ by
    cases σ <;> simp [nestShift, rightShift] <;> rcases le_abs.1 hy with h | h <;>
      first
      | (rw [leftShift_of_ge (by linarith)])
      | (rw [leftShift_of_le (by linarith)])
  obtain ⟨hx1, hx2⟩ := abs_le.1 hx
  have h := strictMono_slid σ z
  have lo := h.monotone hx1
  have hi := h.monotone hx2
  simp only [hs (-(39 / 10)) (by rw [le_abs]; right; linarith),
    hs (39 / 10) (by rw [le_abs]; left; linarith), mul_zero, add_zero] at lo hi
  have := abs_le.1 (abs_boxLean_le (x + shiftWidth (z ^ 2) * nestShift σ x) z)
  rw [viewX, abs_lt]
  constructor <;> linarith

end Canon.RoundPants
