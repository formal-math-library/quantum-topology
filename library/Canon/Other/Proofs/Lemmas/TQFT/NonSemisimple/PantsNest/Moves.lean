import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransitionSlope
import Canon.Other.Proofs.Lemmas.Manifold.Radial.Scale
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.Region

/-!
# The moves of the two nestings onto their common region

Two positive diffeomorphisms of space carry the ball of radius four without three balls of radius
`1/4`, as they stand in either nesting of round pants, onto the region of the nest: the balls are
halved about their centres, the large sphere is enlarged, and a shift along the axis puts the
centres in place. The second move is the mirror image of the first.

## Main definitions

* `Canon.RoundPants.leftMove`, `Canon.RoundPants.rightMove`.

## Main results

* `Canon.RoundPants.image_leftMove`, `Canon.RoundPants.image_rightMove`;
* `Canon.RoundPants.leftMove_centre_add`, `Canon.RoundPants.leftMove_of_far`,
  `Canon.RoundPants.leftMove_of_between`, `Canon.RoundPants.exists_pos_leftMove`, and the same for
  the right.
-/

noncomputable section

open Set Metric Function Filter
open scoped Manifold ContDiff Topology

namespace Canon.RoundPants

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The abscissas of the holes of the nesting with the shrunk pants on the left. -/
def leftCentres : Fin 3 → ℝ := ![-5 / 2, -3 / 2, 2]

/-- The abscissas of the holes of the nesting with the shrunk pants on the right. -/
def rightCentres : Fin 3 → ℝ := ![-2, 3 / 2, 5 / 2]

/-- The factor about a small centre as a function of the squared distance: one half up to
`51/200`, one from `7/25`. -/
def nestScale (u : ℝ) : ℝ :=
  1 / 2 + 1 / 2 * Real.smoothTransition ((u - (51 / 200) ^ 2) / ((7 / 25) ^ 2 - (51 / 200) ^ 2))

/-- The factor about the origin as a function of the squared distance: one up to `97/25`, five
quarters from `397/100`. -/
def outerScale (u : ℝ) : ℝ :=
  1 + 1 / 4 * Real.smoothTransition ((u - (97 / 25) ^ 2) / ((397 / 100) ^ 2 - (97 / 25) ^ 2))

/-- The weight of the shift at a squared distance from the axis: one up to `(3/4)²`, zero from
`(11/10)²`. -/
def shiftWidth (u : ℝ) : ℝ :=
  1 - Real.smoothTransition ((u - (3 / 4) ^ 2) / ((11 / 10) ^ 2 - (3 / 4) ^ 2))

/-- The shift along the axis of the left move: zero up to `-193/100`, three halves about `-3/2`,
one half about `2`, zero from `73/20`. -/
def leftShift (x : ℝ) : ℝ :=
  3 / 2 * Real.smoothTransition ((x + 193 / 100) / (14 / 100)) -
    Real.smoothTransition ((x + 121 / 100) / (292 / 100)) -
    1 / 2 * Real.smoothTransition ((x - 229 / 100) / (136 / 100))

/-- The shift along the axis of the right move. -/
def rightShift (x : ℝ) : ℝ := -leftShift (-x)

theorem contDiff_nestScale : ContDiff ℝ ∞ nestScale :=
  contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop)))

theorem contDiff_outerScale : ContDiff ℝ ∞ outerScale :=
  contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop)))

theorem contDiff_shiftWidth : ContDiff ℝ ∞ shiftWidth :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem contDiff_leftShift : ContDiff ℝ ∞ leftShift := by
  have h : ∀ a b : ℝ, ContDiff ℝ ∞ fun x : ℝ ↦ Real.smoothTransition ((x + a) / b) := fun a b ↦
    Real.smoothTransition.contDiff.comp (by fun_prop)
  exact ((contDiff_const.mul (h _ _)).sub (h _ _)).sub (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp (by fun_prop)))

theorem nestScale_pos (u : ℝ) : 0 < nestScale u := by
  rw [nestScale]
  linarith [Real.smoothTransition.nonneg
    ((u - (51 / 200) ^ 2) / ((7 / 25) ^ 2 - (51 / 200) ^ 2))]

theorem nestScale_le_one (u : ℝ) : nestScale u ≤ 1 := by
  rw [nestScale]
  linarith [Real.smoothTransition.le_one
    ((u - (51 / 200) ^ 2) / ((7 / 25) ^ 2 - (51 / 200) ^ 2))]

theorem one_le_outerScale (u : ℝ) : 1 ≤ outerScale u := by
  rw [outerScale]
  linarith [Real.smoothTransition.nonneg
    ((u - (97 / 25) ^ 2) / ((397 / 100) ^ 2 - (97 / 25) ^ 2))]

theorem nestScale_of_le {u : ℝ} (h : u ≤ (51 / 200) ^ 2) : nestScale u = 1 / 2 := by
  rw [nestScale, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))]
  ring

theorem nestScale_of_ge {u : ℝ} (h : (7 / 25) ^ 2 ≤ u) : nestScale u = 1 := by
  rw [nestScale, Real.smoothTransition.one_of_one_le ((one_le_div (by norm_num)).2 (by linarith))]
  ring

theorem outerScale_of_le {u : ℝ} (h : u ≤ (97 / 25) ^ 2) : outerScale u = 1 := by
  rw [outerScale, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))]
  ring

theorem outerScale_of_ge {u : ℝ} (h : (397 / 100) ^ 2 ≤ u) : outerScale u = 5 / 4 := by
  rw [outerScale, Real.smoothTransition.one_of_one_le ((one_le_div (by norm_num)).2 (by linarith))]
  ring

theorem monotone_nestScale : Monotone nestScale := fun u v h ↦ by
  have := Real.smoothTransition.monotone (div_le_div_of_nonneg_right
    (sub_le_sub_right h ((51 / 200 : ℝ) ^ 2))
    (show (0 : ℝ) ≤ (7 / 25) ^ 2 - (51 / 200) ^ 2 by norm_num))
  simp only [nestScale]
  linarith

theorem monotone_outerScale : Monotone outerScale := fun u v h ↦ by
  have := Real.smoothTransition.monotone (div_le_div_of_nonneg_right
    (sub_le_sub_right h ((97 / 25 : ℝ) ^ 2))
    (show (0 : ℝ) ≤ (397 / 100) ^ 2 - (97 / 25) ^ 2 by norm_num))
  simp only [outerScale]
  linarith

theorem shiftWidth_mem (u : ℝ) : shiftWidth u ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (Real.smoothTransition.le_one _),
    sub_le_self _ (Real.smoothTransition.nonneg _)⟩

theorem shiftWidth_of_le {u : ℝ} (h : u ≤ (3 / 4) ^ 2) : shiftWidth u = 1 := by
  rw [shiftWidth, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)), sub_zero]

theorem shiftWidth_of_ge {u : ℝ} (h : (11 / 10) ^ 2 ≤ u) : shiftWidth u = 0 := by
  rw [shiftWidth, Real.smoothTransition.one_of_one_le ((one_le_div (by norm_num)).2 (by linarith)),
    sub_self]

theorem leftShift_of_le {x : ℝ} (h : x ≤ -(193 / 100)) : leftShift x = 0 := by
  rw [leftShift, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
    (by norm_num)), Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by linarith) (by norm_num)), Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))]
  ring

theorem leftShift_of_mem_middle {x : ℝ} (h : x ∈ Icc (-(179 / 100) : ℝ) (-(121 / 100))) :
    leftShift x = 3 / 2 := by
  rw [leftShift, Real.smoothTransition.one_of_one_le ((one_le_div (by norm_num)).2
    (by linarith [h.1])), Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by linarith [h.2]) (by norm_num)), Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith [h.2]) (by norm_num))]
  ring

theorem leftShift_of_mem_right {x : ℝ} (h : x ∈ Icc (171 / 100 : ℝ) (229 / 100)) :
    leftShift x = 1 / 2 := by
  rw [leftShift, Real.smoothTransition.one_of_one_le ((one_le_div (by norm_num)).2
    (by linarith [h.1])), Real.smoothTransition.one_of_one_le ((one_le_div (by norm_num)).2
      (by linarith [h.1])), Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith [h.2]) (by norm_num))]
  ring

theorem leftShift_of_ge {x : ℝ} (h : 73 / 20 ≤ x) : leftShift x = 0 := by
  rw [leftShift, Real.smoothTransition.one_of_one_le ((one_le_div (by norm_num)).2
    (by linarith)), Real.smoothTransition.one_of_one_le ((one_le_div (by norm_num)).2
      (by linarith)), Real.smoothTransition.one_of_one_le ((one_le_div (by norm_num)).2
      (by linarith))]
  ring

private theorem abs_leftShift_le (x : ℝ) : |leftShift x| ≤ 2 := by
  have m : ∀ y, 0 ≤ Real.smoothTransition y ∧ Real.smoothTransition y ≤ 1 := fun y ↦
    ⟨Real.smoothTransition.nonneg y, Real.smoothTransition.le_one y⟩
  rw [leftShift, abs_le]
  constructor <;> linarith [m ((x + 193 / 100) / (14 / 100)), m ((x + 121 / 100) / (292 / 100)),
    m ((x - 229 / 100) / (136 / 100))]

/-- Along the axis the shift moves no point past another. -/
theorem neg_one_lt_deriv_leftShift (x : ℝ) : -1 < deriv leftShift x := by
  have hd : ∀ a b : ℝ, HasDerivAt (fun x : ℝ ↦ Real.smoothTransition ((x + a) / b))
      (deriv Real.smoothTransition ((x + a) / b) * (1 / b)) x := fun a b ↦
    HasDerivAt.comp x (((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
      _).hasDerivAt) (((hasDerivAt_id x).add_const a).div_const b)
  have h3 : HasDerivAt (fun x : ℝ ↦ Real.smoothTransition ((x - 229 / 100) / (136 / 100)))
      (deriv Real.smoothTransition ((x - 229 / 100) / (136 / 100)) * (1 / (136 / 100))) x := by
    simpa [sub_eq_add_neg] using hd (-(229 / 100)) (136 / 100)
  have h : HasDerivAt leftShift _ x :=
    (((hd (193 / 100) (14 / 100)).const_mul (3 / 2)).sub (hd (121 / 100) (292 / 100))).sub
      (h3.const_mul (1 / 2))
  rw [h.deriv]
  have n1 := Real.smoothTransition.monotone.deriv_nonneg (x := (x + 193 / 100) / (14 / 100))
  have b2 := deriv_smoothTransition_le_two ((x + 121 / 100) / (292 / 100))
  have b3 := deriv_smoothTransition_le_two ((x - 229 / 100) / (136 / 100))
  rcases le_or_gt x 2 with hx | hx
  · have e : deriv Real.smoothTransition ((x - 229 / 100) / (136 / 100)) = 0 := by
      refine (Filter.eventuallyEq_of_mem (Iio_mem_nhds (div_neg_of_neg_of_pos (by linarith)
        (by norm_num))) fun y hy ↦ Real.smoothTransition.zero_of_nonpos (le_of_lt
        hy)).deriv_eq.trans
          (deriv_const _ _)
    rw [e]
    linarith
  · have e : deriv Real.smoothTransition ((x + 121 / 100) / (292 / 100)) = 0 := by
      refine (Filter.eventuallyEq_of_mem (Ioi_mem_nhds ((one_lt_div (by norm_num)).2
        (by linarith))) fun y hy ↦ Real.smoothTransition.one_of_one_le (le_of_lt hy)).deriv_eq.trans
          (deriv_const _ _)
    rw [e]
    linarith

/-- The shift of the left move. -/
private def leftSlide (v : E3) : E3 :=
  !₂[v 0 + shiftWidth (v 1 ^ 2 + v 2 ^ 2) * leftShift (v 0), v 1, v 2]

/-- The compressions of the left move. -/
private def leftSqueeze : E3 → E3 :=
  radialScaleAbout 0 outerScale ∘ radialScaleAbout (planePoint (leftCentres 0) 0) nestScale ∘
    radialScaleAbout (planePoint (leftCentres 1) 0) nestScale ∘
      radialScaleAbout (planePoint (leftCentres 2) 0) nestScale

private def leftMap : E3 → E3 := leftSlide ∘ leftSqueeze

private theorem contDiff_leftSlide : ContDiff ℝ ∞ leftSlide := by
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun v : E3 ↦ v i := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  refine contDiff_euclidean.2 fun i ↦ ?_
  fin_cases i
  exacts [(hc 0).add ((contDiff_shiftWidth.comp (((hc 1).pow 2).add ((hc 2).pow 2))).mul
    (contDiff_leftShift.comp (hc 0))), hc 1, hc 2]

private theorem hasDerivAt_shifted (k t : ℝ) :
    HasDerivAt (fun t ↦ t + k * leftShift t) (1 + k * deriv leftShift t) t :=
  (hasDerivAt_id t).add ((contDiff_leftShift.differentiable (by simp) t).hasDerivAt.const_mul k)

private theorem shifted_deriv_pos {k : ℝ} (hk : k ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    0 < 1 + k * deriv leftShift t := by
  rcases hk.1.eq_or_lt with h | h
  · simp [← h]
  · nlinarith [hk.2, mul_lt_mul_of_pos_left (neg_one_lt_deriv_leftShift t) h]

private theorem leftSlide_bijective : Bijective leftSlide := by
  constructor
  · intro v w h
    have h1 : v 1 = w 1 := by simpa [leftSlide] using congrArg (fun q : E3 ↦ q 1) h
    have h2 : v 2 = w 2 := by simpa [leftSlide] using congrArg (fun q : E3 ↦ q 2) h
    have h0 := congrArg (fun q : E3 ↦ q 0) h
    simp [leftSlide, h1, h2] at h0
    have := (strictMono_of_hasDerivAt_pos (hasDerivAt_shifted _)
      (shifted_deriv_pos (shiftWidth_mem (w 1 ^ 2 + w 2 ^ 2)))).injective h0
    ext i
    fin_cases i
    exacts [this, h1, h2]
  · intro w
    set k := shiftWidth (w 1 ^ 2 + w 2 ^ 2)
    have hk := shiftWidth_mem (w 1 ^ 2 + w 2 ^ 2)
    have hb : ∀ t, |k * leftShift t| ≤ 2 := fun t ↦ by
      rw [abs_mul, abs_of_nonneg hk.1]
      nlinarith [abs_leftShift_le t, abs_nonneg (leftShift t), hk.1, hk.2]
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (show w 0 - 2 ≤ w 0 + 2 by linarith)
      (Differentiable.continuous fun t ↦ (hasDerivAt_shifted k t).differentiableAt).continuousOn
      (show w 0 ∈ Icc ((w 0 - 2) + k * leftShift (w 0 - 2)) ((w 0 + 2) + k * leftShift (w 0 + 2))
        from ⟨by linarith [(abs_le.1 (hb (w 0 - 2))).2],
          by linarith [(abs_le.1 (hb (w 0 + 2))).1]⟩)
    refine ⟨!₂[t, w 1, w 2], ?_⟩
    ext i
    fin_cases i <;> simp [leftSlide]
    simpa [k] using ht

private theorem det_fderiv_leftSlide_pos (v : E3) :
    0 < LinearMap.det (fderiv ℝ leftSlide v).toLinearMap := by
  set k := shiftWidth (v 1 ^ 2 + v 2 ^ 2)
  have hd := contDiff_leftSlide.differentiable (by simp) v
  have hp : ∀ i : Fin 3, HasFDerivAt (fun z : E3 ↦ z i)
      (EuclideanSpace.proj (𝕜 := ℝ) i : E3 →L[ℝ] ℝ) v :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have hi : ∀ i u, fderiv ℝ leftSlide v u i =
      fderiv ℝ (fun z ↦ leftSlide z i) v u := fun i u ↦
    (DFunLike.congr_fun ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp v hd.hasFDerivAt).fderiv
      u).symm
  have e1 : ∀ u, fderiv ℝ leftSlide v u 1 = u 1 := fun u ↦ by
    rw [hi, show (fun z ↦ leftSlide z 1) = fun z : E3 ↦ z 1 from funext fun z ↦ by simp [leftSlide],
      (hp 1).fderiv]
    rfl
  have e2 : ∀ u, fderiv ℝ leftSlide v u 2 = u 2 := fun u ↦ by
    rw [hi, show (fun z ↦ leftSlide z 2) = fun z : E3 ↦ z 2 from funext fun z ↦ by simp [leftSlide],
      (hp 2).fderiv]
    rfl
  have e0 : fderiv ℝ leftSlide v (EuclideanSpace.single 0 1) 0 =
      1 + k * deriv leftShift (v 0) := by
    have h1 : HasDerivAt (fun t : ℝ ↦ v + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
        (EuclideanSpace.single 0 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).const_add v
    have h2 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (HasFDerivAt.comp_hasDerivAt (l := leftSlide) (0 : ℝ) (by simpa using hd.hasFDerivAt) h1)
    refine h2.unique (((hasDerivAt_shifted k (v 0 + 0)).comp_const_add (v 0) 0)
      |>.congr_of_eventuallyEq (.of_forall fun t ↦ ?_) |>.congr_deriv (by simp))
    simp [leftSlide, k]
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, e0, e1, e2]
  exact shifted_deriv_pos (shiftWidth_mem _) _

private theorem det_fderiv_comp_pos {f g : E3 → E3} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfd : ∀ v, 0 < LinearMap.det (fderiv ℝ f v).toLinearMap)
    (hgd : ∀ v, 0 < LinearMap.det (fderiv ℝ g v).toLinearMap) (v : E3) :
    0 < LinearMap.det (fderiv ℝ (g ∘ f) v).toLinearMap := by
  rw [fderiv_comp v (hg.differentiable (by simp) _) (hf.differentiable (by simp) _)]
  show 0 < LinearMap.det ((fderiv ℝ g (f v)).toLinearMap ∘ₗ (fderiv ℝ f v).toLinearMap)
  rw [LinearMap.det_comp]
  exact mul_pos (hgd _) (hfd _)

private theorem leftMap_spec : ContDiff ℝ ∞ leftMap ∧ Bijective leftMap ∧
    ∀ v, 0 < LinearMap.det (fderiv ℝ leftMap v).toLinearMap := by
  have ho := fun u ↦ lt_of_lt_of_le zero_lt_one (one_le_outerScale u)
  have s := fun c : E3 ↦ contDiff_radialScaleAbout (c := c) contDiff_nestScale
  have d := fun c : E3 ↦
    det_fderiv_radialScaleAbout_pos (c := c) contDiff_nestScale nestScale_pos monotone_nestScale
  have b := fun c : E3 ↦
    radialScaleAbout_bijective (c := c) contDiff_nestScale.continuous nestScale_pos
      monotone_nestScale
  have s1 := (s (planePoint (leftCentres 1) 0)).comp (s (planePoint (leftCentres 2) 0))
  have s0 := (s (planePoint (leftCentres 0) 0)).comp s1
  have so := contDiff_radialScaleAbout (c := (0 : E3)) contDiff_outerScale
  refine ⟨contDiff_leftSlide.comp (so.comp s0), leftSlide_bijective.comp
    ((radialScaleAbout_bijective contDiff_outerScale.continuous ho monotone_outerScale).comp
      ((b _).comp ((b _).comp (b _)))), ?_⟩
  exact det_fderiv_comp_pos (so.comp s0) contDiff_leftSlide
    (det_fderiv_comp_pos s0 so (det_fderiv_comp_pos s1 (s _)
      (det_fderiv_comp_pos (s _) (s _) (d _) (d _)) (d _))
      (det_fderiv_radialScaleAbout_pos contDiff_outerScale ho monotone_outerScale))
    det_fderiv_leftSlide_pos

/-- The reflection in the plane across the axis. -/
def axisMirror (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-v 0, v 1, v 2]

theorem axisMirror_axisMirror (v : EuclideanSpace ℝ (Fin 3)) : axisMirror (axisMirror v) = v := by
  ext i
  fin_cases i <;> simp [axisMirror]

theorem axisMirror_add (v w : EuclideanSpace ℝ (Fin 3)) :
    axisMirror (v + w) = axisMirror v + axisMirror w := by
  ext i
  fin_cases i <;> simp [axisMirror]
  ring

theorem axisMirror_smul (a : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    axisMirror (a • v) = a • axisMirror v := by
  ext i
  fin_cases i <;> simp [axisMirror]

theorem norm_axisMirror (v : EuclideanSpace ℝ (Fin 3)) : ‖axisMirror v‖ = ‖v‖ := by
  simp [axisMirror, EuclideanSpace.norm_eq, Fin.sum_univ_three]

theorem axisMirror_planePoint (x z : ℝ) : axisMirror (planePoint x z) = planePoint (-x) z := by
  ext i
  fin_cases i <;> simp [axisMirror, planePoint]

theorem norm_axisMirror_sub (v : EuclideanSpace ℝ (Fin 3)) (x : ℝ) :
    ‖axisMirror v - planePoint x 0‖ = ‖v - planePoint (-x) 0‖ := by
  rw [← norm_axisMirror (v - planePoint (-x) 0)]
  congr 1
  ext i
  fin_cases i <;> simp [axisMirror, planePoint]
  ring

private def rightMap : E3 → E3 := axisMirror ∘ leftMap ∘ axisMirror

private theorem rightMap_spec : ContDiff ℝ ∞ rightMap ∧ Bijective rightMap ∧
    ∀ v, 0 < LinearMap.det (fderiv ℝ rightMap v).toLinearMap := by
  let M : E3 →L[ℝ] E3 := LinearMap.toContinuousLinearMap
    { toFun := axisMirror, map_add' := axisMirror_add, map_smul' := axisMirror_smul }
  have hM : axisMirror = M := rfl
  obtain ⟨hs, hb, hd⟩ := leftMap_spec
  have hinv : Involutive axisMirror := axisMirror_axisMirror
  refine ⟨(hM ▸ M.contDiff).comp (hs.comp (hM ▸ M.contDiff)),
    hinv.bijective.comp (hb.comp hinv.bijective), fun v ↦ ?_⟩
  have h : HasFDerivAt rightMap (M.comp ((fderiv ℝ leftMap (M v)).comp M)) v :=
    M.hasFDerivAt.comp v (((hs.differentiable (by simp) _).hasFDerivAt).comp v M.hasFDerivAt)
  rw [h.fderiv]
  show 0 < LinearMap.det (M.toLinearMap ∘ₗ ((fderiv ℝ leftMap (M v)).toLinearMap ∘ₗ M.toLinearMap))
  have hMM : LinearMap.det M.toLinearMap * LinearMap.det M.toLinearMap = 1 := by
    rw [← LinearMap.det_comp, show M.toLinearMap ∘ₗ M.toLinearMap = LinearMap.id from
      LinearMap.ext axisMirror_axisMirror, LinearMap.det_id]
  rw [LinearMap.det_comp, LinearMap.det_comp]
  calc (0 : ℝ) < LinearMap.det (fderiv ℝ leftMap (M v)).toLinearMap := hd _
    _ = _ := by linear_combination -(LinearMap.det (fderiv ℝ leftMap (M v)).toLinearMap) * hMM

private theorem exists_move {f : E3 → E3} (h : ContDiff ℝ ∞ f ∧ Bijective f ∧
    ∀ v, 0 < LinearMap.det (fderiv ℝ f v).toLinearMap) :
    ∃ Φ : E3 ≃ₘ[ℝ] E3, ⇑Φ = f :=
  exists_diffeomorph_of_bijective h.1 h.2.1 fun v ↦
    (LinearMap.equivOfDetNeZero _ (h.2.2 v).ne').injective

/-- The move of the nesting with the shrunk pants on the left. -/
def leftMove : EuclideanSpace ℝ (Fin 3) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (exists_move leftMap_spec).choose

/-- The move of the nesting with the shrunk pants on the right. -/
def rightMove : EuclideanSpace ℝ (Fin 3) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (exists_move rightMap_spec).choose

private theorem coe_leftMove : ⇑leftMove = leftMap := (exists_move leftMap_spec).choose_spec

private theorem coe_rightMove : ⇑rightMove = rightMap := (exists_move rightMap_spec).choose_spec

/-- The right move is the mirror image of the left one. -/
theorem rightMove_apply (v : EuclideanSpace ℝ (Fin 3)) :
    rightMove v = axisMirror (leftMove (axisMirror v)) := by
  rw [coe_leftMove, coe_rightMove]
  rfl

/-- The left move is positive. -/
theorem isOrientationPreserving_leftMove :
    IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) leftMove := fun v ↦ by
  refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
  rw [differential, mfderiv_eq_fderiv, coe_leftMove]
  exact leftMap_spec.2.2 v

/-- The right move is positive. -/
theorem isOrientationPreserving_rightMove :
    IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) rightMove := fun v ↦ by
  refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
  rw [differential, mfderiv_eq_fderiv, coe_rightMove]
  exact rightMap_spec.2.2 v

private theorem norm_sub_centre_le {i j : Fin 3} (h : i ≠ j) :
    1 ≤ ‖planePoint (leftCentres i) 0 - planePoint (leftCentres j) 0‖ := by
  rw [planePoint_zero_sub, norm_planePoint_zero]
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | norm_num [leftCentres]

private theorem abs_leftCentres_le (i : Fin 3) : |leftCentres i| ≤ 5 / 2 := by
  fin_cases i <;> norm_num [leftCentres]

private theorem radialScaleAbout_eq_self {c : E3} {f : ℝ → ℝ} {v : E3} (h : f (‖v - c‖ ^ 2) = 1) :
    radialScaleAbout c f v = v := by
  rw [radialScaleAbout, h, one_smul, add_sub_cancel]

private theorem sq_le_of_le {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) : a ^ 2 ≤ b ^ 2 :=
  pow_le_pow_left₀ ha h 2

private theorem leftSqueeze_centre_add (i : Fin 3) {w : E3} (hw : ‖w‖ ≤ 29 / 100) :
    leftSqueeze (planePoint (leftCentres i) 0 + w) =
      planePoint (leftCentres i) 0 + nestScale (‖w‖ ^ 2) • w := by
  set c := planePoint (leftCentres i) 0
  have hh := nestScale_pos (‖w‖ ^ 2)
  have hw' : ‖nestScale (‖w‖ ^ 2) • w‖ ≤ 29 / 100 := by
    rw [norm_smul, Real.norm_of_nonneg hh.le]
    nlinarith [nestScale_le_one (‖w‖ ^ 2), norm_nonneg w]
  have hoth : ∀ j, j ≠ i → ∀ u : E3, ‖u‖ ≤ 29 / 100 →
      radialScaleAbout (planePoint (leftCentres j) 0) nestScale (c + u) = c + u :=
    fun j hj u hu ↦ by
    refine radialScaleAbout_eq_self (nestScale_of_ge (sq_le_of_le (by norm_num) ?_))
    have h2 := norm_sub_centre_le hj.symm
    have : ‖c - planePoint (leftCentres j) 0‖ ≤ ‖c + u - planePoint (leftCentres j) 0‖ + ‖u‖ := by
      have := norm_sub_le (c + u - planePoint (leftCentres j) 0) u
      rwa [show c + u - planePoint (leftCentres j) 0 - u = c - planePoint (leftCentres j) 0 by
        abel] at this
    linarith
  have hself : radialScaleAbout c nestScale (c + w) = c + nestScale (‖w‖ ^ 2) • w := by
    rw [radialScaleAbout, add_sub_cancel_left]
  have hout : radialScaleAbout (0 : E3) outerScale (c + nestScale (‖w‖ ^ 2) • w) =
      c + nestScale (‖w‖ ^ 2) • w := by
    refine radialScaleAbout_eq_self (outerScale_of_le (sq_le_of_le (norm_nonneg _) ?_))
    rw [sub_zero]
    have := norm_add_le c (nestScale (‖w‖ ^ 2) • w)
    rw [show ‖c‖ = |leftCentres i| from norm_planePoint_zero _] at this
    linarith [abs_leftCentres_le i]
  simp only [leftSqueeze, comp_apply]
  fin_cases i
  · rw [hoth 2 (by decide) w hw, hoth 1 (by decide) w hw]
    exact (congrArg _ hself).trans hout
  · rw [hoth 2 (by decide) w hw]
    refine (congrArg _ ((congrArg _ hself).trans (hoth 0 (by decide) _ hw'))).trans hout
  · refine (congrArg _ ((congrArg _ ((congrArg _ hself).trans (hoth 1 (by decide) _ hw'))).trans
      (hoth 0 (by decide) _ hw'))).trans hout

private theorem leftSqueeze_of_off {v : E3}
    (h : ∀ i, 7 / 25 ≤ ‖v - planePoint (leftCentres i) 0‖) :
    leftSqueeze v = outerScale (‖v‖ ^ 2) • v := by
  have hj : ∀ j, radialScaleAbout (planePoint (leftCentres j) 0) nestScale v = v := fun j ↦
    radialScaleAbout_eq_self (nestScale_of_ge (sq_le_of_le (by norm_num) (h j)))
  simp only [leftSqueeze, comp_apply, hj]
  simp [radialScaleAbout]

/-- Near a hole the left move halves radially and puts the centre in place. -/
theorem leftMove_centre_add (i : Fin 3) {w : EuclideanSpace ℝ (Fin 3)} (hw : ‖w‖ ≤ 29 / 100) :
    leftMove (planePoint (leftCentres i) 0 + w) = nestCentre i + nestScale (‖w‖ ^ 2) • w := by
  rw [coe_leftMove, leftMap, comp_apply, leftSqueeze_centre_add i hw]
  have hu : ‖nestScale (‖w‖ ^ 2) • w‖ ≤ 29 / 100 := by
    rw [norm_smul, Real.norm_of_nonneg (nestScale_pos _).le]
    nlinarith [nestScale_le_one (‖w‖ ^ 2), norm_nonneg w, nestScale_pos (‖w‖ ^ 2)]
  generalize nestScale (‖w‖ ^ 2) • w = u at hu
  have hn : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have hu0 : |u 0| ≤ 29 / 100 := by
    simpa using (PiLp.norm_apply_le u (0 : Fin 3)).trans hu
  have hk : shiftWidth (u 1 ^ 2 + u 2 ^ 2) = 1 :=
    shiftWidth_of_le (by nlinarith [norm_nonneg u, sq_nonneg (u 0)])
  have hg : leftShift (leftCentres i + u 0) = nestCentres i - leftCentres i := by
    obtain ⟨ha, hb⟩ := abs_le.1 hu0
    fin_cases i <;> simp [leftCentres, nestCentres]
    · rw [leftShift_of_le (by linarith)]
    · rw [leftShift_of_mem_middle ⟨by linarith, by linarith⟩]; norm_num
    · rw [leftShift_of_mem_right ⟨by linarith, by linarith⟩]; norm_num
  ext j
  fin_cases j <;> simp [leftSlide, planePoint, hk, hg]
  ring

/-- Towards the large sphere the left move scales radially. -/
theorem leftMove_of_far {v : EuclideanSpace ℝ (Fin 3)} (h : 77 / 20 ≤ ‖v‖) :
    leftMove v = outerScale (‖v‖ ^ 2) • v := by
  have hoff : ∀ i, 7 / 25 ≤ ‖v - planePoint (leftCentres i) 0‖ := fun i ↦ by
    have := norm_le_insert' v (planePoint (leftCentres i) 0)
    rw [norm_planePoint_zero] at this
    linarith [abs_leftCentres_le i]
  rw [coe_leftMove, leftMap, comp_apply, leftSqueeze_of_off hoff]
  set w := outerScale (‖v‖ ^ 2) • v
  have hw : 77 / 20 ≤ ‖w‖ := by
    rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans (one_le_outerScale _))]
    nlinarith [one_le_outerScale (‖v‖ ^ 2), norm_nonneg v]
  have hn : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have hzero : shiftWidth (w 1 ^ 2 + w 2 ^ 2) * leftShift (w 0) = 0 := by
    rcases le_or_gt (w 0) (-(193 / 100)) with hx | hx
    · rw [leftShift_of_le hx, mul_zero]
    rcases le_or_gt (73 / 20) (w 0) with hx' | hx'
    · rw [leftShift_of_ge hx', mul_zero]
    have h0 : w 0 ^ 2 ≤ (73 / 20) ^ 2 := sq_le_sq' (by linarith) hx'.le
    have h1 := sq_le_of_le (by norm_num) hw
    rw [shiftWidth_of_ge (by linarith), zero_mul]
  ext j
  fin_cases j <;> simp [leftSlide]
  exact mul_eq_zero.1 hzero

/-- Away from the compressions the left move is the shift along the axis. -/
theorem leftMove_of_between {v : EuclideanSpace ℝ (Fin 3)} (h : ‖v‖ ≤ 97 / 25)
    (hc : ∀ i, 7 / 25 ≤ ‖v - planePoint (leftCentres i) 0‖) :
    leftMove v = !₂[v 0 + shiftWidth (v 1 ^ 2 + v 2 ^ 2) * leftShift (v 0), v 1, v 2] := by
  rw [coe_leftMove, leftMap, comp_apply, leftSqueeze_of_off hc,
    outerScale_of_le (sq_le_of_le (norm_nonneg _) h), one_smul, leftSlide]

/-- The left move multiplies the two coordinates across the axis by one positive factor. -/
theorem exists_pos_leftMove (v : EuclideanSpace ℝ (Fin 3)) :
    ∃ a : ℝ, 0 < a ∧ leftMove v 1 = a * v 1 ∧ leftMove v 2 = a * v 2 := by
  have hr : ∀ (x : ℝ) {f : ℝ → ℝ}, (∀ u, 0 < f u) → ∀ u : E3, ∃ a : ℝ, 0 < a ∧
      radialScaleAbout (planePoint x 0) f u 1 = a * u 1 ∧
      radialScaleAbout (planePoint x 0) f u 2 = a * u 2 := fun x f hf u ↦
    ⟨f (‖u - planePoint x 0‖ ^ 2), hf _, by simp [radialScaleAbout, planePoint],
      by simp [radialScaleAbout, planePoint]⟩
  have h0 : (0 : E3) = planePoint 0 0 := by
    ext j
    fin_cases j <;> simp [planePoint]
  rw [coe_leftMove, leftMap, comp_apply, leftSqueeze]
  simp only [comp_apply]
  rw [h0]
  obtain ⟨a, ha, a1, a2⟩ := hr (leftCentres 2) nestScale_pos v
  set v₁ := radialScaleAbout (planePoint (leftCentres 2) 0) nestScale v
  obtain ⟨b, hb, b1, b2⟩ := hr (leftCentres 1) nestScale_pos v₁
  set v₂ := radialScaleAbout (planePoint (leftCentres 1) 0) nestScale v₁
  obtain ⟨c, hc, c1, c2⟩ := hr (leftCentres 0) nestScale_pos v₂
  set v₃ := radialScaleAbout (planePoint (leftCentres 0) 0) nestScale v₂
  obtain ⟨d, hd, d1, d2⟩ :=
    hr 0 (fun u ↦ zero_lt_one.trans_le (one_le_outerScale u)) v₃
  refine ⟨d * (c * (b * a)), by positivity, ?_, ?_⟩
  · simp [leftSlide, d1, c1, b1, a1, mul_assoc]
  · simp [leftSlide, d2, c2, b2, a2, mul_assoc]

private theorem nestCentres_rev (i : Fin 3) : -nestCentres i.rev = nestCentres i := by
  fin_cases i <;> norm_num [nestCentres, Fin.rev]

private theorem leftCentres_rev (i : Fin 3) : -leftCentres i.rev = rightCentres i := by
  fin_cases i <;> norm_num [leftCentres, rightCentres, Fin.rev]

/-- Near a hole the right move halves radially and puts the centre in place. -/
theorem rightMove_centre_add (i : Fin 3) {w : EuclideanSpace ℝ (Fin 3)} (hw : ‖w‖ ≤ 29 / 100) :
    rightMove (planePoint (rightCentres i) 0 + w) = nestCentre i + nestScale (‖w‖ ^ 2) • w := by
  rw [rightMove_apply, ← leftCentres_rev, axisMirror_add, axisMirror_planePoint, neg_neg,
    leftMove_centre_add i.rev ((norm_axisMirror w).le.trans hw), axisMirror_add, nestCentre,
    axisMirror_planePoint, nestCentres_rev, axisMirror_smul, axisMirror_axisMirror, norm_axisMirror]

/-- Towards the large sphere the right move scales radially. -/
theorem rightMove_of_far {v : EuclideanSpace ℝ (Fin 3)} (h : 77 / 20 ≤ ‖v‖) :
    rightMove v = outerScale (‖v‖ ^ 2) • v := by
  rw [rightMove_apply, leftMove_of_far ((norm_axisMirror v).symm ▸ h), axisMirror_smul,
    axisMirror_axisMirror, norm_axisMirror]

/-- Away from the compressions the right move is the shift along the axis. -/
theorem rightMove_of_between {v : EuclideanSpace ℝ (Fin 3)} (h : ‖v‖ ≤ 97 / 25)
    (hc : ∀ i, 7 / 25 ≤ ‖v - planePoint (rightCentres i) 0‖) :
    rightMove v = !₂[v 0 + shiftWidth (v 1 ^ 2 + v 2 ^ 2) * rightShift (v 0), v 1, v 2] := by
  rw [rightMove_apply, leftMove_of_between ((norm_axisMirror v).trans_le h) fun i ↦ by
    rw [norm_axisMirror_sub, ← Fin.rev_rev i, leftCentres_rev]
    exact hc _]
  ext j
  fin_cases j <;> simp [axisMirror, rightShift]
  ring

/-- The right move multiplies the two coordinates across the axis by one positive factor. -/
theorem exists_pos_rightMove (v : EuclideanSpace ℝ (Fin 3)) :
    ∃ a : ℝ, 0 < a ∧ rightMove v 1 = a * v 1 ∧ rightMove v 2 = a * v 2 := by
  obtain ⟨a, ha, h1, h2⟩ := exists_pos_leftMove (axisMirror v)
  have e : ∀ u : E3, axisMirror u 1 = u 1 ∧ axisMirror u 2 = u 2 := fun u ↦ by simp [axisMirror]
  refine ⟨a, ha, ?_, ?_⟩
  · rw [rightMove_apply, (e _).1, h1, (e v).1]
  · rw [rightMove_apply, (e _).2, h2, (e v).2]

private theorem image_region {f : E3 → E3} (hb : Bijective f) {x : Fin 3 → ℝ}
    (hin : ∀ i (w : E3), ‖w‖ ≤ 29 / 100 →
      f (planePoint (x i) 0 + w) = nestCentre i + nestScale (‖w‖ ^ 2) • w)
    (hout : ∀ v : E3, 77 / 20 ≤ ‖v‖ → f v = outerScale (‖v‖ ^ 2) • v) :
    f '' (closedBall 0 4 \ ⋃ i, ball (planePoint (x i) 0) (1 / 4)) = nestRegion := by
  have hhole : ∀ i v, ‖f v - nestCentre i‖ < 1 / 8 ↔ ‖v - planePoint (x i) 0‖ < 1 / 4 := by
    have key : ∀ i (w : E3), ‖w‖ < 1 / 4 → f (planePoint (x i) 0 + w) =
        nestCentre i + (1 / 2 : ℝ) • w := fun i w hw ↦ by
      rw [hin i w (by linarith), nestScale_of_le (sq_le_of_le (norm_nonneg _) (by linarith))]
    intro i v
    constructor <;> intro hv
    · set w := (2 : ℝ) • (f v - nestCentre i)
      have hw : ‖w‖ < 1 / 4 := by
        rw [norm_smul, Real.norm_ofNat]
        linarith
      have : f (planePoint (x i) 0 + w) = f v := by
        rw [key i w hw, smul_smul]
        norm_num
      rwa [← hb.injective this, add_sub_cancel_left]
    · have := key i _ hv
      rw [add_sub_cancel] at this
      rw [this, add_sub_cancel_left, norm_smul]
      norm_num
      linarith
  have hball : ∀ v, ‖f v‖ ≤ 5 ↔ ‖v‖ ≤ 4 := by
    have key : ∀ v : E3, 4 ≤ ‖v‖ → f v = (5 / 4 : ℝ) • v := fun v hv ↦ by
      rw [hout v (by linarith), outerScale_of_ge (sq_le_of_le (by norm_num) (by linarith))]
    intro v
    constructor <;> intro hv <;> by_contra hlt <;> rw [not_le] at hlt
    · rw [key v hlt.le, norm_smul] at hv
      norm_num at hv
      linarith
    · set u := (4 / 5 : ℝ) • f v
      have hu : 4 < ‖u‖ := by
        rw [norm_smul]
        norm_num
        linarith
      have : f u = f v := by
        rw [key u hu.le, smul_smul]
        norm_num
      rw [← hb.injective this] at hv
      linarith
  ext p
  obtain ⟨v, rfl⟩ := hb.surjective p
  rw [hb.injective.mem_set_image, mem_nestRegion, hball]
  simp only [Set.mem_sdiff, mem_closedBall, mem_iUnion, mem_ball, dist_eq_norm, sub_zero,
    not_exists, ← not_lt, hhole]

/-- The left move carries its nesting onto the region of the nest. -/
theorem image_leftMove :
    leftMove '' (closedBall 0 4 \ ⋃ i, ball (planePoint (leftCentres i) 0) (1 / 4)) =
      nestDomain.carrier :=
  image_region leftMove.bijective (fun i _ ↦ leftMove_centre_add i) fun _ ↦ leftMove_of_far

/-- The right move carries its nesting onto the region of the nest. -/
theorem image_rightMove :
    rightMove '' (closedBall 0 4 \ ⋃ i, ball (planePoint (rightCentres i) 0) (1 / 4)) =
      nestDomain.carrier :=
  image_region rightMove.bijective (fun i _ ↦ rightMove_centre_add i) fun _ ↦ rightMove_of_far

end Canon.RoundPants

end
