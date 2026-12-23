import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransitionSlope
import Canon.Other.Proofs.Lemmas.Manifold.Radial.Scale
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.Region

/-!
# The move of the collar of a cylinder onto round pants

A positive diffeomorphism of space carries the spherical shell between the radii `1/4` and `1` onto
the ball of radius five without the ball of radius `1/8` about `(-5/2, 0, 0)`: a radial scaling
about the origin halves the inner and enlarges the outer sphere, and a shift along the axis, fixed
near the large sphere, puts the small ball in place.

## Main definitions

* `Canon.RoundPants.cylinderMove`.

## Main results

* `Canon.RoundPants.image_cylinderMove`, `Canon.RoundPants.cylinderMove_apply`;
* `Canon.RoundPants.isOrientationPreserving_cylinderMove`,
  `Canon.RoundPants.exists_pos_cylinderMove`.
-/

noncomputable section

open Set Metric Function
open scoped Manifold ContDiff Topology

namespace Canon.RoundPants

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The factor about the origin as a function of the squared distance: one half up to `51/100`,
five from `49/50`. -/
def cylinderStretch (u : ℝ) : ℝ :=
  1 / 2 + 9 / 2 * Real.smoothTransition ((u - (51 / 100) ^ 2) / ((49 / 50) ^ 2 - (51 / 100) ^ 2))

theorem contDiff_cylinderStretch : ContDiff ℝ ∞ cylinderStretch :=
  contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop)))

theorem cylinderStretch_pos (u : ℝ) : 0 < cylinderStretch u := by
  rw [cylinderStretch]
  linarith [Real.smoothTransition.nonneg
    ((u - (51 / 100) ^ 2) / ((49 / 50) ^ 2 - (51 / 100) ^ 2))]

theorem monotone_cylinderStretch : Monotone cylinderStretch := fun u v h ↦ by
  have := Real.smoothTransition.monotone (div_le_div_of_nonneg_right
    (sub_le_sub_right h ((51 / 100 : ℝ) ^ 2))
    (show (0 : ℝ) ≤ (49 / 50) ^ 2 - (51 / 100) ^ 2 by norm_num))
  simp only [cylinderStretch]
  linarith

theorem cylinderStretch_of_le {u : ℝ} (h : u ≤ (51 / 100) ^ 2) : cylinderStretch u = 1 / 2 := by
  rw [cylinderStretch, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))]
  ring

theorem cylinderStretch_of_ge {u : ℝ} (h : (49 / 50) ^ 2 ≤ u) : cylinderStretch u = 5 := by
  rw [cylinderStretch,
    Real.smoothTransition.one_of_one_le ((one_le_div (by norm_num)).2 (by linarith))]
  ring

/-- The weight of the shift at a squared distance from the axis: one up to `1/4`, zero from one. -/
private def slideWidth (u : ℝ) : ℝ := 1 - Real.smoothTransition ((u - 1 / 4) / (3 / 4))

/-- The profile of the shift along the axis: one on `[-227/100, 3/10]`, zero up to `-93/20` and
from `43/10`. -/
private def slideBump (z : ℝ) : ℝ :=
  Real.smoothTransition ((z + 93 / 20) / (119 / 50)) - Real.smoothTransition ((z - 3 / 10) / 4)

private theorem slideWidth_mem (u : ℝ) : slideWidth u ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (Real.smoothTransition.le_one _),
    sub_le_self _ (Real.smoothTransition.nonneg _)⟩

private theorem slideWidth_of_le {u : ℝ} (h : u ≤ 1 / 4) : slideWidth u = 1 := by
  rw [slideWidth, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)), sub_zero]

private theorem slideWidth_of_ge {u : ℝ} (h : 1 ≤ u) : slideWidth u = 0 := by
  rw [slideWidth, Real.smoothTransition.one_of_one_le ((one_le_div (by norm_num)).2 (by linarith)),
    sub_self]

private theorem slideBump_mem (z : ℝ) : slideBump z ∈ Icc (0 : ℝ) 1 := by
  refine ⟨?_, (sub_le_self _ (Real.smoothTransition.nonneg _)).trans
    (Real.smoothTransition.le_one _)⟩
  rcases le_or_gt z (3 / 10) with h | h
  · rw [slideBump, Real.smoothTransition.zero_of_nonpos (x := (z - 3 / 10) / 4) (by linarith),
      sub_zero]
    exact Real.smoothTransition.nonneg _
  · exact sub_nonneg.2 (Real.smoothTransition.monotone (by linarith))

private theorem slideBump_of_mem {z : ℝ} (h : z ∈ Icc (-(227 / 100) : ℝ) (3 / 10)) :
    slideBump z = 1 := by
  rw [slideBump, Real.smoothTransition.one_of_one_le (by linarith [h.1]),
    Real.smoothTransition.zero_of_nonpos (by linarith [h.2]), sub_zero]

private theorem slideBump_of_notMem {z : ℝ} (h : z ∉ Ioo (-(93 / 20) : ℝ) (43 / 10)) :
    slideBump z = 0 := by
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at h
  rcases h with h | h
  · rw [slideBump, Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]
  · rw [slideBump, Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith), sub_self]

private theorem contDiff_slideBump : ContDiff ℝ ∞ slideBump :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).sub
    (Real.smoothTransition.contDiff.comp (by fun_prop))

private theorem abs_deriv_slideBump_le (z : ℝ) : |deriv slideBump z| ≤ 1 := by
  have hd : ∀ a b : ℝ, HasDerivAt (fun x : ℝ ↦ Real.smoothTransition ((x + a) / b))
      (deriv Real.smoothTransition ((z + a) / b) * (1 / b)) z := fun a b ↦
    HasDerivAt.comp z (((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
      _).hasDerivAt) (((hasDerivAt_id z).add_const a).div_const b)
  have h2 := hd (-(3 / 10)) 4
  simp only [← sub_eq_add_neg] at h2
  have h := (hd (93 / 20) (119 / 50)).fun_sub h2
  rw [show slideBump = fun x ↦ Real.smoothTransition ((x + 93 / 20) / (119 / 50)) -
    Real.smoothTransition ((x - 3 / 10) / 4) from rfl, h.deriv, abs_le]
  have n1 := Real.smoothTransition.monotone.deriv_nonneg (x := (z + 93 / 20) / (119 / 50))
  have n2 := Real.smoothTransition.monotone.deriv_nonneg (x := (z - 3 / 10) / 4)
  have b1 := deriv_smoothTransition_le_two ((z + 93 / 20) / (119 / 50))
  have b2 := deriv_smoothTransition_le_two ((z - 3 / 10) / 4)
  constructor <;> linarith

/-- One fifth of the shift. -/
private def slideValue (p : (ℝ × ℝ) × ℝ) : ℝ :=
  -1 / 2 * slideWidth (p.1.1 ^ 2 + p.1.2 ^ 2) * slideBump p.2

private theorem slideValue_mem (p : (ℝ × ℝ) × ℝ) : slideValue p ∈ Icc (-1 / 2 : ℝ) 0 := by
  obtain ⟨a, b⟩ := slideWidth_mem (p.1.1 ^ 2 + p.1.2 ^ 2)
  obtain ⟨c, d⟩ := slideBump_mem p.2
  constructor <;> simp only [slideValue] <;> nlinarith [mul_le_one₀ b c d, mul_nonneg a c]

private theorem contDiff_slideValue : ContDiff ℝ ∞ slideValue := by
  unfold slideValue slideWidth
  exact (contDiff_const.mul (contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (by fun_prop)))).mul (contDiff_slideBump.comp contDiff_snd)

private theorem hasDerivAt_slideValue (y : ℝ × ℝ) (z : ℝ) :
    HasDerivAt (fun z ↦ slideValue (y, z))
      (-1 / 2 * slideWidth (y.1 ^ 2 + y.2 ^ 2) * deriv slideBump z) z :=
  ((contDiff_slideBump.differentiable (by simp) z).hasDerivAt).const_mul
    (-1 / 2 * slideWidth (y.1 ^ 2 + y.2 ^ 2))

private theorem abs_deriv_slideValue_le (y : ℝ × ℝ) (z : ℝ) :
    |-1 / 2 * slideWidth (y.1 ^ 2 + y.2 ^ 2) * deriv slideBump z| ≤ 1 / 2 := by
  obtain ⟨a, b⟩ := slideWidth_mem (y.1 ^ 2 + y.2 ^ 2)
  have h := abs_deriv_slideBump_le z
  rw [abs_mul, abs_mul, abs_of_nonneg a]
  norm_num
  nlinarith [abs_nonneg (deriv slideBump z)]

private theorem exists_step : ∃ Φ : ((ℝ × ℝ) × ℝ) ≃ₘ[ℝ] ((ℝ × ℝ) × ℝ),
    ∀ p, Φ p = (p.1, p.2 + slideValue p) := by
  refine exists_diffeomorph_fibre contDiff_slideValue fun ⟨y, z⟩ w ↦ ?_
  have h := ((contDiff_slideValue.differentiable (by simp) (y, z)).hasFDerivAt.comp z
    (hasFDerivAt_prodMk_right y z)).unique (hasDerivAt_slideValue y z).hasFDerivAt
  have h' := DFunLike.congr_fun h w
  simp at h'
  rw [h', norm_mul, mul_comm ‖w‖, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_deriv_slideValue_le y z) (norm_nonneg w)

private def slideStep : ((ℝ × ℝ) × ℝ) ≃ₘ[ℝ] ((ℝ × ℝ) × ℝ) :=
  exists_step.choose

private theorem slideStep_apply (p : (ℝ × ℝ) × ℝ) : slideStep p = (p.1, p.2 + slideValue p) :=
  exists_step.choose_spec p

private theorem strictMono_slideStep (y : ℝ × ℝ) :
    StrictMono fun z ↦ z + slideValue (y, z) :=
  strictMono_of_hasDerivAt_pos (fun z ↦ (hasDerivAt_id z).add (hasDerivAt_slideValue y z))
    fun z ↦ by linarith [(abs_le.1 (abs_deriv_slideValue_le y z)).1]

private def slideFibre : ((ℝ × ℝ) × ℝ) ≃ₘ[ℝ] ((ℝ × ℝ) × ℝ) :=
  slideStep.trans (slideStep.trans (slideStep.trans (slideStep.trans slideStep)))

private theorem slideFibre_apply (p : (ℝ × ℝ) × ℝ) :
    slideFibre p = slideStep (slideStep (slideStep (slideStep (slideStep p)))) :=
  rfl

private theorem slideFibre_spec : (∀ p, (slideFibre p).1 = p.1) ∧
    (∀ y, StrictMono fun z ↦ (slideFibre (y, z)).2) ∧
    (∀ y z, y.1 ^ 2 + y.2 ^ 2 ≤ 1 / 4 → |z| ≤ 13 / 50 → slideFibre (y, z) = (y, z + -5 / 2)) ∧
    (∀ y z, 1 ≤ y.1 ^ 2 + y.2 ^ 2 ∨ z ∉ Ioo (-(93 / 20) : ℝ) (43 / 10) →
      slideFibre (y, z) = (y, z)) ∧
    ∀ p, (slideFibre p).2 ∈ Icc (p.2 - 5 / 2) p.2 := by
  refine ⟨fun p ↦ by simp [slideFibre_apply, slideStep_apply], fun y ↦ ?_,
    fun y z hy hz ↦ ?_, fun y z h ↦ ?_, fun p ↦ ?_⟩
  · have h := strictMono_slideStep y
    simpa [slideFibre_apply, slideStep_apply, comp_def] using
      (h.comp (h.comp (h.comp (h.comp h))))
  · obtain ⟨h1, h2⟩ := abs_le.1 hz
    have he : ∀ k : ℝ, 0 ≤ k → k ≤ 2 → slideStep (y, z - k) = (y, z - (k + 1 / 2)) := fun k a b ↦ by
      rw [slideStep_apply, slideValue, slideWidth_of_le hy,
        slideBump_of_mem ⟨by linarith, by linarith⟩]
      exact Prod.ext rfl (by ring)
    have e0 : slideStep (y, z) = (y, z - 1 / 2) := by simpa using he 0 le_rfl (by norm_num)
    rw [slideFibre_apply, e0, he _ (by norm_num) (by norm_num), he _ (by norm_num) (by norm_num),
      he _ (by norm_num) (by norm_num), he _ (by norm_num) (by norm_num)]
    exact Prod.ext rfl (by ring)
  · have he : slideStep (y, z) = (y, z) := by
      rw [slideStep_apply, slideValue]
      rcases h with h | h
      · simp [slideWidth_of_ge h]
      · simp [slideBump_of_notMem h]
    simp only [slideFibre_apply, he]
  · have he : ∀ q, (slideStep q).2 ∈ Icc (q.2 - 1 / 2) q.2 := fun q ↦ by
      rw [slideStep_apply]
      exact ⟨by linarith [(slideValue_mem q).1], by linarith [(slideValue_mem q).2]⟩
    obtain ⟨a₁, b₁⟩ := he p
    obtain ⟨a₂, b₂⟩ := he (slideStep p)
    obtain ⟨a₃, b₃⟩ := he (slideStep (slideStep p))
    obtain ⟨a₄, b₄⟩ := he (slideStep (slideStep (slideStep p)))
    obtain ⟨a₅, b₅⟩ := he (slideStep (slideStep (slideStep (slideStep p))))
    rw [slideFibre_apply]
    exact ⟨by linarith, by linarith⟩

/-- The shift along the axis of the move of the collar: it translates the small ball about the
origin by `-5/2` and fixes the points far from the origin or from the axis. -/
def cylinderSlide (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(slideFibre ((v 1, v 2), v 0)).2, v 1, v 2]

private def slideBack (v : E3) : E3 :=
  !₂[(slideFibre.symm ((v 1, v 2), v 0)).2, v 1, v 2]

theorem cylinderSlide_one (v : EuclideanSpace ℝ (Fin 3)) : cylinderSlide v 1 = v 1 := by
  simp [cylinderSlide]

theorem cylinderSlide_two (v : EuclideanSpace ℝ (Fin 3)) : cylinderSlide v 2 = v 2 := by
  simp [cylinderSlide]

/-- Along each line parallel to the axis the shift keeps the order. -/
theorem strictMono_cylinderSlide (a b : ℝ) :
    StrictMono fun x ↦ cylinderSlide !₂[x, a, b] 0 := by
  simpa [cylinderSlide] using slideFibre_spec.2.1 (a, b)

private theorem slideBack_cylinderSlide (v : E3) : slideBack (cylinderSlide v) = v := by
  have h : ((v 1, v 2), (slideFibre ((v 1, v 2), v 0)).2) = slideFibre ((v 1, v 2), v 0) :=
    Prod.ext (slideFibre_spec.1 ((v 1, v 2), v 0)).symm rfl
  ext i
  fin_cases i <;> simp [slideBack, cylinderSlide, h]

private theorem cylinderSlide_slideBack (v : E3) : cylinderSlide (slideBack v) = v := by
  have h : ((v 1, v 2), (slideFibre.symm ((v 1, v 2), v 0)).2) =
      slideFibre.symm ((v 1, v 2), v 0) := by
    refine Prod.ext ?_ rfl
    conv_lhs => rw [show (v 1, v 2) = ((v 1, v 2), v 0).1 from rfl,
      ← slideFibre.apply_symm_apply ((v 1, v 2), v 0)]
    exact slideFibre_spec.1 _
  ext i
  fin_cases i <;> simp [slideBack, cylinderSlide, h]

theorem bijective_cylinderSlide : Bijective cylinderSlide :=
  bijective_iff_has_inverse.2 ⟨slideBack, slideBack_cylinderSlide, cylinderSlide_slideBack⟩

private theorem contDiff_read {Φ : ((ℝ × ℝ) × ℝ) ≃ₘ[ℝ] ((ℝ × ℝ) × ℝ)} :
    ContDiff ℝ ∞ fun v : E3 ↦ (!₂[(Φ ((v 1, v 2), v 0)).2, v 1, v 2] : E3) := by
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun v : E3 ↦ v i := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  refine contDiff_euclidean.2 fun i ↦ ?_
  fin_cases i
  exacts [contDiff_snd.comp (Φ.contMDiff.contDiff.comp (((hc 1).prodMk (hc 2)).prodMk (hc 0))),
    hc 1, hc 2]

theorem contDiff_cylinderSlide : ContDiff ℝ ∞ cylinderSlide :=
  contDiff_read

private theorem contDiff_slideBack : ContDiff ℝ ∞ slideBack :=
  contDiff_read

/-- Away from the axis the shift is the identity. -/
theorem cylinderSlide_of_off_axis {v : EuclideanSpace ℝ (Fin 3)}
    (h : 1 ≤ v 1 ^ 2 + v 2 ^ 2) : cylinderSlide v = v := by
  have h0 := slideFibre_spec.2.2.2.1 (v 1, v 2) (v 0) (.inl h)
  ext i
  fin_cases i <;> simp [cylinderSlide, h0]

/-- The shift moves points backwards by at most `5/2`. -/
theorem cylinderSlide_zero_mem (v : EuclideanSpace ℝ (Fin 3)) :
    cylinderSlide v 0 ∈ Icc (v 0 - 5 / 2) (v 0) := by
  simpa [cylinderSlide] using slideFibre_spec.2.2.2.2 ((v 1, v 2), v 0)

/-- Far from the origin the shift is the identity. -/
theorem cylinderSlide_of_far {v : EuclideanSpace ℝ (Fin 3)} (h : 477 / 100 ≤ ‖v‖) :
    cylinderSlide v = v := by
  have hn : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have h2 : (477 / 100 : ℝ) ^ 2 ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (by norm_num) h 2
  have h0 := slideFibre_spec.2.2.2.1 (v 1, v 2) (v 0) (by
    rcases le_or_gt (1 : ℝ) (v 1 ^ 2 + v 2 ^ 2) with hw | hw
    · exact .inl hw
    · refine .inr fun hz ↦ ?_
      nlinarith [hz.1, hz.2])
  ext i
  fin_cases i <;> simp [cylinderSlide, h0]

/-- About the origin the shift is the translation by `-5/2` along the axis. -/
theorem cylinderSlide_of_norm_le {v : EuclideanSpace ℝ (Fin 3)} (h : ‖v‖ ≤ 13 / 50) :
    cylinderSlide v = v + planePoint (-5 / 2) 0 := by
  have hn : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have h2 : ‖v‖ ^ 2 ≤ (13 / 50 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  have h0 := abs_le.1 ((PiLp.norm_apply_le v 0).trans h)
  have h1 := slideFibre_spec.2.2.1 (v 1, v 2) (v 0) (by nlinarith) (abs_le.2 h0)
  ext i
  fin_cases i <;> simp [cylinderSlide, planePoint, h1]

/-- The differential of the shift has positive determinant. -/
theorem det_fderiv_cylinderSlide_pos (v : EuclideanSpace ℝ (Fin 3)) :
    0 < LinearMap.det (fderiv ℝ cylinderSlide v).toLinearMap := by
  have hne : ∀ w, LinearMap.det (fderiv ℝ cylinderSlide w).toLinearMap ≠ 0 := fun w h0 ↦ by
    have hl := fderiv_comp w (contDiff_slideBack.differentiable (by simp) (cylinderSlide w))
      (contDiff_cylinderSlide.differentiable (by simp) w)
    rw [show slideBack ∘ cylinderSlide = id from funext slideBack_cylinderSlide, fderiv_id] at hl
    have hdet := congrArg (fun L : E3 →L[ℝ] E3 ↦ LinearMap.det L.toLinearMap) hl
    simp only [ContinuousLinearMap.coe_id, LinearMap.det_id] at hdet
    rw [show ((fderiv ℝ slideBack (cylinderSlide w)).comp (fderiv ℝ cylinderSlide w)).toLinearMap =
      (fderiv ℝ slideBack (cylinderSlide w)).toLinearMap ∘ₗ
        (fderiv ℝ cylinderSlide w).toLinearMap from rfl, LinearMap.det_comp, h0, mul_zero] at hdet
    exact one_ne_zero hdet
  have hfar : fderiv ℝ cylinderSlide (EuclideanSpace.single 0 5) = ContinuousLinearMap.id ℝ E3 := by
    rw [Filter.EventuallyEq.fderiv_eq (f := id), fderiv_id]
    refine Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds
      (show (477 / 100 : ℝ) < ‖EuclideanSpace.single (0 : Fin 3) (5 : ℝ)‖ by norm_num))
      fun w hw ↦ cylinderSlide_of_far (le_of_lt hw)
  have hc : Continuous fun w ↦ LinearMap.det (fderiv ℝ cylinderSlide w).toLinearMap :=
    ContinuousLinearMap.continuous_det.comp (contDiff_cylinderSlide.continuous_fderiv (by simp))
  by_contra hv
  obtain ⟨w, hw⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨v, not_lt.1 hv⟩
    ⟨EuclideanSpace.single 0 5, by rw [hfar]; simp⟩
  exact hne w hw

private def cylinderMap : E3 → E3 := cylinderSlide ∘ radialScaleAbout 0 cylinderStretch

private theorem det_fderiv_cylinderMap_pos (v : E3) :
    0 < LinearMap.det (fderiv ℝ cylinderMap v).toLinearMap := by
  rw [cylinderMap, fderiv_comp v (contDiff_cylinderSlide.differentiable (by simp) _)
    ((contDiff_radialScaleAbout contDiff_cylinderStretch).differentiable (by simp) _)]
  show 0 < LinearMap.det ((fderiv ℝ cylinderSlide _).toLinearMap ∘ₗ
    (fderiv ℝ (radialScaleAbout 0 cylinderStretch) v).toLinearMap)
  rw [LinearMap.det_comp]
  exact mul_pos (det_fderiv_cylinderSlide_pos _) (det_fderiv_radialScaleAbout_pos
    contDiff_cylinderStretch cylinderStretch_pos monotone_cylinderStretch _)

private theorem exists_move : ∃ Φ : E3 ≃ₘ[ℝ] E3, ⇑Φ = cylinderMap :=
  exists_diffeomorph_of_bijective
    (contDiff_cylinderSlide.comp (contDiff_radialScaleAbout contDiff_cylinderStretch))
    (bijective_cylinderSlide.comp (radialScaleAbout_bijective contDiff_cylinderStretch.continuous
      cylinderStretch_pos monotone_cylinderStretch))
    fun v ↦ (LinearMap.equivOfDetNeZero _ (det_fderiv_cylinderMap_pos v).ne').injective

/-- The move of the collar of a cylinder onto the region of the pants. -/
def cylinderMove : EuclideanSpace ℝ (Fin 3) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  exists_move.choose

private theorem coe_cylinderMove : ⇑cylinderMove = cylinderMap := exists_move.choose_spec

/-- The move scales radially and then shifts along the axis. -/
theorem cylinderMove_apply (v : EuclideanSpace ℝ (Fin 3)) :
    cylinderMove v = cylinderSlide (cylinderStretch (‖v‖ ^ 2) • v) := by
  rw [coe_cylinderMove, cylinderMap, comp_apply, radialScaleAbout, sub_zero, zero_add]

/-- The move is positive. -/
theorem isOrientationPreserving_cylinderMove :
    IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) cylinderMove :=
  fun v ↦ by
  refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
  rw [differential, mfderiv_eq_fderiv, coe_cylinderMove]
  exact det_fderiv_cylinderMap_pos v

/-- The move multiplies the two coordinates across the axis by one positive factor. -/
theorem exists_pos_cylinderMove (v : EuclideanSpace ℝ (Fin 3)) :
    ∃ a : ℝ, 0 < a ∧ cylinderMove v 1 = a * v 1 ∧ cylinderMove v 2 = a * v 2 :=
  ⟨cylinderStretch (‖v‖ ^ 2), cylinderStretch_pos _,
    by simp [cylinderMove_apply, cylinderSlide_one],
    by simp [cylinderMove_apply, cylinderSlide_two]⟩

private theorem image_radialScale :
    radialScaleAbout (0 : E3) cylinderStretch '' {v | ‖v‖ ∈ Icc (1 / 4 : ℝ) 1} =
      closedBall 0 5 \ ball 0 (1 / 8) := by
  have hn : ∀ v : E3, ‖radialScaleAbout (0 : E3) cylinderStretch v‖ =
      cylinderStretch (‖v‖ ^ 2) * ‖v‖ := fun v ↦ by
    simpa using norm_radialScaleAbout_sub (c := (0 : E3)) cylinderStretch_pos v
  have hs : StrictMonoOn (fun t ↦ cylinderStretch (t ^ 2) * t) (Ici 0) := fun a ha b _ hab ↦
    (mul_le_mul_of_nonneg_right (monotone_cylinderStretch (pow_le_pow_left₀ ha hab.le 2)) ha)
      |>.trans_lt (mul_lt_mul_of_pos_left hab (cylinderStretch_pos _))
  have h4 : cylinderStretch ((1 / 4) ^ 2) * (1 / 4) = 1 / 8 := by
    rw [cylinderStretch_of_le (by norm_num)]; norm_num
  have h1 : cylinderStretch ((1 : ℝ) ^ 2) * 1 = 5 := by
    rw [cylinderStretch_of_ge (by norm_num)]; norm_num
  ext w
  obtain ⟨v, rfl⟩ := (radialScaleAbout_bijective (c := (0 : E3))
    contDiff_cylinderStretch.continuous cylinderStretch_pos monotone_cylinderStretch).2 w
  rw [(radialScaleAbout_injective cylinderStretch_pos monotone_cylinderStretch).mem_set_image]
  simp only [mem_ofPred_eq, mem_Icc, mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt,
    hn]
  have e4 := hs.le_iff_le (show (1 / 4 : ℝ) ∈ Ici 0 by norm_num)
    (show ‖v‖ ∈ Ici 0 from norm_nonneg v)
  have e1 := hs.le_iff_le (show ‖v‖ ∈ Ici 0 from norm_nonneg v) (show (1 : ℝ) ∈ Ici 0 by norm_num)
  simp only [h4, h1] at e4 e1
  rw [e4, e1]
  exact and_comm

/-- The move carries the shell between the radii `1/4` and `1` onto the large ball without the
small one. -/
theorem image_cylinderMove : cylinderMove '' {v | ‖v‖ ∈ Icc (1 / 4 : ℝ) 1} =
    closedBall 0 5 \ ball (planePoint (-5 / 2) 0) (1 / 8) := by
  rw [coe_cylinderMove, cylinderMap, image_comp, image_radialScale,
    image_sdiff bijective_cylinderSlide.1]
  congr 1
  · ext w
    obtain ⟨v, rfl⟩ := bijective_cylinderSlide.2 w
    rw [bijective_cylinderSlide.1.mem_set_image, mem_closedBall_zero_iff, mem_closedBall_zero_iff]
    constructor <;> intro h <;> by_contra hlt
    · exact hlt (((bijective_cylinderSlide.1
        (cylinderSlide_of_far (le_trans (by norm_num) (not_le.1 hlt).le))) ▸ h :))
    · rw [cylinderSlide_of_far (le_trans (by norm_num) (not_le.1 hlt).le)] at h
      exact hlt h
  · have he : cylinderSlide '' ball 0 (1 / 8) = (· + planePoint (-5 / 2) 0) '' ball 0 (1 / 8) :=
      image_congr fun v hv ↦ cylinderSlide_of_norm_le (by
        linarith [mem_ball_zero_iff.1 hv])
    rw [he, image_add_right]
    ext v
    simp [dist_eq_norm, sub_eq_add_neg]

end Canon.RoundPants

end
