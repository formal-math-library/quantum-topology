/-
A radial diffeomorphism of the plane which near the origin changes central coordinates to
stereographic ones.
-/
import Canon.Lemmas.Manifold.ConnectedSum.Radial
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.RibbonGraph.SmoothStep
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Central and stereographic coordinates of a sphere

Central projection from the centre of a unit sphere onto a tangent plane and stereographic
projection differ on the tangent plane by the radial map `w ↦ w / (1 + √(1 + |w|²))`, whose image
is the unit disc.  This file gives a diffeomorphism of the whole plane equal to that map where
`|w| ≤ 2`.

## Main definitions

* `BordismPresentation.ModularFunctor.blendFactor`, `blendDiffeomorph`.
-/

open scoped Manifold ContDiff Topology
open Set Filter RibbonGraphB Function

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The factor of the radial map: `1 / (1 + √(1 + t))` up to `4` and `1` from `9` on. -/
def blendFactor (t : ℝ) : ℝ :=
  (1 - smoothStep 4 9 t) * (1 + √(1 + t))⁻¹ + smoothStep 4 9 t

theorem blendFactor_of_le {t : ℝ} (h : t ≤ 4) : blendFactor t = (1 + √(1 + t))⁻¹ := by
  simp [blendFactor, smoothStep_of_le (by norm_num : (4 : ℝ) < 9) h]

theorem blendFactor_of_ge {t : ℝ} (h : 9 ≤ t) : blendFactor t = 1 := by
  simp [blendFactor, smoothStep_of_ge (by norm_num : (4 : ℝ) < 9) h]

theorem blendFactor_pos (t : ℝ) : 0 < blendFactor t := by
  have h1 : 0 < (1 + √(1 + t))⁻¹ := by positivity
  have h2 := smoothStep_nonneg 4 9 t
  have h3 := smoothStep_le_one 4 9 t
  unfold blendFactor
  rcases h2.eq_or_lt with h | h
  · rw [← h]
    simpa using h1
  · nlinarith

theorem contDiffAt_blendFactor {t : ℝ} (ht : 0 ≤ t) : ContDiffAt ℝ ∞ blendFactor t := by
  have hs : ContDiffAt ℝ ∞ (smoothStep 4 9) t := (contDiff_smoothStep 4 9).contDiffAt
  have hr : ContDiffAt ℝ ∞ (fun s => √(1 + s)) t :=
    (contDiffAt_const.add contDiffAt_id).sqrt (by positivity)
  exact ((contDiffAt_const.sub hs).mul
    ((contDiffAt_const.add hr).inv (by positivity))).add hs

/-- The radius of the image of a point at the radius `r`. -/
def blendRadius (r : ℝ) : ℝ :=
  r * blendFactor (r ^ 2)

theorem contDiff_blendRadius : ContDiff ℝ ∞ blendRadius :=
  contDiff_iff_contDiffAt.2 fun r =>
    contDiffAt_id.mul
      ((contDiffAt_blendFactor (sq_nonneg r)).comp r (f := fun x => x ^ 2) (contDiffAt_id.pow 2))

theorem deriv_blendRadius_pos {r : ℝ} (hr : 0 ≤ r) : 0 < deriv blendRadius r := by
  have hs : HasDerivAt (fun r => smoothStep 4 9 (r ^ 2))
      (deriv (smoothStep 4 9) (r ^ 2) * (2 * r)) r := by
    have h := ((contDiff_smoothStep 4 9).differentiable (by simp) (r ^ 2)).hasDerivAt.comp r
      ((hasDerivAt_pow 2 r))
    simpa [Function.comp_def] using h
  have hpos : (0 : ℝ) < 1 + r ^ 2 := by positivity
  have hq := Real.sq_sqrt hpos.le
  have hq1 : 0 < √(1 + r ^ 2) := Real.sqrt_pos.2 hpos
  have hroot : HasDerivAt (fun r : ℝ => √(1 + r ^ 2)) (r / √(1 + r ^ 2)) r := by
    have h := ((hasDerivAt_pow 2 r).const_add 1).sqrt hpos.ne'
    refine h.congr_deriv ?_
    field_simp
    norm_num
  have hq2 : (1 + √(1 + r ^ 2)) ≠ 0 := by positivity
  have hh : HasDerivAt (fun r : ℝ => r * (1 + √(1 + r ^ 2))⁻¹)
      ((√(1 + r ^ 2) * (1 + √(1 + r ^ 2)))⁻¹) r := by
    refine ((hasDerivAt_id r).mul ((hroot.const_add 1).inv hq2)).congr_deriv ?_
    simp only [id_eq, Pi.inv_apply]
    field_simp
    nlinarith
  have hd : HasDerivAt blendRadius
      ((1 - smoothStep 4 9 (r ^ 2)) * (√(1 + r ^ 2) * (1 + √(1 + r ^ 2)))⁻¹ +
        smoothStep 4 9 (r ^ 2) +
        deriv (smoothStep 4 9) (r ^ 2) * (2 * r) * (r - r * (1 + √(1 + r ^ 2))⁻¹)) r := by
    have h := ((hs.const_sub 1).mul hh).add (hs.mul (hasDerivAt_id r))
    have e : blendRadius = fun r => (1 - smoothStep 4 9 (r ^ 2)) * (r * (1 + √(1 + r ^ 2))⁻¹) +
        smoothStep 4 9 (r ^ 2) * r := by
      funext r
      simp only [blendRadius, blendFactor]
      ring
    rw [e]
    refine h.congr_deriv ?_
    simp only [id_eq]
    ring
  rw [hd.deriv]
  have h0 := deriv_smoothStep_nonneg (by norm_num : (4 : ℝ) < 9) (r ^ 2)
  have h1 := smoothStep_le_one 4 9 (r ^ 2)
  have h2 := smoothStep_nonneg 4 9 (r ^ 2)
  have h3 : 0 < (√(1 + r ^ 2) * (1 + √(1 + r ^ 2)))⁻¹ := by positivity
  have h4 : r * (1 + √(1 + r ^ 2))⁻¹ ≤ r :=
    mul_le_of_le_one_right hr (inv_le_one_of_one_le₀ (by linarith))
  have h5 : 0 ≤ deriv (smoothStep 4 9) (r ^ 2) * (2 * r) * (r - r * (1 + √(1 + r ^ 2))⁻¹) :=
    mul_nonneg (mul_nonneg h0 (by linarith)) (by linarith)
  rcases h2.eq_or_lt with h | h
  · rw [← h]
    linarith
  · nlinarith

theorem strictMonoOn_blendRadius : StrictMonoOn blendRadius (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0) contDiff_blendRadius.continuous.continuousOn
    fun _ hr => deriv_blendRadius_pos (interior_subset hr)

/-- The radial map of the plane. -/
def blend : ℂ → ℂ :=
  Manifold.radialMap blendFactor

theorem norm_blend (w : ℂ) : ‖blend w‖ = blendRadius ‖w‖ := by
  rw [blend, Manifold.radialMap, norm_smul, Real.norm_eq_abs, abs_of_pos (blendFactor_pos _),
    mul_comm]
  rfl

theorem blend_of_norm_le {w : ℂ} (h : ‖w‖ ≤ 2) :
    blend w = (1 + √(1 + ‖w‖ ^ 2))⁻¹ • w := by
  rw [blend, Manifold.radialMap, blendFactor_of_le (by nlinarith [norm_nonneg w])]

theorem contDiff_blend : ContDiff ℝ ∞ blend :=
  Manifold.contDiff_radialMap fun _ => contDiffAt_blendFactor

theorem injective_blend : Injective blend := by
  intro v w h
  have hn : ‖v‖ = ‖w‖ := strictMonoOn_blendRadius.injOn (norm_nonneg v) (norm_nonneg w)
    (by rw [← norm_blend, ← norm_blend, h])
  rw [blend, Manifold.radialMap, Manifold.radialMap, hn] at h
  exact smul_right_injective ℂ (blendFactor_pos _).ne' h

theorem surjective_blend : Surjective blend := by
  intro v
  by_cases hv : v = 0
  · exact ⟨0, hv ▸ Manifold.radialMap_zero _⟩
  set R := max 3 ‖v‖
  have hR : ‖v‖ ≤ blendRadius R := by
    rw [blendRadius, blendFactor_of_ge (by nlinarith [le_max_left 3 ‖v‖]), mul_one]
    exact le_max_right _ _
  obtain ⟨r, hr, hrv⟩ := intermediate_value_Icc (le_max_of_le_left (by norm_num))
    contDiff_blendRadius.continuous.continuousOn
    (show ‖v‖ ∈ Icc (blendRadius 0) (blendRadius R) from
      ⟨by simp [blendRadius], hR⟩)
  have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  refine ⟨(r / ‖v‖) • v, ?_⟩
  have hn : ‖(r / ‖v‖) • v‖ = r := by
    rw [norm_smul, norm_div, Real.norm_eq_abs, abs_of_nonneg hr.1, norm_norm,
      div_mul_cancel₀ _ hv']
  rw [blend, Manifold.radialMap, hn, smul_smul]
  have : blendFactor (r ^ 2) * (r / ‖v‖) = 1 := by
    rw [← mul_div_assoc, mul_comm, ← blendRadius, hrv, div_self hv']
  rw [this, one_smul]

theorem det_fderiv_blend_pos (w : ℂ) :
    0 < LinearMap.det (fderiv ℝ blend w : ℂ →ₗ[ℝ] ℂ) := by
  have ha : HasDerivAt blendFactor (deriv blendFactor (‖w‖ ^ 2)) (‖w‖ ^ 2) :=
    ((contDiffAt_blendFactor (sq_nonneg ‖w‖)).differentiableAt (by simp)).hasDerivAt
  have hn : HasFDerivAt (fun x : ℂ => ‖x‖ ^ 2) (2 • innerSL ℝ w) w :=
    (hasStrictFDerivAt_norm_sq w).hasFDerivAt
  have h : HasFDerivAt blend
      (blendFactor (‖w‖ ^ 2) • ContinuousLinearMap.id ℝ ℂ +
        (deriv blendFactor (‖w‖ ^ 2) • (2 • innerSL ℝ w)).smulRight w) w :=
    (HasDerivAt.comp_hasFDerivAt w (f := fun x : ℂ => ‖x‖ ^ 2) ha hn).smul (hasFDerivAt_id w)
  rw [h.fderiv]
  -- the derivative of the radius in terms of the factor
  have hk : 0 < blendFactor (‖w‖ ^ 2) + 2 * deriv blendFactor (‖w‖ ^ 2) * ‖w‖ ^ 2 := by
    have hd : HasDerivAt blendRadius
        (blendFactor (‖w‖ ^ 2) + ‖w‖ * (deriv blendFactor (‖w‖ ^ 2) * (2 * ‖w‖))) ‖w‖ := by
      have := (hasDerivAt_id ‖w‖).mul
        (ha.comp ‖w‖ (h := fun x => x ^ 2) (hasDerivAt_pow 2 ‖w‖))
      exact this.congr_deriv (by simp)
    have := deriv_blendRadius_pos (norm_nonneg w)
    rw [hd.deriv] at this
    linarith
  have hp := mul_pos (blendFactor_pos (‖w‖ ^ 2)) hk
  have hs : ‖w‖ ^ 2 = w.re * w.re + w.im * w.im := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  refine hp.trans_eq ?_
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr,
    Complex.inner]
  rw [hs]
  ring

theorem bijective_fderiv_blend (w : ℂ) : Bijective (fderiv ℝ blend w) := by
  exact (Module.End.isUnit_iff _).1
    ((LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (det_fderiv_blend_pos w).ne'))

theorem isLocalDiffeomorph_blend : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ blend := fun w =>
  Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (Eventually.of_forall fun y => contDiff_blend.contMDiff y)
    (by rw [mfderiv_eq_fderiv]; exact bijective_fderiv_blend w)

/-- **The change of coordinates.** A diffeomorphism of the plane equal to
`w ↦ w / (1 + √(1 + |w|²))` where `|w| ≤ 2`. -/
def blendDiffeomorph : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ :=
  isLocalDiffeomorph_blend.diffeomorphOfBijective ⟨injective_blend, surjective_blend⟩

@[simp]
theorem blendDiffeomorph_apply (w : ℂ) : blendDiffeomorph w = blend w :=
  rfl

end BordismPresentation.ModularFunctor

end
