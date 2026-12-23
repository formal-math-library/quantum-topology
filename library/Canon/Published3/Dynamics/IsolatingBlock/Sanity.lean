/-
Tests for isolating blocks.
-/
import Canon.Published3.Dynamics.IsolatingBlock
import Canon.Lemmas.Links3.Dynamics.Fields
import Canon.Lemmas.Links3.Dynamics.Regions
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import Mathlib.Geometry.Manifold.IntegralCurve.Transform
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.VectorField.Pullback

/-!
# Tests for isolating blocks

* A trajectory that stays in an isolating block for ever stays in its interior.
* The exit set consists of the boundary points whose trajectory is outside just afterwards, the
  entrance set of those whose trajectory was outside just before.
* Reversal of time exchanges the two.
* The unit ball is an isolating block of the linear saddle.
* A region that a trajectory touches from inside is no isolating block.
-/

namespace Published3.Dynamics

open Filter Set
open scoped Manifold Topology ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] {v : ∀ x : M, TangentSpace 𝓘(ℝ, E) x} {h s : M → ℝ}

/-- A function that vanishes at zero and has a negative slope there is negative just afterwards. -/
theorem eventually_neg_of_deriv_neg {g : ℝ → ℝ} {c : ℝ} (h0 : g 0 = 0) (hg : HasDerivAt g c 0)
    (hc : c < 0) : ∀ᶠ t in 𝓝[>] 0, g t < 0 := by
  have h1 := (hasDerivAt_iff_tendsto_slope.1 hg).eventually (gt_mem_nhds hc)
  filter_upwards [h1.filter_mono (nhdsWithin_mono 0 fun t ht => ne_of_gt ht), self_mem_nhdsWithin]
    with t h2 h3
  rw [slope_def_field, h0, sub_zero, sub_zero] at h2
  rcases div_neg_iff.1 h2 with h4 | h4
  exacts [absurd h4.2 (mem_Ioi.1 h3).le.not_gt, h4.1]

variable [IsManifold 𝓘(ℝ, E) ∞ M]

/-- **Isolation**: a trajectory that stays in an isolating block for all times stays in its
interior. -/
theorem pos_of_isIsolatingBlock (hB : IsIsolatingBlock v h s) {γ : ℝ → M}
    (hγ : IsMIntegralCurve γ v) (h0 : ∀ t, 0 ≤ h (γ t)) (t : ℝ) : 0 < h (γ t) := by
  refine (h0 t).lt_of_ne fun ht => ?_
  have h1 := hγ.comp_add t
  have h2 : IsMIntegralCurveAt (γ ∘ (· + t)) v 0 := h1.isMIntegralCurveAt 0
  have h3 : h ((γ ∘ (· + t)) 0) = 0 := by simp [← ht]
  have h4 := hasDerivAt_comp_trajectory ((hB.contMDiff_region.mdifferentiable (by simp)) _) h2
  have h5 : IsLocalMin (fun r => h ((γ ∘ (· + t)) r)) 0 :=
    Eventually.of_forall fun r => h3.trans_le (h0 _)
  have h6 := h5.hasDerivAt_eq_zero h4
  rcases lt_trichotomy (s ((γ ∘ (· + t)) 0)) 0 with h7 | h7 | h7
  · exact (hB.enters _ h3 h7).ne' h6
  · obtain ⟨r, hr⟩ := (hB.external _ h2 h3 h7).exists
    exact hr.not_ge (h0 _)
  · exact (hB.leaves _ h3 h7).ne h6

/-- **The exit set**: the trajectory of a boundary point is outside the block just afterwards if and
only if `s ≥ 0` there. -/
theorem nonneg_iff_of_isIsolatingBlock [CompleteSpace E] (hB : IsIsolatingBlock v h s) {x : M}
    (hx : h x = 0) : 0 ≤ s x ↔
      ∀ γ : ℝ → M, IsMIntegralCurveAt γ v 0 → γ 0 = x → ∀ᶠ t in 𝓝[>] 0, h (γ t) < 0 := by
  constructor
  · rintro h1 γ h2 rfl
    rcases h1.eq_or_lt with h3 | h3
    · exact (hB.external γ h2 hx h3.symm).filter_mono (nhdsWithin_mono 0 fun t ht => ne_of_gt ht)
    · exact eventually_neg_of_deriv_neg hx (hasDerivAt_comp_trajectory
        ((hB.contMDiff_region.mdifferentiable (by simp)) _) h2) (hB.leaves _ hx h3)
  · intro h1
    by_contra! h2
    have : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (n := ∞) (by norm_num)
    obtain ⟨γ, rfl, h3⟩ := exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless (t₀ := 0)
      ((hB.contMDiff_field x).of_le (by norm_num))
    have h4 := (hasDerivAt_comp_trajectory
      ((hB.contMDiff_region.mdifferentiable (by simp)) _) h3).neg
    have h5 := eventually_neg_of_deriv_neg (by simp [hx]) h4 (neg_lt_zero.2 (hB.enters _ hx h2))
    obtain ⟨t, h6, h7⟩ := (h5.and (h1 γ h3 rfl)).exists
    simp at h6
    linarith

/-- **Reversal of time**: an isolating block of a field is one of the opposite field, with the
entrance and the exit exchanged. -/
theorem isIsolatingBlock_neg (hB : IsIsolatingBlock v h s) : IsIsolatingBlock (-v) h (-s) := by
  have key : ∀ x, (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) h x ((-v) x)) =
      -(show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) h x (v x)) := fun x => map_neg _ _
  refine ⟨hB.contMDiff_field.neg_section, hB.contMDiff_region,
    contDiff_neg.contMDiff.comp hB.contMDiff_division, hB.isCompact, hB.regular_boundary,
    fun x hx hs => ?_, fun x hx hs => ?_, fun x hx hs => ?_, fun γ h1 h2 h3 => ?_,
    fun x hx hs => ?_⟩
  · have := hB.leaves x hx (by simpa using hs)
    exact (neg_pos.2 this).trans_eq (key x).symm
  · have := hB.enters x hx (by simpa using hs)
    exact (key x).trans_lt (neg_neg_of_pos this)
  · have := hB.tangent x hx (by simpa using hs)
    exact (key x).trans (neg_eq_zero.2 this)
  · have h4 : IsMIntegralCurveAt (γ ∘ (· * (-1))) v 0 := by
      simpa using h1.comp_mul_ne_zero (a := -1) (by norm_num)
    have h5 := hB.external _ h4 (by simpa using h2) (by simpa using h3)
    have h6 : Tendsto (fun t : ℝ => -t) (𝓝[≠] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨(continuous_neg.tendsto' 0 0 neg_zero).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun t ht => neg_ne_zero.2 ht⟩
    simpa using h6.eventually h5
  · obtain ⟨w, h1, h2⟩ := hB.regular_tangency x hx (by simpa using hs)
    refine ⟨w, h1, ?_⟩
    rw [mfderiv_neg]
    exact fun h3 => h2 (neg_eq_zero.1 h3)

end General

section Examples

/-- **The unit ball** is an isolating block of the linear saddle `(-x, y, z)`: the field enters the
ball near the `x`-axis and leaves it near the plane `x = 0`. -/
theorem isIsolatingBlock_ball :
    IsIsolatingBlock (E := ℝ × ℝ × ℝ) saddle ballHeight ballDivision := by
  have k1 := mfderiv_ballHeight_saddle
  refine ⟨contMDiff_vectorSpace_iff_contDiff.2 contDiff_saddle,
    contDiff_ballHeight.contMDiff, contDiff_ballDivision.contMDiff, isCompact_ball,
    fun x hx => mfderiv_ballHeight_ne_zero hx, fun x hx hs => ?_, fun x hx hs => ?_,
    fun x hx hs => ?_, fun γ h1 h2 h3 => eventually_ballHeight_neg h1 h2 h3, fun x hx hs => ?_⟩
  · exact (by linarith : (0 : ℝ) < -2 * ballDivision x).trans_eq (k1 x).symm
  · exact (k1 x).trans_lt (by linarith)
  · exact (k1 x).trans (by rw [hs, mul_zero])
  · exact ⟨saddle x, (k1 x).trans (by rw [hs, mul_zero]),
      (mfderiv_ballDivision_saddle hx).trans_ne two_ne_zero⟩

/-- **Touching from inside**: the region inside the ellipse `x² + 4 y² = 4` is not an isolating
block of the rotation, since the unit circle touches its boundary. -/
theorem not_isIsolatingBlock_ellipse (s : ℝ × ℝ → ℝ) :
    ¬ IsIsolatingBlock (E := ℝ × ℝ) rotation ellipseHeight s := by
  intro h
  have h1 : IsMIntegralCurve (I := 𝓘(ℝ, ℝ × ℝ)) (fun t => (Real.cos t, Real.sin t)) rotation :=
    isMIntegralCurve_iff_isMIntegralCurveOn.2 (isMIntegralCurveOn_iff_hasDerivWithinAt.2
      fun t _ => ((Real.hasDerivAt_cos t).prodMk (Real.hasDerivAt_sin t)).hasDerivWithinAt)
  have h2 := pos_of_isIsolatingBlock h h1 (fun t => ?_) (Real.pi / 2)
  · simp [ellipseHeight] at h2
  · have := Real.sin_sq_add_cos_sq t
    simp only [ellipseHeight]
    nlinarith [sq_nonneg (Real.cos t)]

/-- **Compactness**: a half-line is not an isolating block of the constant field on the line. -/
theorem not_isIsolatingBlock_halfLine (s : ℝ → ℝ) :
    ¬ IsIsolatingBlock (E := ℝ) (fun _ : ℝ => (1 : ℝ)) (fun x => x) s := fun h =>
  not_bddAbove_Ici 0 h.isCompact.bddAbove

/-- **Regular boundary**: a point, although it is the region `-x² ≥ 0`, is not an isolating block of
the constant field on the line. -/
theorem not_isIsolatingBlock_point (s : ℝ → ℝ) :
    ¬ IsIsolatingBlock (E := ℝ) (fun _ : ℝ => (1 : ℝ)) (fun x => -x ^ 2) s := fun h => by
  refine h.regular_boundary 0 (by simp) ?_
  have h1 : HasFDerivAt (fun x : ℝ => -x ^ 2) (0 : ℝ →L[ℝ] ℝ) 0 :=
    ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).pow 2).neg.congr_fderiv (by simp)
  exact mfderiv_eq_fderiv.trans h1.fderiv

/-- **Regular tangency**: for the ball and the saddle, the cube of the function that divides the
boundary divides it in the same way, but is not regular along the set of tangency. -/
theorem not_isIsolatingBlock_ball_cube :
    ¬ IsIsolatingBlock (E := ℝ × ℝ × ℝ) saddle ballHeight (fun x => ballDivision x ^ 3) := by
  intro h
  have h1 : √(1 / 2) ^ 2 = (1 / 2 : ℝ) := Real.sq_sqrt (by norm_num)
  set x : ℝ × ℝ × ℝ := (√(1 / 2), √(1 / 2), 0)
  have h2 : ballDivision x = 0 := by simp [x, ballDivision]
  obtain ⟨w, -, h3⟩ := h.regular_tangency x (by simp only [x, ballHeight, h1]; norm_num)
    (by rw [h2]; norm_num)
  have h4 : HasFDerivAt (fun x => ballDivision x ^ 3) (0 : ℝ × ℝ × ℝ →L[ℝ] ℝ) x :=
    ((contDiff_ballDivision.differentiable (by simp) x).hasFDerivAt.pow 3).congr_fderiv
      (by simp [h2])
  refine h3 ?_
  rw [mfderiv_eq_fderiv, h4.fderiv]
  rfl

end Examples

end Published3.Dynamics
