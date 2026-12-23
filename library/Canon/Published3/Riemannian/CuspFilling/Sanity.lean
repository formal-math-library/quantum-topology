/-
Tests for the filling of cusps by solid tori with a metric.
-/
import Canon.Lemmas.Links3.Riemannian.CuspFilling
import Canon.Lemmas.Links3.Riemannian.ProjectiveTube
import Canon.Published3.Riemannian.CuspFilling
import Canon.Published3.Riemannian.WarpedMetric.Sanity

/-!
# Tests for the filling of cusps by solid tori with a metric

* There are warping functions exactly when the meridians are longer than `2π`. The cone angle at the
  core is `2π`, the curvature is negative, and near the core and near the boundary it is `-1`.
* A tube around a projective line in projective space, with the metric of the round sphere.
* A solid torus with a warped metric is compact, and it is not empty.
-/

namespace Published3.Riemannian.CuspFillingSanity

open Bundle Filter Set
open scoped Manifold ContDiff Topology
open _root_.Riemannian (sectionalCurvature)

section Profile

variable {ℓ₁ ℓ₂ r₀ : ℝ} {f h : ℝ → ℝ}

/-- If the meridians are longer than `2π`, then there are warping functions. -/
theorem exists_isFillingProfile (hℓ₁ : 2 * Real.pi < ℓ₁) (hℓ₂ : 0 < ℓ₂) :
    ∃ r₀ f h, IsFillingProfile ℓ₁ ℓ₂ r₀ f h :=
  exists_fillingProfile Real.two_pi_pos hℓ₁ hℓ₂

/-- Small circles around the core have the length `2π` times the radius, up to a small error. -/
theorem tendsto_div (H : IsFillingProfile ℓ₁ ℓ₂ r₀ f h) :
    Tendsto (fun r => f r / (r - r₀)) (𝓝[≠] r₀) (𝓝 (2 * Real.pi)) := by
  obtain ⟨-, -, -, -, ⟨b, -, hb⟩, -⟩ := H
  have hd : HasDerivAt f (2 * Real.pi) r₀ := by
    have h1 : HasDerivAt (fun r => 2 * Real.pi * Real.sinh (r - r₀))
        (2 * Real.pi * (Real.cosh (r₀ - r₀) * 1)) r₀ :=
      (((hasDerivAt_id r₀).sub_const r₀).sinh).const_mul _
    rw [sub_self, Real.cosh_zero, mul_one, mul_one] at h1
    exact h1.congr_of_eventuallyEq (hb.mono fun r hr => hr.1)
  have h0 : f r₀ = 0 := by simpa using hb.self_of_nhds.1
  refine (hasDerivAt_iff_tendsto_slope.1 hd).congr fun r => ?_
  rw [slope_def_field, h0, sub_zero]

/-- The meridians of the boundary torus are longer than `2π`. -/
theorem two_pi_lt (H : IsFillingProfile ℓ₁ ℓ₂ r₀ f h) : 2 * Real.pi < ℓ₁ := by
  obtain ⟨hfs, -, hpos, hr₀, ⟨b, -, hb⟩, h0, hconv, -⟩ := H
  have hf : ConvexOn ℝ (Icc r₀ 0) f := by
    refine MonotoneOn.convexOn_of_deriv (convex_Icc _ _) hfs.continuous.continuousOn
      (hfs.differentiable (by simp)).differentiableOn ?_
    rw [interior_Icc]
    refine (strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (hfs.continuous_deriv (by simp)).continuousOn fun r hr => ?_).monotoneOn
    rw [interior_Ioo] at hr
    exact (hconv r ⟨hr.1, hr.2.le⟩).2
  have hf0 : f 0 = ℓ₁ := by simpa using h0.self_of_nhds.1
  have hfr : f r₀ = 0 := by simpa using hb.self_of_nhds.1
  have hℓ : 0 < ℓ₁ := hf0 ▸ (hpos 0 ⟨hr₀, le_rfl⟩).1
  obtain ⟨r, hr, hr1, hr2⟩ := ((hb.filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsGT hr₀)).exists
  obtain ⟨s, hs, hs1, hs2⟩ := ((h0.filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsLT hr2)).exists
  have h1 := hf.slope_mono_adjacent ⟨le_rfl, hr₀.le⟩ ⟨(hr1.trans hs1).le, hs2.le⟩ hr1 hs1
  have h2 := hf.slope_mono_adjacent ⟨hr1.le, hr2.le⟩ ⟨hr₀.le, le_rfl⟩ hs1 hs2
  have h3 : 2 * Real.pi < (f r - f r₀) / (r - r₀) := by
    rw [hfr, sub_zero, hr.1, lt_div_iff₀ (sub_pos.2 hr1)]
    exact mul_lt_mul_of_pos_left (Real.self_lt_sinh_iff.2 (sub_pos.2 hr1)) Real.two_pi_pos
  have h4 : (f 0 - f s) / (0 - s) ≤ ℓ₁ := by
    rw [hf0, hs.1, div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp s) hℓ.le]
  exact h3.trans_le ((h1.trans h2).trans h4)

/-- There are warping functions exactly when the meridians are longer than `2π`. -/
theorem exists_isFillingProfile_iff :
    (∃ r₀ f h, IsFillingProfile ℓ₁ ℓ₂ r₀ f h) ↔ 2 * Real.pi < ℓ₁ ∧ 0 < ℓ₂ := by
  refine ⟨fun ⟨r₀, f, h, H⟩ => ⟨two_pi_lt H, ?_⟩, fun h => exists_isFillingProfile h.1 h.2⟩
  obtain ⟨-, -, hpos, hr₀, -, h0, -⟩ := H
  simpa [h0.self_of_nhds.2] using (hpos 0 ⟨hr₀, le_rfl⟩).2

/-- The sectional curvature is negative. -/
theorem sectionalCurvature_neg (H : IsFillingProfile ℓ₁ ℓ₂ r₀ f h)
    {y u v : EuclideanSpace ℝ (Fin 3)} (hy : y 0 ∈ Ioc r₀ 0) (huv : LinearIndependent ℝ ![u, v]) :
    sectionalCurvature (warpedMetric f h) y u v < 0 := by
  obtain ⟨hf, hh, hpos, -, -, -, hf', hh'⟩ := H
  obtain ⟨f0, h0⟩ := hpos _ hy
  obtain ⟨f1, f2⟩ := hf' _ hy
  obtain ⟨h1, h2⟩ := hh' _ hy
  obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hK⟩ := WarpedMetricSanity.sectionalCurvature_convex
    (hf.contDiffAt.of_le (by norm_cast)) (hh.contDiffAt.of_le (by norm_cast)) f0.ne' h0.ne' huv
  rw [hK]
  have k1 := div_pos f2 f0
  have k2 := div_pos h2 h0
  have k3 := div_pos (mul_pos f1 h1) (mul_pos f0 h0)
  rw [neg_div, neg_div, neg_div]
  have m1 := mul_nonneg hα k1.le
  have m2 := mul_nonneg hβ k2.le
  have m3 := mul_nonneg hγ k3.le
  by_contra! hn
  have e1 : α * (deriv (deriv f) (y 0) / f (y 0)) = 0 := by linarith
  have e2 : β * (deriv (deriv h) (y 0) / h (y 0)) = 0 := by linarith
  have e3 : γ * (deriv f (y 0) * deriv h (y 0) / (f (y 0) * h (y 0))) = 0 := by linarith
  have a1 := (mul_eq_zero.1 e1).resolve_right k1.ne'
  have a2 := (mul_eq_zero.1 e2).resolve_right k2.ne'
  have a3 := (mul_eq_zero.1 e3).resolve_right k3.ne'
  linarith

/-- Near the core and near the boundary the curvature is `-1`. -/
theorem eventually_sectionalCurvature (H : IsFillingProfile ℓ₁ ℓ₂ r₀ f h) :
    ∀ᶠ r in 𝓝[>] r₀ ⊔ 𝓝 0, ∀ y u v : EuclideanSpace ℝ (Fin 3), y 0 = r →
      LinearIndependent ℝ ![u, v] → sectionalCurvature (warpedMetric f h) y u v = -1 := by
  obtain ⟨hf, hh, hpos, hr₀, ⟨b, hb0, hb⟩, h0, -⟩ := H
  have key {r : ℝ} (hr : f r ≠ 0 ∧ h r ≠ 0) (h1 : deriv (deriv f) r = f r)
      (h2 : deriv (deriv h) r = h r) (h3 : deriv f r * deriv h r = f r * h r)
      (y u v : EuclideanSpace ℝ (Fin 3)) (hy : y 0 = r) (huv : LinearIndependent ℝ ![u, v]) :
      sectionalCurvature (warpedMetric f h) y u v = -1 := by
    subst hy
    obtain ⟨α, β, γ, -, -, -, hsum, hK⟩ := WarpedMetricSanity.sectionalCurvature_convex
      (hf.contDiffAt.of_le (by norm_cast))
      (hh.contDiffAt.of_le (by norm_cast)) hr.1 hr.2 huv
    rw [hK, h1, h2, h3, neg_div, neg_div, neg_div, div_self hr.1, div_self hr.2,
      div_self (mul_ne_zero hr.1 hr.2)]
    linarith
  have hf0 : f 0 = ℓ₁ := by simpa using h0.self_of_nhds.1
  have hh0 : h 0 = ℓ₂ := by simpa using h0.self_of_nhds.2
  have hℓ := hpos 0 ⟨hr₀, le_rfl⟩
  rw [hf0, hh0] at hℓ
  refine eventually_sup.2 ⟨?_, ?_⟩
  · filter_upwards [hb.eventually_nhds.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with r hr hr1
    have e1 : f =ᶠ[𝓝 r] fun r => 2 * Real.pi * Real.sinh (r - r₀) := hr.mono fun s hs => hs.1
    have e2 : h =ᶠ[𝓝 r] fun r => b * Real.cosh (r - r₀) := hr.mono fun s hs => hs.2
    have d1 (c : ℝ) : deriv (fun r => c * Real.sinh (r - r₀)) = fun r => c * Real.cosh (r - r₀) :=
      funext fun r => by simp
    have d2 (c : ℝ) : deriv (fun r => c * Real.cosh (r - r₀)) = fun r => c * Real.sinh (r - r₀) :=
      funext fun r => by simp
    refine key ?_ ?_ ?_ ?_
    · rw [e1.self_of_nhds, e2.self_of_nhds]
      exact ⟨(mul_pos Real.two_pi_pos (Real.sinh_pos_iff.2 (sub_pos.2 hr1))).ne',
        (mul_pos hb0 (Real.cosh_pos _)).ne'⟩
    · rw [e1.deriv.deriv_eq, e1.self_of_nhds, d1, d2]
    · rw [e2.deriv.deriv_eq, e2.self_of_nhds, d2, d1]
    · rw [e1.deriv_eq, e2.deriv_eq, e1.self_of_nhds, e2.self_of_nhds, d1, d2]
      ring
  · filter_upwards [h0.eventually_nhds] with r hr
    have e1 : f =ᶠ[𝓝 r] fun r => ℓ₁ * Real.exp r := hr.mono fun s hs => hs.1
    have e2 : h =ᶠ[𝓝 r] fun r => ℓ₂ * Real.exp r := hr.mono fun s hs => hs.2
    have d (c : ℝ) : deriv (fun r => c * Real.exp r) = fun r => c * Real.exp r := by
      funext r
      simp
    refine key ?_ ?_ ?_ ?_
    · rw [e1.self_of_nhds, e2.self_of_nhds]
      exact ⟨mul_ne_zero hℓ.1.ne' (Real.exp_ne_zero _), mul_ne_zero hℓ.2.ne' (Real.exp_ne_zero _)⟩
    · rw [e1.deriv.deriv_eq, e1.self_of_nhds, d, d]
    · rw [e2.deriv.deriv_eq, e2.self_of_nhds, d, d]
    · rw [e1.deriv_eq, e2.deriv_eq, e1.self_of_nhds, e2.self_of_nhds, d, d]

end Profile

section Tube

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]
  {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : N => TangentSpace (𝓡 3) x)}
  {f h : ℝ → ℝ} {r₀ θ a : ℝ} {T : EuclideanSpace ℝ (Fin 3) → N} {V : Set N}

/-- A solid torus with a warped metric is compact. -/
theorem isCompact (H : IsWarpedTube g f h r₀ θ T V) : IsCompact V := by
  obtain ⟨-, hT, rfl, heq, -⟩ := H
  exact isCompact_image_cylinder hT fun y hy m n =>
    ((heq y !₂[y 0, y 1 + m + n * θ, y 2 + n] hy hy).2 ⟨rfl, m, n, Or.inr rfl, rfl⟩).symm

/-- A solid torus with a warped metric is not empty. -/
theorem nonempty (H : IsWarpedTube g f h r₀ θ T V) : V.Nonempty := by
  obtain ⟨hr₀, -, rfl, -⟩ := H
  exact ⟨_, EuclideanSpace.single 0 r₀, by simpa using hr₀.le, rfl⟩

/-- The points of projective three-space at a distance of at most `a < π / 2` from a projective line
are a solid torus. Its meridian circles of radius `ρ` have the length `2π sin ρ`, and after one turn
along the line a meridian disc is turned by half a turn. -/
theorem isWarpedTube_projective (ha : 0 < a) (ha' : a < Real.pi / 2) :
    IsWarpedTube (_root_.Riemannian.LocalModels.metric (SpaceForm.isLocalMetric_elliptic (n := 3)))
      (fun r => 2 * Real.pi * Real.sin (r + a)) (fun r => Real.pi * Real.cos (r + a)) (-a) (1 / 2)
      (ProjectiveTube.map a) (ProjectiveTube.map a '' {y | y 0 ∈ Icc (-a) 0}) := by
  refine ⟨neg_lt_zero.2 ha, (ProjectiveTube.contMDiff_map a).continuous.continuousOn, rfl,
    fun y y' hy hy' => ProjectiveTube.map_eq_iff ha' hy hy', 1, one_pos,
    (ProjectiveTube.contMDiff_map a).contMDiffOn, fun y _ u v => ?_⟩
  rw [ProjectiveTube.inner_mfderiv, WarpedMetricSanity.warpedMetric_apply]

end Tube

end Published3.Riemannian.CuspFillingSanity
