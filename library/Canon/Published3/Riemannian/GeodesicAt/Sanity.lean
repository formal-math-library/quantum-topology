/-
Tests for geodesics on a Riemannian manifold.
-/
import Canon.Lemmas.Links3.Riemannian.GeodesicAt
import Canon.Lemmas.Links3.Riemannian.HyperbolicCurves
import Canon.Lemmas.Links3.Riemannian.IdentityChart
import Canon.Published3.Riemannian.GeodesicAt

/-!
# Tests for geodesics on a Riemannian manifold

* A geodesic is one in every chart, and on a vector space the geodesics are those of
  `Published3.Riemannian.IsGeodesicOn`.
* In Euclidean space they are the straight lines, run at constant speed; in hyperbolic space a half
  circle orthogonal to the boundary is one, with unit speed, and a horocycle is not.
* A geodesic with unit speed at a time has unit speed at all times near it.
-/

namespace Published3.Riemannian.GeodesicAtSanity

open Bundle Set Filter
open scoped Manifold ContDiff Topology
open _root_.Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)
open _root_.Riemannian (flatMetric hyperbolicMetric)

section Charts

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)}
  {γ : ℝ → M} {t : ℝ}

/-- **Property.** A geodesic near a time is a geodesic in every chart of the atlas there. -/
theorem isGeodesicAt_chart (h : IsGeodesicAt g γ t) {e : OpenPartialHomeomorph M E}
    (he : e ∈ atlas E M) (ht : γ t ∈ e.source) :
    ∃ s : Set ℝ, t ∈ s ∧ MapsTo γ s e.source ∧ IsGeodesicOn (chartMetric g.inner e) (e ∘ γ) s := by
  obtain ⟨-, -, -, -, s, hs, hm, h⟩ := (isGeodesicAt_iff.2 h).exists_chart he ht
  exact ⟨s, hs, hm, (isGeodesicOn_iff.1 h).2⟩

/-- **Property.** A geodesic with unit speed at a time has unit speed at all times near it. -/
theorem isUnitSpeedGeodesicAt_eventually (h : IsUnitSpeedGeodesicAt g γ t) :
    ∀ᶠ r in 𝓝 t, IsUnitSpeedGeodesicAt g γ r := by
  obtain ⟨⟨e, he, s, ht, hm, h⟩, h1⟩ := h
  obtain ⟨δ, hδ, hs⟩ := Metric.mem_nhds_iff.1 (h.isOpen.mem_nhds ht)
  have hg : ∀ r ∈ s, IsGeodesicAt g γ r := fun r hr => ⟨e, he, s, hr, hm, h⟩
  have h2 := (isGeodesicOn_iff.2 ⟨fun r hr => e.map_source (hm hr), h⟩).mono Metric.isOpen_ball hs
  filter_upwards [Metric.ball_mem_nhds t hδ] with r hr
  exact ⟨hg r (hs hr), ((hg r (hs hr)).chartMetric_deriv he (hm (hs hr))).symm.trans <|
    (h2.speed_eq (_root_.Riemannian.isMetricOn_chartMetric g he)
      (Real.ball_eq_Ioo t δ ▸ isPreconnected_Ioo) hr (Metric.mem_ball_self hδ)).trans <|
    ((hg t ht).chartMetric_deriv he (hm ht)).trans h1⟩

end Charts

section VectorSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Property.** For a metric on a vector space the geodesics are those in its coordinates. -/
theorem isGeodesicAt_self_iff
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : E => TangentSpace 𝓘(ℝ, E) x))
    (c : ℝ → E) (t : ℝ) :
    IsGeodesicAt g c t ↔ ∃ s : Set ℝ, t ∈ s ∧ IsGeodesicOn g.inner c s := by
  have hc := IdentityChart.chartMetric_chartAt (E := E) g.inner 0
  rw [chartAt_self_eq] at hc
  constructor
  · rintro ⟨e, he, s, ht, -, h⟩
    rw [chartedSpaceSelf_atlas] at he
    subst he
    exact ⟨s, ht, hc ▸ h⟩
  · rintro ⟨s, ht, h⟩
    exact ⟨.refl E, by rw [chartedSpaceSelf_atlas], s, ht, fun _ _ => trivial, hc.symm ▸ h⟩

/-- **Value.** The geodesics of Euclidean space are the straight lines, run at constant speed. -/
theorem isGeodesicAt_flatMetric_iff (c : ℝ → E) :
    (∀ t, IsGeodesicAt (flatMetric E) c t) ↔ ∃ a v : E, ∀ t, c t = a + t • v := by
  rw [← isGeodesicOn_const_univ (innerSL ℝ)]
  simp only [isGeodesicAt_self_iff]
  constructor
  · intro h
    refine ⟨isOpen_univ, fun t _ => ?_⟩
    obtain ⟨s, ht, h⟩ := h t
    exact h.isParallelAlong_deriv t ht
  · exact fun h t => ⟨univ, trivial, h⟩

/-- **Value.** A straight line in Euclidean space has unit speed exactly when its direction is a
unit vector. -/
theorem isUnitSpeedGeodesicAt_line_iff (a v : E) (t : ℝ) :
    IsUnitSpeedGeodesicAt (flatMetric E) (fun r => a + r • v) t ↔ ‖v‖ = 1 := by
  have hd : HasDerivAt (fun r : ℝ => a + r • v) v t := by
    simpa using ((hasDerivAt_id' t).smul_const v).const_add a
  let w : E := mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (fun r : ℝ => a + r • v) t (1 : ℝ)
  have hw : w = v := by
    simp only [w, mfderiv_eq_fderiv]
    exact hd.deriv
  have h1 : IsUnitSpeedGeodesicAt (flatMetric E) (fun r => a + r • v) t ↔
      IsGeodesicAt (flatMetric E) (fun r => a + r • v) t ∧ inner ℝ w w = 1 := Iff.rfl
  rw [h1, hw, real_inner_self_eq_norm_sq, pow_eq_one_iff_of_nonneg (norm_nonneg v) two_ne_zero,
    and_iff_right ((isGeodesicAt_flatMetric_iff _).2 ⟨a, v, fun _ => rfl⟩ t)]

end VectorSpace

section Hyperbolic

/-- **Example.** In the upper half-space with the height `e^{-r}`, where the hyperbolic metric is
`dr² + e^{2r} (dμ² + dλ²)`, the half circle of radius one about the origin is a geodesic of unit
speed. -/
theorem isUnitSpeedGeodesicAt_halfCircle (t : ℝ) :
    IsUnitSpeedGeodesicAt hyperbolicMetric
      (fun t : ℝ => !₂[Real.log (Real.cosh t), Real.tanh t, 0]) t := by
  refine ⟨(isGeodesicAt_self_iff _ _ _).2 ⟨univ, trivial, isOpen_univ, fun r _ =>
    ⟨(HyperbolicCurves.hasDerivAt_halfCircle r).differentiableAt, ?_⟩⟩, ?_⟩
  · rw [HyperbolicCurves.deriv_halfCircle]
    exact (HyperbolicCurves.hasDerivAt_deriv_halfCircle r).congr_deriv
      (HyperbolicCurves.acceleration_halfCircle r)
  · have h1 : mfderiv 𝓘(ℝ) (𝓡 3) (fun t : ℝ => !₂[Real.log (Real.cosh t), Real.tanh t, 0]) t
        (1 : ℝ) = !₂[Real.tanh t, (Real.cosh t ^ 2)⁻¹, 0] := by
      rw [mfderiv_eq_fderiv]
      exact (HyperbolicCurves.hasDerivAt_halfCircle t).deriv
    rw [h1]
    refine (_root_.Riemannian.warpedMetric_apply Real.exp Real.exp _ _ _).trans ?_
    have hc := (Real.cosh_pos t).ne'
    simp [Real.exp_log (Real.cosh_pos t), Real.tanh_eq_sinh_div_cosh]
    field_simp
    nlinarith [Real.cosh_sq_sub_sinh_sq t]

/-- **Non-example.** The horocycle `r = 0`, `λ = 0` is not a geodesic of hyperbolic space. -/
theorem not_isGeodesicAt_horocycle (t : ℝ) :
    ¬ IsGeodesicAt hyperbolicMetric (fun t : ℝ => !₂[0, t, 0]) t := by
  intro h
  obtain ⟨s, ht, h⟩ := (isGeodesicAt_self_iff _ _ _).1 h
  have h1 := (h.isParallelAlong_deriv t ht).2
  rw [HyperbolicCurves.deriv_horocycle] at h1
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0)
    ((HyperbolicCurves.christoffel_exp _ _ _).symm.trans
      (neg_eq_zero.1 (h1.unique (hasDerivAt_const t _))))
  simp at h2

/-- **Non-example.** A constant curve is a geodesic, but not one of unit speed. -/
theorem constant_isGeodesicAt_not_isUnitSpeedGeodesicAt :
    IsGeodesicAt hyperbolicMetric (fun _ => 0) 0 ∧
      ¬ IsUnitSpeedGeodesicAt hyperbolicMetric (fun _ => 0) 0 := by
  constructor
  · refine (isGeodesicAt_self_iff _ _ _).2 ⟨univ, trivial, isOpen_univ, fun r _ =>
      ⟨differentiableAt_const _, ?_⟩⟩
    rw [deriv_const']
    refine (hasDerivAt_const r _).congr_deriv ?_
    refine Eq.trans ?_ (congrArg Neg.neg (HyperbolicCurves.christoffel_exp _ _ _)).symm
    ext i
    fin_cases i <;> simp
  · rintro ⟨-, h⟩
    rw [mfderiv_const] at h
    exact zero_ne_one ((map_zero (hyperbolicMetric.inner 0 0)).symm.trans h)

end Hyperbolic

end Published3.Riemannian.GeodesicAtSanity
