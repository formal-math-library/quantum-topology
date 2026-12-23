/-
Tests for basin charts.
-/
import Canon.Lemmas.Links2.Morse.BasinChart
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Published2.Morse.BasinChart
import Canon.Published2.Morse.StableManifold.Sanity
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Tests for basin charts

* The inverse of a basin chart turns the dilations of `ℝⁿ` into the flow of the field.
* A linear chart of index zero whose image is `ℝⁿ` is defined on the whole basin and is a basin chart
  up to a reflection.
* Two basin charts differ by a linear map of positive determinant.
* On the sphere the stereographic projection from the maximum of the height is, up to a reflection, a
  basin chart of the minimum for the gradient; so the basin is the complement of the maximum.
* The radial field on `ℝⁿ` has the linear maps of positive determinant as basin charts; the inclusion
  of a ball is none, and neither is a linear chart onto a ball. A sink has no basin chart.
-/

namespace Published2.BasinChartSanity

open Filter Metric Set Manifold Module Published2.Morse
open scoped Manifold ContDiff Topology InnerProductSpace

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {o : Orientation I M} {ξ : ∀ x : M, TangentSpace I x} {p : M}
  {φ ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}

/-- A positive linear chart of index zero is a basin chart when its image is the whole of `ℝⁿ`; it is
then defined on the basin. -/
theorem isBasinChart_iff : IsBasinChart o ξ p φ ↔ IsLinearChart I ξ p 0 φ ∧ φ.target = univ ∧
    ∀ x ∈ φ.source, o.PreservesAt (Orientation.euclidean n) φ x :=
  ⟨fun h => ⟨h.toIsLinearChart, h.target_eq, h.preservesAt⟩,
    fun h => ⟨h.1, h.1.source_eq_unstableManifold h.2.1, h.2.1, h.2.2⟩⟩

/-- The inverse of a basin chart turns the curves `e^t v` into the trajectories in the basin. -/
theorem isMIntegralCurve_exp_smul (h : IsBasinChart o ξ p φ) (v : EuclideanSpace ℝ (Fin n)) :
    IsMIntegralCurve (fun t => φ.symm (Real.exp t • v)) ξ := fun _ =>
  h.hasMFDerivAt_exp_smul (h.target_eq ▸ mem_univ _)

/-- If the field has a complete flow `F`, the inverse of a basin chart turns the dilation by `e^t` into
the time `t` map of the flow. -/
theorem symm_exp_smul [CompleteSpace E] [BoundarylessManifold I M] (h : IsBasinChart o ξ p φ)
    (hξ : ContMDiff I I.tangent 1 fun x => (⟨x, ξ x⟩ : TangentBundle I M)) {F : ℝ → M → M}
    (h0 : ∀ x, F 0 x = x) (hF : ∀ x, IsMIntegralCurve (fun t => F t x) ξ) (t : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : φ.symm (Real.exp t • v) = F t (φ.symm v) :=
  congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0) hξ
    (isMIntegralCurve_exp_smul h v) (hF (φ.symm v)) (by simp [h0])) t

/-- The change between two basin charts of a source is linear. -/
private theorem exists_linearMap (hφ : IsBasinChart o ξ p φ) (hψ : IsBasinChart o ξ p ψ) :
    ∃ A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n), ∀ v, ψ (φ.symm v) = A v := by
  have hsrc : ∀ v, φ.symm v ∈ φ.source := fun v => φ.map_target (hφ.target_eq ▸ mem_univ v)
  have hz : φ.symm 0 = p := by rw [← hφ.apply_eq_zero, φ.left_inv hφ.mem_source]
  have hhom : ∀ v (t : ℝ), ψ (φ.symm (Real.exp t • v)) = Real.exp t • ψ (φ.symm v) := fun v t => by
    have h := hψ.apply_eq_exp_smul convex_univ ((isMIntegralCurve_exp_smul hφ v).isMIntegralCurveOn _)
      (fun s _ => hψ.source_eq ▸ hφ.source_eq ▸ hsrc _) (mem_univ 0) (mem_univ t)
    simpa using h
  have hd : DifferentiableAt ℝ (fun v => ψ (φ.symm v)) 0 := by
    have h₁ := hφ.mdifferentiable.symm.mdifferentiableAt (x := 0)
      (show 0 ∈ φ.target from hφ.target_eq ▸ mem_univ 0)
    have h₂ := hψ.mdifferentiable.mdifferentiableAt (x := φ.symm 0) (hz ▸ hψ.mem_source)
    exact (h₂.comp 0 h₁).differentiableAt
  refine ⟨fderiv ℝ (fun v => ψ (φ.symm v)) 0, fun v => ?_⟩
  have h₁ : HasDerivAt (fun s : ℝ => ψ (φ.symm (s • v)))
      (fderiv ℝ (fun v => ψ (φ.symm v)) 0 v) 0 := by
    have h₂ := (hasDerivAt_id (0 : ℝ)).smul_const v
    rw [one_smul] at h₂
    exact hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 h₂ (zero_smul ℝ v).symm
  have h₂ := (hasDerivAt_iff_tendsto_slope_zero.1 h₁).mono_left
    (nhdsWithin_mono 0 fun s (hs : s ∈ Ioi 0) => (mem_Ioi.1 hs).ne')
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h₂
  filter_upwards [self_mem_nhdsWithin] with s hs
  have h₃ := hhom v (Real.log s)
  rw [Real.exp_log hs] at h₃
  simp only [zero_add, zero_smul, hz, hψ.apply_eq_zero, sub_zero, h₃]
  rw [smul_smul, inv_mul_cancel₀ hs.ne', one_smul]

/-- Two basin charts of a source differ by a linear map of positive determinant. -/
theorem exists_linear (hφ : IsBasinChart o ξ p φ) (hψ : IsBasinChart o ξ p ψ) :
    ∃ A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      0 < LinearMap.det (A.toLinearEquiv : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) ∧
        ∀ x ∈ φ.source, ψ x = A (φ x) := by
  obtain ⟨A, hA⟩ := exists_linearMap hφ hψ
  obtain ⟨B, hB⟩ := exists_linearMap hψ hφ
  have hsrc : φ.source = ψ.source := hφ.source_eq.trans hψ.source_eq.symm
  have hA' : ∀ x ∈ φ.source, ψ x = A (φ x) := fun x hx => by rw [← hA, φ.left_inv hx]
  have hB' : ∀ x ∈ ψ.source, φ x = B (ψ x) := fun x hx => by rw [← hB, ψ.left_inv hx]
  have hBA : ∀ v, B (A v) = v := fun v => by
    have hv : v ∈ φ.target := hφ.target_eq ▸ mem_univ v
    rw [← hA, ← hB' _ (hsrc ▸ φ.map_target hv), φ.right_inv hv]
  have hAB : ∀ v, A (B v) = v := fun v => by
    have hv : v ∈ ψ.target := hψ.target_eq ▸ mem_univ v
    rw [← hB, ← hA' _ (hsrc ▸ ψ.map_target hv), ψ.right_inv hv]
  refine ⟨.equivOfInverse A B hBA hAB, ?_, hA'⟩
  refine (Orientation.euclidean_preserves_continuousLinearEquiv_iff _).1 fun v => ?_
  have hv : v ∈ φ.target := hφ.target_eq ▸ mem_univ v
  have hx := φ.map_target hv
  rw [← φ.right_inv hv]
  refine (hφ.preservesAt _ hx).of_comp_right ((hψ.preservesAt _ (hsrc ▸ hx)).congr_of_eventuallyEq
    ?_) A.differentiable.mdifferentiable.mdifferentiableAt (hφ.mdifferentiable.mdifferentiableAt hx)
  filter_upwards [φ.open_source.mem_nhds hx] with y hy using hA' y hy

/-- If a linear chart of index zero has the whole of `ℝⁿ` as its image, then it is a basin chart, or
becomes one by a reflection. -/
theorem exists_isBasinChart [FiniteDimensional ℝ E] (hn : 0 < n) (o : Orientation I M)
    (h : IsLinearChart I ξ p 0 φ) (ht : φ.target = univ) :
    ∃ ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), IsBasinChart o ξ p ψ := by
  suffices hp : ∃ ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), IsLinearChart I ξ p 0 ψ ∧
      ψ.target = univ ∧ o.PreservesAt (Orientation.euclidean n) ψ p by
    obtain ⟨ψ, hψ, hψt, hψp⟩ := hp
    have hc : IsPreconnected ψ.source := by
      rw [← ψ.symm_image_target_eq_source, hψt]
      exact isPreconnected_univ.image _ (hψt ▸ ψ.continuousOn_symm)
    exact ⟨ψ, isBasinChart_iff.2 ⟨hψ, hψt, fun x hx => hψp.of_isPreconnected hc
      (fun y hy => (hψ.contMDiffOn.contMDiffAt (ψ.open_source.mem_nhds hy)).of_le (by simp))
      (fun y hy => (hψ.mdifferentiable.mfderiv hy).bijective) hψ.mem_source hx⟩⟩
  rcases o.preservesAt_or_neg (Orientation.euclidean n)
    (h.mdifferentiable.mfderiv h.mem_source).bijective with ho | ho
  · exact ⟨φ, h, ht, ho⟩
  · set e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
    have he : e ≠ 0 := by simp [e]
    set A := (ℝ ∙ e)ᗮ.reflection.toContinuousLinearEquiv
    have hA : LinearMap.det (A.toLinearEquiv : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) < 0 := by
      refine ((ℝ ∙ e)ᗮ.det_reflection).trans_lt ?_
      rw [Submodule.orthogonal_orthogonal, finrank_span_singleton he, pow_one]
      exact neg_one_lt_zero
    have hA' := (Orientation.euclidean_reverses_continuousLinearEquiv_iff A).2 hA
    exact ⟨φ.transHomeomorph A.toHomeomorph, h.transHomeomorph A, by simpa using ht,
      (Orientation.PreservesAt.of_neg_right (hA' (φ p))).comp ho
        A.differentiable.mdifferentiable.mdifferentiableAt
        (h.mdifferentiable.mdifferentiableAt h.mem_source)⟩

end General

section Sphere

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}
  [Fact (finrank ℝ V = n + 1)]

private theorem hasFDerivAt_stereoToFun {v x : V} (hx : ⟪v, x⟫_ℝ ≠ 1) :
    HasFDerivAt (stereoToFun v)
      ((2 / (1 - ⟪v, x⟫_ℝ)) • (ℝ ∙ v)ᗮ.orthogonalProjectionOnto +
        ((2 / (1 - ⟪v, x⟫_ℝ) ^ 2) • innerSL ℝ v).smulRight
          ((ℝ ∙ v)ᗮ.orthogonalProjectionOnto x)) x := by
  have h₀ : (1 : ℝ) - innerSL ℝ v x ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
  have h₁ : HasFDerivAt (fun y => (1 : ℝ) - innerSL ℝ v y) (-innerSL ℝ v) x :=
    (innerSL ℝ v).hasFDerivAt.const_sub 1
  have h₂ := ((hasDerivAt_inv h₀).comp_hasFDerivAt x h₁).const_mul 2
  have h₃ := h₂.smul ((ℝ ∙ v)ᗮ.orthogonalProjectionOnto.hasFDerivAt (x := x))
  refine (h₃.congr_of_eventuallyEq (.of_forall fun y => ?_)).congr_fderiv ?_
  · simp [div_eq_mul_inv]
  · ext w
    simp [div_eq_mul_inv, mul_assoc]

/-- The stereographic projection from `v` is a linear chart at `-v` of the gradient of the height
`⟨v, x⟩` on the sphere. -/
private theorem isLinearChart_stereographic (v : sphere (0 : V) 1)
    {ξ : ∀ x : sphere (0 : V) 1, TangentSpace (𝓡 n) x}
    (hξ : ∀ x, mvfderiv (𝓡 n) ((↑) : sphere (0 : V) 1 → V) x (ξ x) =
      (v : V) - ⟪(v : V), x⟫_ℝ • (x : V)) :
    IsLinearChart (𝓡 n) ξ (-v) 0 (stereographic' n v) := by
  have hmem : stereographic' n v ∈ IsManifold.maximalAtlas (𝓡 n) ∞ (sphere (0 : V) 1) :=
    IsManifold.subset_maximalAtlas ⟨v, rfl⟩
  set U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n
    (ne_zero_of_mem_unit_sphere v)).repr
  refine ⟨⟨contMDiffOn_of_mem_maximalAtlas hmem, contMDiffOn_symm_of_mem_maximalAtlas hmem, ?_, ?_⟩,
    n.zero_le, fun x hx => ?_⟩
  · simpa using (ne_neg_of_mem_unit_sphere ℝ v).symm
  · exact (congrArg U (stereographic_apply_neg v)).trans (map_zero U)
  · rw [stereographic'_source] at hx
    have hx' : ⟪(v : V), x⟫_ℝ ≠ 1 := fun h => hx ((sphere_ext_iff v x).2 h).symm
    have h₁ := (U.toContinuousLinearEquiv.hasFDerivAt).comp (x : V) (hasFDerivAt_stereoToFun hx')
    have h₂ : MDifferentiableAt (𝓡 n) 𝓘(ℝ, V) ((↑) : sphere (0 : V) 1 → V) x :=
      (contMDiff_coe_sphere x).mdifferentiableAt one_ne_zero
    have h₃ : HasMFDerivAt (𝓡 n) (𝓡 n) (stereographic' n v) x _ :=
      h₁.hasMFDerivAt.comp x h₂.hasMFDerivAt
    have h₄ : (2 / (1 - ⟪(v : V), x⟫_ℝ)) • (ℝ ∙ (v : V))ᗮ.orthogonalProjectionOnto
        ((v : V) - ⟪(v : V), x⟫_ℝ • (x : V)) + ((2 / (1 - ⟪(v : V), x⟫_ℝ) ^ 2) *
          ⟪(v : V), (v : V) - ⟪(v : V), x⟫_ℝ • (x : V)⟫_ℝ) •
            (ℝ ∙ (v : V))ᗮ.orthogonalProjectionOnto (x : V) = stereoToFun (v : V) x := by
      have h₅ : (1 : ℝ) - ⟪(v : V), x⟫_ℝ ≠ 0 := sub_ne_zero.2 (Ne.symm hx')
      rw [map_sub, map_smul, Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero,
        zero_sub, stereoToFun_apply, inner_sub_right, inner_smul_right,
        real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere v, innerSL_apply_apply, smul_neg, smul_smul,
        ← neg_smul, ← add_smul]
      congr 1
      field_simp
      ring
    have h₆ : standardField 0 (stereographic' n v x) = U (stereoToFun (v : V) x) :=
      (standardField_zero_apply (stereographic' n v x)).trans rfl
    rw [h₃.mfderiv, h₆, ← h₄, ← hξ x]
    rfl

/-- For the gradient of the height `⟨v, x⟩` on a sphere of positive dimension the minimum `-v` has a
basin chart, whatever the orientation of the sphere. -/
theorem exists_isBasinChart_sphere (hn : 0 < n) (o : Orientation (𝓡 n) (sphere (0 : V) 1))
    (v : sphere (0 : V) 1) {ξ : ∀ x : sphere (0 : V) 1, TangentSpace (𝓡 n) x}
    (hξ : ∀ x, mvfderiv (𝓡 n) ((↑) : sphere (0 : V) 1 → V) x (ξ x) =
      (v : V) - ⟪(v : V), x⟫_ℝ • (x : V)) :
    ∃ φ : OpenPartialHomeomorph (sphere (0 : V) 1) (EuclideanSpace ℝ (Fin n)),
      IsBasinChart o ξ (-v) φ :=
  exists_isBasinChart hn o (isLinearChart_stereographic v hξ) (by simp)

/-- Such a chart is defined at all points of the sphere but the maximum. -/
theorem source_eq_compl_singleton {o : Orientation (𝓡 n) (sphere (0 : V) 1)}
    {v : sphere (0 : V) 1} {ξ : ∀ x : sphere (0 : V) 1, TangentSpace (𝓡 n) x}
    (hξ : ∀ x, mvfderiv (𝓡 n) ((↑) : sphere (0 : V) 1 → V) x (ξ x) =
      (v : V) - ⟪(v : V), x⟫_ℝ • (x : V))
    {φ : OpenPartialHomeomorph (sphere (0 : V) 1) (EuclideanSpace ℝ (Fin n))}
    (h : IsBasinChart o ξ (-v) φ) : φ.source = {v}ᶜ := by
  rw [h.source_eq, ← (isLinearChart_stereographic v hξ).source_eq_unstableManifold (by simp),
    stereographic'_source]

end Sphere

section Euclidean

variable {n : ℕ}

/-- For the radial field on `ℝⁿ` the linear automorphisms of positive determinant are basin charts, and
no others are. -/
theorem isBasinChart_continuousLinearEquiv_iff
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    IsBasinChart (Orientation.euclidean n) (fun v => v) 0
        A.toHomeomorph.toOpenPartialHomeomorph ↔
      0 < LinearMap.det (A.toLinearEquiv : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) := by
  rw [← Orientation.euclidean_preserves_continuousLinearEquiv_iff]
  exact ⟨fun h v => h.preservesAt v (mem_univ v), fun h => isBasinChart_iff.2
    ⟨isLinearChart_refl.transHomeomorph A, rfl, fun v _ => h v⟩⟩

/-- The inclusion of a ball is no basin chart of the radial field: it is not onto. -/
theorem not_isBasinChart_ball (hn : 0 < n) : ¬IsBasinChart (Orientation.euclidean n) (fun v => v) 0
    (.ofSet (ball (0 : EuclideanSpace ℝ (Fin n)) 1) isOpen_ball) := fun h => by
  have h₁ : EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ) ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    h.target_eq.symm.subset (mem_univ _)
  simp at h₁

/-- The trajectories of the field `(1 + |v|²) v` all come from the origin and reach infinity in finite
time. The contraction of `ℝⁿ` to the unit ball makes the field linear, but it is no basin chart. -/
theorem not_isBasinChart_univUnitBall (hn : 0 < n)
    (o : Orientation (𝓡 n) (EuclideanSpace ℝ (Fin n))) :
    IsLinearChart (𝓡 n) (fun v : EuclideanSpace ℝ (Fin n) => (1 + ‖v‖ ^ 2) • v) 0 0 .univUnitBall ∧
      ¬IsBasinChart o (fun v => (1 + ‖v‖ ^ 2) • v) 0 .univUnitBall :=
  ⟨isLinearChart_univUnitBall, fun h => by
    have h₁ : EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ) ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      h.target_eq.symm.subset (mem_univ _)
    simp at h₁⟩

/-- A sink has no basin chart. -/
theorem not_isBasinChart_sink (hn : 0 < n)
    (φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) :
    ¬IsBasinChart (Orientation.euclidean n) (fun v => -v) 0 φ := fun h => by
  have h₁ : φ.source = {v | ∀ i, (-1 : ℝ) < 0 → v i = 0} := by
    rw [h.source_eq, ← StableManifoldSanity.unstableManifold_linear fun _ => neg_ne_zero.2 one_ne_zero]
    exact congrArg (unstableManifold (I := 𝓡 n) · 0)
      (funext fun v => PiLp.ext fun i => (neg_one_mul (v i)).symm)
  have h₂ : ∀ v, φ.symm v = 0 := fun v => by
    have h₃ := φ.map_target (h.target_eq ▸ mem_univ v : v ∈ φ.target)
    rw [h₁] at h₃
    exact PiLp.ext fun i => h₃ i neg_one_lt_zero
  have h₃ : ∀ v, v = φ 0 := fun v => by
    rw [← h₂ v, φ.right_inv (h.target_eq ▸ mem_univ v)]
  have h₄ := congrArg (· ⟨0, hn⟩) ((h₃ (EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ))).trans (h₃ 0).symm)
  simp at h₄

end Euclidean

end Published2.BasinChartSanity
