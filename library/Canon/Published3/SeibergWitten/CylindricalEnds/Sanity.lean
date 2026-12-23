/-
Tests for Riemannian manifolds with cylindrical ends.
-/
import Canon.Lemmas.Links3.SeibergWitten.CappedCylinder
import Canon.Lemmas.Manifold.LeviCivita
import Canon.Published3.SeibergWitten.CylindricalEnds
import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Tests for `Published3.SeibergWitten.HasCylindricalEnds`

Space with the metric of a capped cylinder has one end, the cylinder over the unit sphere.
Euclidean space has no cylindrical ends, whatever the length, a closed manifold has no ends, and the
double of a length is not a length.  On the ends the length grows at the speed one along a field
whose flow preserves the metric.
-/

namespace Published3.SeibergWitten

open Bundle Links.CappedCylinder Manifold Set
open scoped ContDiff Manifold RealInnerProductSpace Topology

variable {n : ℕ}

/-- Example: space with the metric of the capped cylinder has one end, where the length is the
logarithm of the norm and the metric is that of the cylinder over the unit sphere. -/
theorem hasCylindricalEnds_metric : HasCylindricalEnds (metric n) length ∧
    ∀ x : EuclideanSpace ℝ (Fin n), 1 < ‖x‖ → 0 < length x ∧ length x = Real.log ‖x‖ ∧
      ∀ u v : EuclideanSpace ℝ (Fin n), (metric n).inner x u v = ⟪u, v⟫ / ‖x‖ ^ 2 := by
  refine ⟨⟨contDiff_length.contMDiff, isCompact_length_le, fun x => x, fun x hx => ?_⟩,
    fun x hx => ?_⟩
  · have h := length_pos_iff.1 hx
    refine ⟨fun v => (inner_metric h x v).trans ((fderiv_length h v).symm.trans ?_),
      (inner_metric h x x).trans ?_, leviCivita_metric h⟩
    · rw [mfderiv_eq_fderiv]
      rfl
    · rw [real_inner_self_eq_norm_sq, div_self (by linarith)]
  · have h := one_lt_pow₀ hx two_ne_zero
    exact ⟨length_pos_iff.2 h, length_eq h, inner_metric h⟩

/-- Non-example: Euclidean space has no cylindrical ends, whatever the length: on a half-space the
length would be a linear function, whose level sets are not compact. -/
theorem not_hasCylindricalEnds_flatMetric (hn : 2 ≤ n) (τ : EuclideanSpace ℝ (Fin n) → ℝ) :
    ¬ HasCylindricalEnds (flatMetric n) τ := by
  intro h
  have hτ : ContDiff ℝ ∞ τ := h.contMDiff.contDiff
  obtain ⟨X, hX⟩ := h.exists_gradient
  let Y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := X
  have h1 {x : EuclideanSpace ℝ (Fin n)} (hx : 0 < τ x) (v : EuclideanSpace ℝ (Fin n)) :
      fderiv ℝ τ x v = ⟪Y x, v⟫ := by
    have h2 := (inner_flatMetric x (Y x) v).symm.trans ((hX x hx).1 v)
    rw [mfderiv_eq_fderiv] at h2
    exact h2.symm
  have h2 {x : EuclideanSpace ℝ (Fin n)} (hx : 0 < τ x) : HasFDerivAt (𝕜 := ℝ) Y 0 x := by
    have h3 : Y =ᶠ[𝓝 x] gradient τ := by
      filter_upwards [(isOpen_lt continuous_const hτ.continuous).mem_nhds hx] with y hy
      exact ext_inner_right ℝ fun v => by
        rw [← h1 hy, gradient, InnerProductSpace.toDual_symm_apply]
    have h4 : DifferentiableAt ℝ (gradient τ) x :=
      (LinearIsometryEquiv.differentiable _).differentiableAt.comp x
        ((hτ.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x)
    have h5 : fderiv ℝ Y x = 0 :=
      ContinuousLinearMap.ext fun v => (leviCivita_flatMetric Y x v).symm.trans ((hX x hx).2.2 v)
    rw [← h5]
    exact (h4.congr_of_eventuallyEq h3).hasFDerivAt
  -- the half-space
  obtain ⟨R, hR⟩ := (h.isCompact_le 0).isBounded.exists_norm_le
  let i₀ : Fin n := ⟨0, by omega⟩
  let U : Set (EuclideanSpace ℝ (Fin n)) := EuclideanSpace.proj (𝕜 := ℝ) i₀ ⁻¹' Ioi R
  have hU : IsOpen U := isOpen_Ioi.preimage (EuclideanSpace.proj (𝕜 := ℝ) i₀).continuous
  have hU' : IsPreconnected U := ((convex_Ioi R).linear_preimage
    (EuclideanSpace.proj (𝕜 := ℝ) i₀ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ)).isPreconnected
  have hUτ (x) (hx : x ∈ U) : 0 < τ x := by
    by_contra! h3
    exact absurd ((le_abs_self _).trans ((PiLp.norm_apply_le x i₀).trans (hR x h3))) (not_le.2 hx)
  obtain ⟨a, ha⟩ := hU.exists_is_const_of_fderiv_eq_zero hU'
    (fun x hx => (h2 (hUτ x hx)).differentiableAt.differentiableWithinAt)
    fun x hx => (h2 (hUτ x hx)).fderiv
  obtain ⟨c, hc⟩ := hU.exists_eq_add_of_fderiv_eq hU' (g := innerSL ℝ a)
    (hτ.differentiable (by simp)).differentiableOn (innerSL ℝ a).differentiable.differentiableOn
    fun x hx => by
      ext v
      rw [h1 (hUτ x hx), ha x hx, (innerSL ℝ a).fderiv]
      rfl
  -- a half-line in a level set
  obtain ⟨d, hd, hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := (innerSL ℝ a : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ))
      (by rw [Module.finrank_self, finrank_euclideanSpace_fin]; omega))
  wlog hdi : 0 ≤ d i₀ generalizing d
  · exact this (-d) (Submodule.neg_mem _ hd) (neg_ne_zero.2 hd0) (by
      simp only [PiLp.neg_apply]
      linarith)
  let p : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ (R + 1)
  have hp (s : ℝ) (hs : 0 ≤ s) : p + s • d ∈ U := by
    show R < (p + s • d) i₀
    have := mul_nonneg hs hdi
    simp [p]
    linarith
  have hlev (s : ℝ) (hs : 0 ≤ s) : τ (p + s • d) = τ p := by
    have h0 := hp 0 le_rfl
    rw [zero_smul, add_zero] at h0
    have hd' : innerSL ℝ a d = 0 := hd
    rw [hc (hp s hs), hc h0]
    show innerSL ℝ a (p + s • d) + c = innerSL ℝ a p + c
    rw [map_add, map_smul, hd', smul_zero, add_zero]
  obtain ⟨C, hC⟩ := (h.isCompact_le (τ p)).isBounded.exists_norm_le
  have hC0 : 0 ≤ C + ‖p‖ + 1 := by
    linarith [norm_nonneg p, (norm_nonneg p).trans (hC p (le_refl (τ p)))]
  have h3 := hC _ (hlev _ (div_nonneg hC0 (norm_nonneg d))).le
  have h4 := norm_sub_le (p + ((C + ‖p‖ + 1) / ‖d‖) • d) p
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (div_nonneg hC0 (norm_nonneg d)),
    div_mul_cancel₀ _ (norm_ne_zero_iff.2 hd0)] at h4
  linarith

/-- Non-example: the length is measured by the metric, and its double is not a length. -/
theorem not_hasCylindricalEnds_two_mul (hn : 0 < n) :
    ¬ HasCylindricalEnds (metric n) fun x => 2 * length x := by
  intro h
  let p : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 2
  have hp : 0 < length p := (hasCylindricalEnds_metric.2 p (by simp [p])).1
  obtain ⟨X, hX⟩ := h.exists_gradient
  obtain ⟨Y, hY⟩ := (hasCylindricalEnds_metric (n := n)).1.exists_gradient
  obtain ⟨h1, h2, -⟩ := hX p (by linarith)
  obtain ⟨h3, h4, -⟩ := hY p hp
  have h5 (v : TangentSpace (𝓡 n) p) :
      (metric n).inner p (X p) v = 2 * (metric n).inner p (Y p) v := by
    rw [h1, h3, mfderiv_eq_fderiv, mfderiv_eq_fderiv,
      fderiv_const_mul (contDiff_length.differentiable (by simp) p)]
    rfl
  rw [h5, (metric n).symm, h5, h4] at h2
  norm_num at h2

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {τ : M → ℝ}

/-- Property: a closed manifold has no ends. -/
theorem length_le_zero_of_compactSpace [CompactSpace M] (h : HasCylindricalEnds g τ) (x : M) :
    τ x ≤ 0 := by
  obtain ⟨p, -, hp⟩ :=
    isCompact_univ.exists_isMaxOn ⟨x, mem_univ x⟩ h.contMDiff.continuous.continuousOn
  by_contra! hx
  have hp0 : 0 < τ p := hx.trans_le (hp (mem_univ x))
  have h1 : mfderiv (𝓡 n) 𝓘(ℝ) τ p = 0 := by
    refine ((h.contMDiff p).mdifferentiableAt (by simp)).mfderiv.trans ?_
    rw [fderivWithin_of_mem_nhds (range_mem_nhds_isInteriorPoint
      BoundarylessManifold.isInteriorPoint)]
    refine IsLocalMax.fderiv_eq_zero (f := τ ∘ (extChartAt (𝓡 n) p).symm)
      (IsLocalMax.comp_continuous ?_ (continuousAt_extChartAt_symm p))
    rw [extChartAt_to_inv]
    exact hp.isLocalMax Filter.univ_mem
  obtain ⟨X, hX⟩ := h.exists_gradient
  obtain ⟨h2, h3, -⟩ := hX p hp0
  rw [h2, h1] at h3
  exact zero_ne_one (α := ℝ) h3

/-- Property: on the ends the length grows at the speed one along a field whose flow preserves the
metric: the product of two fields that commute with it is constant along it. -/
theorem exists_field_preserving_metric (h : HasCylindricalEnds g τ) :
    ∃ X : (x : M) → TangentSpace (𝓡 n) x, ∀ x, 0 < τ x →
      mfderiv (𝓡 n) 𝓘(ℝ) τ x (X x) = (1 : ℝ) ∧ ∀ V W : (x : M) → TangentSpace (𝓡 n) x,
        MDifferentiableAt (𝓡 n) (𝓡 n).tangent (fun y => (⟨y, V y⟩ : TangentBundle (𝓡 n) M)) x →
        MDifferentiableAt (𝓡 n) (𝓡 n).tangent (fun y => (⟨y, W y⟩ : TangentBundle (𝓡 n) M)) x →
        VectorField.mlieBracket (𝓡 n) X V x = 0 → VectorField.mlieBracket (𝓡 n) X W x = 0 →
          mfderiv (𝓡 n) 𝓘(ℝ) (fun y => g.inner y (V y) (W y)) x (X x) = 0 := by
  obtain ⟨X, hX⟩ := h.exists_gradient
  refine ⟨X, fun x hx => ⟨((hX x hx).1 _).symm.trans (hX x hx).2.1, fun V W hV hW hXV hXW => ?_⟩⟩
  have h1 {Z : (x : M) → TangentSpace (𝓡 n) x} (hZ : VectorField.mlieBracket (𝓡 n) X Z x = 0) :
      leviCivita g Z x (X x) = 0 := by
    rw [← leviCivita_sub_leviCivita g, (hX x hx).2.2, sub_zero] at hZ
    exact hZ
  by_cases hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ) (fun y => g.inner y (V y) (W y)) x
  · refine (mfderiv_inner_eq_leviCivita g hV hW hf (X x)).trans ?_
    rw [h1 hXV, h1 hXW]
    have h2 (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (v w) :
        L 0 w + L v 0 = 0 := by simp
    exact h2 _ _ _
  · rw [mfderiv_zero_of_not_mdifferentiableAt hf]
    rfl

end Published3.SeibergWitten
