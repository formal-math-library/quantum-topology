/-
Tests for metrics in normal coordinates.
-/
import Canon.Lemmas.Links3.Riemannian.ExponentialMap
import Canon.Lemmas.Links3.Riemannian.NormalCoordinates
import Canon.Published3.Riemannian.GeodesicAt.Sanity
import Canon.Published3.Riemannian.NormalCoordinates

/-!
# Tests for metrics in normal coordinates

* The lemma of Gauss holds, and the exponential map at the origin is the identity.
* The Euclidean metric of the plane is in normal coordinates on a disc; so is a metric of the plane
  with longer circles about the origin.
* Twice the Euclidean metric is not, nor is the metric of the round sphere projected from its centre,
  although there too the geodesics through the origin are the straight lines.
-/

namespace Published3.Riemannian.NormalCoordinatesSanity

open Bundle Set TopologicalSpace
open scoped Manifold ContDiff Topology RealInnerProductSpace
open _root_.Riemannian (centralMetric centralMetric_apply contDiffAt_smul_aux)

section Properties

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Property.** The lemma of Gauss: in normal coordinates the position vector `y` has, at the point
`y`, the same products with all vectors as in the Euclidean metric. -/
theorem gauss {g : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Opens E} (h : IsNormalMetric g U) {y : E} (hy : y ∈ U)
    (w : E) : g y y w = ⟪y, w⟫ :=
  h.apply_self hy w

/-- **Property.** In normal coordinates on a whole space the exponential map at the origin is the
identity. -/
theorem exponentialMap_eq_self
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : E => TangentSpace 𝓘(ℝ, E) x))
    (h : IsNormalMetric g.inner ⊤) (v : E) : exponentialMap g 0 v = v := by
  have h1 : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have h2 : IsGeodesicFrom g 0 v fun t : ℝ => t • v :=
    ⟨by simp, by rw [mfderiv_eq_fderiv]; exact h1.deriv, fun t _ =>
      (GeodesicAtSanity.isGeodesicAt_self_iff g _ t).2 ⟨_, mem_univ (t • v), h.isGeodesicOn v⟩⟩
  simpa using exponentialMap_eq h2

end Properties

/-- **Example.** The Euclidean metric of the plane is in normal coordinates on the unit disc. -/
theorem euclidean_disc :
    IsNormalMetric (fun _ : EuclideanSpace ℝ (Fin 2) => innerSL ℝ)
      ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Metric.ball 0 1 := by simp
  refine isNormalMetric_of_apply_self h0 ((convex_ball 0 1).starConvex h0) contDiffOn_const
    (fun _ _ v w => ?_)
    (fun _ _ v hv => ?_) fun _ _ _ => rfl
  · exact real_inner_comm w v
  · exact real_inner_self_pos.2 hv

/-- The metric `(1 + |y|²) ⟨u, v⟩ - ⟨y, u⟩ ⟨y, v⟩` of the plane. -/
noncomputable def stretchedMetric (y : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  ((1 + ‖y‖ ^ 2) • innerSL ℝ :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) -
      (innerSL ℝ y).smulRight (innerSL ℝ y)

theorem stretchedMetric_apply (y u v : EuclideanSpace ℝ (Fin 2)) :
    stretchedMetric y u v = (1 + ‖y‖ ^ 2) * ⟪u, v⟫ - ⟪y, u⟫ * ⟪y, v⟫ := by
  rfl

/-- **Example.** The metric `(1 + |y|²) ⟨u, v⟩ - ⟨y, u⟩ ⟨y, v⟩` of the plane is in normal
coordinates. -/
theorem isNormalMetric_stretchedMetric : IsNormalMetric stretchedMetric ⊤ := by
  refine isNormalMetric_of_apply_self trivial (convex_univ.starConvex trivial) ?_
    (fun y _ v w => ?_) (fun y _ v hv => ?_) fun y _ w => ?_
  · have h1 : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 2) => 1 + ‖y‖ ^ 2 :=
      contDiff_const.add (contDiff_norm_sq ℝ)
    have h2 : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 2) =>
        (innerSL ℝ y : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
      ContinuousLinearMap.contDiff (𝕜 := ℝ) (innerSL ℝ)
    exact fun y _ => ((contDiffAt_smul_aux h1.contDiffAt contDiffAt_const).sub
      (h2.smulRight h2).contDiffAt).contDiffWithinAt
  · rw [stretchedMetric_apply, stretchedMetric_apply, real_inner_comm w v]
    ring
  · rw [stretchedMetric_apply]
    have h1 := real_inner_self_pos.2 hv
    have h2 := real_inner_mul_inner_self_le y v
    rw [← real_inner_self_eq_norm_sq]
    nlinarith
  · rw [stretchedMetric_apply, real_inner_self_eq_norm_sq]
    ring

/-- **Non-example.** The domain of normal coordinates is not empty. -/
theorem not_isNormalMetric_bot :
    ¬ IsNormalMetric (fun _ : EuclideanSpace ℝ (Fin 2) => innerSL ℝ) ⊥ := fun h =>
  h.zero_mem

/-- **Non-example.** Twice the Euclidean metric is not in normal coordinates. -/
theorem not_isNormalMetric_double :
    ¬ IsNormalMetric (fun _ : EuclideanSpace ℝ (Fin 2) => (2 : ℝ) • innerSL ℝ) ⊤ := fun h => by
  have h1 : 2 * ⟪(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)), EuclideanSpace.single 0 1⟫ =
      ⟪(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)), EuclideanSpace.single 0 1⟫ :=
    h.apply_zero _ _
  norm_num at h1

/-- **Non-example.** The metric of the unit sphere, projected from its centre to a plane, is not in
normal coordinates. -/
theorem not_isNormalMetric_centralMetric :
    ¬ IsNormalMetric (centralMetric (E := EuclideanSpace ℝ (Fin 2)) 1) ⊤ := fun h => by
  have h1 := h.apply_self (Opens.mem_top (EuclideanSpace.single 0 1)) (EuclideanSpace.single 0 1)
  rw [centralMetric_apply] at h1
  norm_num at h1

end Published3.Riemannian.NormalCoordinatesSanity
